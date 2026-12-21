module

public import LeanOptimization.OnlineControl.Quadratic
public import LeanOptimization.OnlineControl.Reconstruction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Perturbation of rectangular least-squares fits

Chapter 8 of Hazan and Singh, *Introduction to Online Control*. The
minimization uses Frobenius norm. The perturbation bound uses the
Euclidean operator norm, with no loss depending on the dimensions.
We prove Lemma 8.4 and the deterministic recovery step of Theorem 8.1.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset Matrix WithLp
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {A dA : Matrix I J ℝ} {B dB : Matrix K J ℝ} {X dX : Matrix K I ℝ} {σ : ℝ}

open scoped Matrix.Norms.Frobenius in
/-- The objective in Algorithm 5. -/
def IsFrobFit (X : Matrix K I ℝ) (A : Matrix I J ℝ) (B : Matrix K J ℝ) : Prop :=
  ∀ V : Matrix K I ℝ, ‖B - X * A‖ ≤ ‖B - V * A‖

open scoped Matrix.Norms.Frobenius in
/-- Each row minimizes the residual independently. -/
private theorem IsFrobFit.row_fit (fit : IsFrobFit X A B) (i : K) (v : I → ℝ) :
    (∑ j, (B i j - (X i ᵥ* A) j)^2) ≤ ∑ j, (B i j - (v ᵥ* A) j)^2 := by
  classical
  have h := pow_le_pow_left₀ (norm_nonneg _) (fit (X.updateRow i v)) 2
  rw [frob_sq, frob_sq, updateRow_mul, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun k => ∑ j, ((B - (X * A).updateRow i (v ᵥ* A)) k j)^2)
      (mem_univ i)] at h
  have eq : (∑ k ∈ univ.erase i, ∑ j, ((B - (X * A).updateRow i (v ᵥ* A)) k j)^2) =
      ∑ k ∈ univ.erase i, ∑ j, ((B - X * A) k j)^2 := by
    refine sum_congr rfl fun k hk => ?_
    simp only [Matrix.sub_apply, updateRow_ne (mem_erase.mp hk).1]
  rw [eq, add_le_add_iff_right] at h
  simp only [Matrix.sub_apply, updateRow_self] at h
  exact h

/-- The residual is orthogonal to every matrix of fitted rows, row by row. -/
theorem IsFrobFit.normal (fit : IsFrobFit X A B) (D : Matrix K I ℝ) :
    (B - X * A) * (D * A)ᵀ = 0 := by
  classical
  let Y := Aᵀ.toEuclideanLin
  have act (u : EuclideanSpace ℝ I) : (Y u).ofLp = u.ofLp ᵥ* A := mulVec_transpose _ _
  ext i k
  have best (u : EuclideanSpace ℝ I) :
      ‖toLp 2 (B i) - Y (toLp 2 (X i))‖^2 ≤ ‖toLp 2 (B i) - Y u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [WithLp.ofLp_sub, act, Pi.sub_apply]
    exact fit.row_fit i u.ofLp
  have h := Quadratic.least_squares_iff.mp best (toLp 2 (D k))
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [WithLp.ofLp_sub, act, star_trivial] at h
  exact h

open scoped Matrix.Norms.L2Operator
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

private theorem op_transpose (M : Matrix I J ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

/-- If a residual is orthogonal to the rows of Z, dropping it can only
decrease the operator norm. -/
private theorem drop_residual (R Z : Matrix K J ℝ) (orth : R * Zᵀ = 0) :
    ‖Z‖ ≤ ‖R + Z‖ := by
  by_cases hz : Z = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have eq := l2_opNorm_conjTranspose_mul_self Zᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, op_transpose] at eq
  have h := l2_opNorm_mul (R + Z) Zᵀ
  rw [Matrix.add_mul, orth, zero_add, eq, op_transpose] at h
  exact h

/-- Full row rank, quantified by a lower bound on the smallest singular value. -/
theorem Excited.op_lower (cond : Excited A σ) (pos : 0 < σ) (D : Matrix K I ℝ) :
    ‖D‖ * σ ≤ ‖D * A‖ := by
  rw [← le_div_iff₀ pos, ← op_transpose D, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖toLp 2 (Dᵀ *ᵥ x.ofLp)‖ ≤ _
  rw [mulVec_transpose, div_mul_eq_mul_div, le_div_iff₀ pos]
  have low : ‖toLp 2 (x.ofLp ᵥ* D)‖ * σ ≤ ‖toLp 2 (x.ofLp ᵥ* (D * A))‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, mul_comm _ (σ^2), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← vecMul_vecMul]
    exact cond (x.ofLp ᵥ* D)
  have high := l2_opNorm_mulVec (D * A)ᵀ x
  rw [mulVec_transpose, op_transpose] at high
  exact low.trans high

/-- Lemma 8.4 for any minimizer of the perturbed Frobenius residual.
Here σ can be any positive lower bound for the smallest singular value
of A, including the smallest singular value itself. -/
theorem least_squares_perturbation (base : X * A = B) (cond : Excited A σ)
    (small : ‖dA‖ < σ) (fit : IsFrobFit (X + dX) (A + dA) (B + dB)) :
    ‖dX‖ ≤ (‖dB‖ + ‖X‖ * ‖dA‖) / (σ - ‖dA‖) := by
  have projected := drop_residual _ _ (fit.normal dX)
  rw [show B + dB - (X + dX) * (A + dA) + dX * (A + dA) = dB - X * dA by
    rw [Matrix.add_mul, Matrix.mul_add X, base]; abel] at projected
  have lower := cond.op_lower ((norm_nonneg dA).trans_lt small) dX
  have upper : ‖dX * A‖ ≤ ‖dB‖ + ‖X‖ * ‖dA‖ + ‖dX‖ * ‖dA‖ := by
    rw [show dX * A = dX * (A + dA) - dX * dA by rw [Matrix.mul_add, add_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (add_le_add
      (projected.trans ((norm_sub_le _ _).trans (add_le_add le_rfl (l2_opNorm_mul X dA))))
      (l2_opNorm_mul dX dA))
  rw [le_div_iff₀ (sub_pos.mpr small)]
  linarith only [lower, upper]

/-- Concatenating k blocks incurs at most a factor √k in operator norm. -/
theorem blocks_sub_op {a k : ℕ} {H H' : ℕ → Matrix I J ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i : Fin k, ‖H' (a + i.val) - H (a + i.val)‖ ≤ δ) :
    ‖blocks k a H' - blocks k a H‖ ≤ Real.sqrt k * δ := by
  rw [← op_transpose, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖toLp 2 ((blocks k a H' - blocks k a H)ᵀ *ᵥ x.ofLp)‖ ≤ _
  rw [mulVec_transpose]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : Fin k, (δ * ‖x‖)^2 := by
      refine sum_le_sum fun i _ => ?_
      let D := H' (a + i.val) - H (a + i.val)
      have u := l2_opNorm_mulVec Dᵀ x
      rw [mulVec_transpose, op_transpose] at u
      have bound := pow_le_pow_left₀ (norm_nonneg _)
        (u.trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg x))) 2
      rw [EuclideanSpace.real_norm_sq_eq] at bound
      exact bound
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc (Real.sqrt _), mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]

/-- Deterministic part of Theorem 8.1 with the exact operator-norm
constant of Lemma 8.4, directly for the returned least-squares fit. -/
theorem reconstruct_op {M M' : Matrix I I ℝ} {N : Matrix I J ℝ}
    {H : ℕ → Matrix I J ℝ} {δ γ : ℝ} {k : ℕ}
    (hδ : 0 ≤ δ) (bound : ‖M‖ ≤ γ)
    (cond : Excited (blocks k 0 (moments M N)) σ) (small : Real.sqrt k * δ < σ)
    (acc : ∀ j ≤ k, ‖H j - M^j * N‖ ≤ δ)
    (fit : IsFrobFit M' (blocks k 0 H) (blocks k 1 H)) :
    ‖H 0 - N‖ ≤ δ ∧ ‖M' - M‖ ≤
      (1 + γ) * (Real.sqrt k * δ) / (σ - Real.sqrt k * δ) := by
  refine ⟨by simpa using acc 0 (Nat.zero_le _), ?_⟩
  let C := blocks k 0 (moments M N)
  let dC := blocks k 0 H - C
  let dY := blocks k 1 H - M * C
  let r := Real.sqrt k * δ
  have h₀ : ‖dC‖ ≤ r := blocks_sub_op hδ (fun i => acc (0 + i.val) (by omega))
  have h₁ : ‖dY‖ ≤ r := by
    unfold dY C
    rw [← shifted]
    exact blocks_sub_op hδ (fun i => acc (1 + i.val) (by omega))
  have hh : IsFrobFit (M + (M' - M)) (C + dC) (M * C + dY) := by
    simpa only [dC, dY, add_sub_cancel] using fit
  have b := least_squares_perturbation rfl cond (h₀.trans_lt small) hh
  refine b.trans (div_le_div₀ ?_ ?_ (sub_pos.mpr small) (sub_le_sub_left h₀ σ))
  · have hγ := (norm_nonneg M).trans bound
    positivity
  · rw [add_mul, one_mul]
    exact add_le_add h₁ (mul_le_mul bound h₀ (norm_nonneg _) ((norm_nonneg _).trans bound))

/-- The tolerance used in Theorem 8.1, written with σ = 1/√κ. -/
theorem reconstruct_op_target {M M' : Matrix I I ℝ} {N : Matrix I J ℝ}
    {H : ℕ → Matrix I J ℝ} {δ γ ε : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hσ : 0 < σ) (hs : σ ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hδ : 0 ≤ δ) (bound : ‖M‖ ≤ γ)
    (cond : Excited (blocks k 0 (moments M N)) σ) (tol : Real.sqrt k * δ ≤ ε * σ / (4 * γ))
    (acc : ∀ j ≤ k, ‖H j - M^j * N‖ ≤ δ)
    (fit : IsFrobFit M' (blocks k 0 H) (blocks k 1 H)) :
    ‖H 0 - N‖ ≤ ε ∧ ‖M' - M‖ ≤ ε := by
  have pos : 0 < γ := by linarith
  have budget := (le_div_iff₀ (by positivity : 0 < 4 * γ)).mp tol
  have hroot : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hmul := le_mul_of_one_le_left (by positivity : 0 ≤ Real.sqrt k * δ) hγ
  have half : Real.sqrt k * δ ≤ σ / 2 := by
    linarith only [budget, hmul, mul_le_of_le_one_left hσ.le he', hσ]
  have small : Real.sqrt k * δ < σ := by linarith only [half, hσ]
  obtain ⟨hB, hA⟩ := reconstruct_op hδ bound cond small acc fit
  constructor
  · linarith only [hB, le_mul_of_one_le_left hδ hroot, budget, hmul,
      mul_le_of_le_one_right he.le hs, he]
  · refine hA.trans ((div_le_iff₀ (sub_pos.mpr small)).mpr ?_)
    linarith only [budget, hmul, mul_le_mul_of_nonneg_left half he.le]

end
end LeanOptimization.OnlineControl.Identification
