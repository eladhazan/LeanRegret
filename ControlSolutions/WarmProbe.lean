module

public import LeanControl.ChapterEight
public import ControlSolutions.WarmStart

/-!
# A perturbation margin for the probe estimator in Exercise 8.2

Adapted from LeanRegret, LeanControl/ChapterEight.lean, Copyright 2026
Elad Hazan, Apache-2.0. The probe outcome can include any additional error
up to the simultaneous moment radius. This allows warm-start transients.
-/

@[expose] public section
namespace ControlSolutions.WarmProbe
open LeanOptimization.OnlineControl LeanOptimization.OnlineControl.Identification
open Finset Concentration Real Matrix
open scoped Matrix.Norms.L2Operator Classical
noncomputable section

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
  {k n : ℕ} {γ κ Δ ε : ℝ}

omit [DecidableEq X] in
private theorem op_le {C : Matrix X U ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : OperatorBound C r) : ‖C‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun v => h v.ofLp

private theorem tolerance (X U : Type*) [Fintype X] [Fintype U]
    (hn : 0 < n) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ) (he : 0 < ε)
    (hp : 0 < logSize X U k Δ)
    (budget : 9216 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    √(k:ℝ) * (2 * momentRadius X U n k γ Δ) ≤ ε * (1 / √κ) / (4 * γ) := by
  have hkp : 0 < κ := by linarith
  have hgp : 0 < γ := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  unfold momentRadius
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (2:ℝ), mul_pow (_ * γ), Real.sq_sqrt (by positivity),
    div_pow, mul_pow ε, div_pow, Real.sq_sqrt hkp.le]
  field_simp at budget ⊢
  linarith only [budget]

/-- Reserve half the error budget for a warm start. The moment perturbations
may depend on the fresh signs. -/
theorem perturbed_azuma [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (rank : (blocks k 0 (moments A B)).rank = Fintype.card X)
    (gram : let C := blocks k 0 (moments A B)
            ∀ z, ‖((C * Cᵀ)⁻¹).toEuclideanLin z‖ ≤ κ * ‖z‖)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (H : Cube (n*(k+1)) U → ℕ → Matrix X U ℝ)
    (perturb : ∀ ω j, j ≤ k → ‖H ω j - estimate A B w n k j ω‖ ≤ momentRadius X U n k γ Δ)
    (fit : ∀ ω, IsFrobFit (est ω) (blocks k 0 (H ω)) (blocks k 1 (H ω)))
    (budget : 9216 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖H ω 0 - B‖ ∨
      ε < ‖est ω - A‖}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  have hg : 0 < γ := by linarith
  have hkp : 0 < κ := by linarith
  have hp := (logSize_bound X U hk hd hd').1
  have hs : 1 / √κ ≤ 1 := div_le_self zero_le_one (one_le_sqrt.mpr hκ)
  have cond := excited_of_gram hkp rank gram
  have tol := tolerance X U hn hγ hκ he hp budget
  have op : ‖A‖ ≤ γ := by
    apply op_le hg.le
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact bounded_of_gain gain v
  refine le_trans ?_ (moments_azuma A B w hn hk hg hd hd' (gain _) hb hw)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! good
  have hδ : 0 ≤ momentRadius X U n k γ Δ := by unfold momentRadius; positivity
  have close (j : ℕ) (hj : j ≤ k) :
      ‖H ω j - A^j * B‖ ≤ 2 * momentRadius X U n k γ Δ := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (estimate A B w n k j ω) _).trans
      (add_le_add (perturb ω j hj) (good ⟨j, Nat.lt_succ_of_le hj⟩))
  have pair := reconstruct_op_target (H := H ω)
    hk hγ (by positivity) hs he he' (by positivity) op cond tol close (fit ω)
  exact (mem_filter.mp hω).2.elim (not_lt_of_ge pair.1) (not_lt_of_ge pair.2)

/-- Cross-moments computed from the states actually observed during a new epoch. -/
def observed (n k j : ℕ) (ω : Cube (n*(k+1)) U) (y : ℕ → X → ℝ) : Matrix X U ℝ :=
  Matrix.of fun x u => (∑ i ∈ range n, y (i*(k+1)+j+1) x * probe ω (i*(k+1)) u) / n

omit [DecidableEq X] in
private theorem outer_bound {s T : ℕ} (ω : Cube T U) (hs : s < T) (z : EuclideanSpace ℝ X) :
    ‖(Matrix.of fun x u => z x * probe ω s u : Matrix X U ℝ)‖ ≤
      √(Fintype.card U) * ‖z‖ := by
  apply op_le (by positivity)
  apply operator_of_frobenius
  apply le_of_sq_le_sq _ (by positivity)
  rw [Concentration.norm_sq, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  have sq (u : U) : probe ω s u ^ 2 = 1 := by
    simp only [probe, dite_eq_left hs]
    split <;> norm_num
  simp only [Matrix.of_apply, mul_pow, sq, mul_one, sum_const, card_univ, nsmul_eq_mul]
  exact le_rfl

/-- Relative to a fresh zero-state run on the same signs and disturbances, the
moment perturbation from an arbitrary initial state decays as 1/n. -/
theorem observed_bias (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hg : 1 ≤ γ) (gain : ∀ t, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) t γ)
    (ω : Cube (n*(k+1)) U) (y : ℕ → X → ℝ)
    (step : ∀ i, y (i+1) = A *ᵥ y i + B *ᵥ probe ω i + w i) (j : ℕ) :
    ‖observed n k j ω y - estimate A B w n k j ω‖ ≤
      √(Fintype.card U) * (γ^2 * ‖WithLp.toLp 2 (y 0)‖) / n := by
  let C := A.toEuclideanLin.toContinuousLinearMap
  let z := WithLp.toLp 2 (y 0)
  have diff (t : ℕ) : y t - state A B w ω t = ((C^t) z).ofLp := by
    induction t with
    | zero => simp [state, z]
    | succ t ih =>
      rw [step, state, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
        ← Matrix.mulVec_sub, ih, pow_succ', mul_apply_eq_comp]
      rfl
  let t : ℕ → ℕ := fun i => i*(k+1)+j+1
  let W : ℕ → Matrix X U ℝ := fun i =>
    Matrix.of fun x u => ((C ^ t i) z) x * probe ω (i*(k+1)) u
  have eq : observed n k j ω y - estimate A B w n k j ω =
      (n : ℝ)⁻¹ • (∑ i ∈ range n, W i) := by
    ext x u
    simp only [observed, estimate, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← sub_mul]
    exact congrArg (fun a => a * probe ω (i*(k+1)) u) (congrFun (diff (t i)) x)
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sum := WarmStart.sum_powers (A := C) gain hg t (by
    intro i; unfold t; rw [Nat.mul_add, Nat.mul_one]; omega) z n
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left sum (by positivity)))
  rw [mul_sum]
  exact sum_le_sum fun i hi => outer_bound ω
    (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) (Nat.succ_pos k)) _

/-- Conditional on the past, the fresh signs give the same confidence
guarantee whenever the explicit initial-state tolerance holds. -/
theorem warm_azuma [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (rank : (blocks k 0 (moments A B)).rank = Fintype.card X)
    (gram : let C := blocks k 0 (moments A B)
            ∀ z, ‖((C * Cᵀ)⁻¹).toEuclideanLin z‖ ≤ κ * ‖z‖)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (y : Cube (n*(k+1)) U → ℕ → X → ℝ)
    (step : ∀ ω i, y ω (i+1) = A *ᵥ y ω i + B *ᵥ probe ω i + w i)
    (initial : ∀ ω, √(Fintype.card U) * (γ^2 * ‖WithLp.toLp 2 (y ω 0)‖) / n ≤
      momentRadius X U n k γ Δ)
    (fit : ∀ ω, let H := fun j => observed n k j ω (y ω)
                IsFrobFit (est ω) (blocks k 0 H) (blocks k 1 H))
    (budget : 9216 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖observed n k 0 ω (y ω) - B‖ ∨
      ε < ‖est ω - A‖}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  exact perturbed_azuma A B w hn hk hγ hκ he he' hd hd' gain hb hw rank gram est
    (fun ω j => observed n k j ω (y ω))
    (fun ω j _ => (observed_bias A B w hγ gain ω (y ω) (step ω) j).trans (initial ω))
    fit budget

end
end ControlSolutions.WarmProbe
