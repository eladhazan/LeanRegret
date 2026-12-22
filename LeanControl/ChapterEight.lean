module

public import LeanControl.ProbeBlocks
public import LeanOptimization.Matrix.Dilation
public import LeanControl.LeastSquaresPerturbation
public import LeanControl.ProbeAccuracy

/-!
# System identification by random block probes

This proof follows Algorithm 5. For each lag the centered cross moments
form a matrix martingale. Apply symmetric dilation and Matrix Azuma,
take a union bound, and use the rectangular least-squares estimate.
All matrix error bounds below use the Euclidean operator norm.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset Concentration Real Matrix
open scoped Matrix.Norms.L2Operator Classical
noncomputable section

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
  {k n : ℕ} {γ κ Δ ε : ℝ}

omit [DecidableEq X] in
/-- A bound on every matrix-vector product bounds the Euclidean operator norm. -/
theorem OperatorBound.norm_le {C : Matrix X U ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : OperatorBound C r) : ‖C‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun v => h v.ofLp

/-- A uniform gain bound controls the Euclidean operator norm of the transition matrix. -/
theorem norm_le_of_gain {A : Matrix X X ℝ} (hγ : 0 ≤ γ)
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ) : ‖A‖ ≤ γ := by
  apply OperatorBound.norm_le hγ
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact bounded_of_gain gain v

private theorem one_lag [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (w : ℕ → X → ℝ) (j : Fin (k+1))
    (hn : 0 < n) (hγ : 0 < γ) (he : 0 < ε)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖estimate A B w n k j.val ω - A^j.val * B‖}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤ ((Fintype.card X : ℝ) + Fintype.card U) *
      exp (-(n:ℝ) * ε ^ 2 / (8 * (4 * Fintype.card U * γ) ^ 2)) := by
  let Ω := Cube (n*(k+1)) U
  let Z := fun t (ω : Ω) => ∑ i ∈ range t, blockError A B w k j.val i ω
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have step (t : ℕ) (ω : Ω) : Z (t+1) ω - Z t ω = blockError A B w k j.val t ω := by
    simp only [Z, sum_range_succ, add_sub_cancel_left]
  have prob := MatrixAzuma.rectangular_azuma (Z := Z) (label := past k)
    (p := fun _ => (Fintype.card Ω : ℝ)⁻¹) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hc.ne') (fun _ => by simp [Z]) (block_known A B w j)
    (fun t ht a => by
      simp_rw [step]
      rw [← Finset.smul_sum, block_center A B w j t ht a, smul_zero])
    (fun t ht ω _ => by
      rw [step]
      exact OperatorBound.norm_le (by positivity : 0 ≤ 4 * (Fintype.card U : ℝ) * γ)
        (operator_of_frobenius (block_bound A B w j hγ.le gain hb hw t ht ω)))
    hn (by positivity) he
  refine le_trans ?_ prob
  rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold Z
  rw [block_sum A B w hn j ω, norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2.le (by positivity)

private theorem union_failure {Ω I : Type*} [Fintype Ω] [Fintype I] [Nonempty I]
    (bad : I → Ω → Prop) [∀ j, DecidablePred (bad j)] [DecidablePred (fun ω => ∃ j, bad j ω)]
    (h : ∀ j, (↑(#{ω | bad j ω}) : ℝ) / Fintype.card Ω ≤ Δ / Fintype.card I) :
    (↑(#{ω | ∃ j, bad j ω}) : ℝ) / Fintype.card Ω ≤ Δ := by
  let s := fun j => univ.filter (bad j)
  have eq : univ.filter (fun ω => ∃ j, bad j ω) = univ.biUnion s := by
    ext ω
    simp [s]
  rw [eq]
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (↑(∑ j, #(s j)) : ℝ) / Fintype.card Ω := by
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ = ∑ j, (↑(#(s j)) : ℝ) / Fintype.card Ω := by rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ ∑ _j : I, Δ / Fintype.card I := sum_le_sum fun j _ => h j
    _ = Δ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hi.ne']

/-- The block length is k+1. The number of blocks is n. -/
def momentRadius (X U : Type*) [Fintype X] [Fintype U] (n k : ℕ) (γ Δ : ℝ) :=
  12 * (Fintype.card U : ℝ) * γ * √(1 / (n:ℝ) * logSize X U k Δ)

/-- Lemma 8.2 by the matrix Azuma proof in the book. -/
theorem moments_azuma [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (w : ℕ → X → ℝ) (hn : 0 < n) (hk : 0 < k) (hγ : 0 < γ) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1) :
    (↑(#{ω : Cube (n*(k+1)) U | ∃ j : Fin (k+1),
      momentRadius X U n k γ Δ < ‖estimate A B w n k j.val ω - A^j.val * B‖}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  have hp := (logSize_bound X U hk hd hd').1
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < momentRadius X U n k γ Δ := by unfold momentRadius; positivity
  apply union_failure (Δ := Δ) (fun (j : Fin (k+1)) ω =>
    momentRadius X U n k γ Δ < ‖estimate A B w n k j.val ω - A^j.val * B‖)
  intro j
  refine (one_lag A B w j hn hγ hr gain hb hw).trans ?_
  rw [Fintype.card_fin, Nat.cast_succ]
  have expo : -(n:ℝ) * momentRadius X U n k γ Δ ^ 2 / (8 * (4 * Fintype.card U * γ) ^ 2)
      ≤ -logSize X U k Δ := by
    unfold momentRadius
    rw [mul_pow (_ * γ), Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr expo) (by positivity)) ?_
  unfold logSize
  rw [exp_neg, exp_log (by positivity)]
  apply le_of_eq
  field_simp

/-- The Chapter 8 sample budget makes the moment error small enough for reconstruction. -/
theorem momentRadius_tolerance (X U : Type*) [Fintype X] [Fintype U]
    (hn : 0 < n) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ) (he : 0 < ε)
    (hp : 0 < logSize X U k Δ)
    (budget : 2304 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    √(k:ℝ) * momentRadius X U n k γ Δ ≤ ε * (1 / √κ) / (4 * γ) := by
  have hkp : 0 < κ := by linarith
  have hgp : 0 < γ := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  unfold momentRadius
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (_ * γ), Real.sq_sqrt (by positivity),
    div_pow, mul_pow ε, div_pow, Real.sq_sqrt hkp.le]
  field_simp at budget ⊢
  linarith only [budget]

/-- Theorem 8.1. The proof goes through Lemma 8.2 and Lemma 8.4.
The constant 2304 uses k+1 in the logarithm. See identify_book for k. -/
theorem identify_azuma [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (rank : (blocks k 0 (moments A B)).rank = Fintype.card X)
    (gram : let C := blocks k 0 (moments A B)
            ∀ z, ‖((C * Cᵀ)⁻¹).toEuclideanLin z‖ ≤ κ * ‖z‖)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (fit : ∀ ω, let H := fun j => estimate A B w n k j ω
                IsFrobFit (est ω) (blocks k 0 H) (blocks k 1 H))
    (budget : 2304 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖estimate A B w n k 0 ω - B‖ ∨
      ε < ‖est ω - A‖}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  have hg : 0 < γ := by linarith
  have hkp : 0 < κ := by linarith
  have hp := (logSize_bound X U hk hd hd').1
  have hs : 1 / √κ ≤ 1 := div_le_self zero_le_one (one_le_sqrt.mpr hκ)
  have cond := excited_of_gram hkp rank gram
  have tol := momentRadius_tolerance X U hn hγ hκ he hp budget
  have op := norm_le_of_gain (A := A) hg.le gain
  refine le_trans ?_ (moments_azuma A B w hn hk hg hd hd' (gain _) hb hw)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! good
  have hδ : 0 ≤ momentRadius X U n k γ Δ := by unfold momentRadius; positivity
  have pair := reconstruct_op_target (H := fun j => estimate A B w n k j ω)
    hk hγ (by positivity) hs he he' hδ op cond tol
    (fun j hj => good ⟨j, Nat.lt_succ_of_le hj⟩) (fit ω)
  exact (mem_filter.mp hω).2.elim (not_lt_of_ge pair.1) (not_lt_of_ge pair.2)

end
end LeanOptimization.OnlineControl.Identification
