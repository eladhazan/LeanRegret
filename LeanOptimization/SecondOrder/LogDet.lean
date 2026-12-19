module

public import LeanOptimization.Adaptive.Metric
public import LeanOptimization.SecondOrder.OnlineCurvature
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Log determinant bounds and rank-one information gain

Adapted from LeanOCO Chapter 4. The tangent inequality for arbitrary
positive definite matrices controls the determinant by the trace.
A rank-one update admits a stronger inequality via the determinant
lemma applied backwards from the updated matrix. Its leverage score
lies in `[0,1)` and the log determinant gain covers a second-order term.
-/

@[expose] public section

namespace LeanOptimization.OnlineNewton

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

/-- Factor a positive definite real matrix by taking square roots of its
eigenvalues. The factor need not itself be symmetric. -/
theorem exists_mul_conjTranspose (ha : A.PosDef) :
    ∃ C : Matrix ι ι ℝ, A = C * Cᴴ := by
  let d : ι → ℝ := fun i => Real.sqrt (ha.1.eigenvalues i)
  have he : diagonal d * (diagonal d)ᴴ = diagonal (RCLike.ofReal ∘ ha.1.eigenvalues : ι → ℝ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    change d i * d i = ha.1.eigenvalues i
    exact Real.mul_self_sqrt (ha.eigenvalues_pos i).le
  refine ⟨(ha.1.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d, ha.1.spectral_theorem.trans ?_⟩
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, ← he, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Summing log x ≤ x − 1 over the eigenvalues gives the tangent
inequality at the identity. -/
theorem logdet_le_trace_sub_card (ha : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι := by
  have hd : A.det = ∏ i, ha.1.eigenvalues i := ha.1.det_eq_prod_eigenvalues
  have ht : A.trace = ∑ i, ha.1.eigenvalues i := ha.1.trace_eq_sum_eigenvalues
  rw [hd, ht, Real.log_prod (fun i _ => (ha.eigenvalues_pos i).ne')]
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := univ) (fun i _ => Real.log_le_sub_one_of_pos (ha.eigenvalues_pos i))

/-- Write A⁻¹ = C Cᵀ and apply the scalar spectral bound
to Cᵀ B C, whose trace equals that of A⁻¹ B. -/
theorem trace_sub_le_logdet (ha : A.PosDef) (hb : B.PosDef) :
    Matrix.trace (A⁻¹ * (A - B)) ≤ Real.log (A.det / B.det) := by
  obtain ⟨C, hc⟩ := exists_mul_conjTranspose ha.inv
  have hdet : C.det * Cᴴ.det = A.det⁻¹ := by
    rw [← det_mul, ← hc, det_nonsing_inv, Ring.inverse_eq_inv]
  have hcn : C.det ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne (inv_ne_zero ha.det_pos.ne'))
  have hp := hb.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hcn)
  have hd : (Cᴴ * B * C).det = (A.det / B.det)⁻¹ := by
    rw [det_mul, det_mul, div_eq_mul_inv, mul_inv, inv_inv, ← hdet]
    ring
  have ht := logdet_le_trace_sub_card hp
  rw [hd, Real.log_inv, trace_mul_cycle, ← hc] at ht
  rw [Matrix.mul_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    trace_sub, trace_one]
  linarith only [ht]

variable {v : ι → ℝ}

/-- Apply the determinant lemma to `A = B - vvᵀ`. The cost involves
the inverse used in the actual update, evaluated after adding `vvᵀ`. -/
theorem det_before_update (hb : B.PosDef) (hstep : B = A + vecMulVec v v) :
    A.det = B.det * (1 - v ⬝ᵥ (B⁻¹ *ᵥ v)) := by
  have hf : A = B * (1 + vecMulVec (-(B⁻¹ *ᵥ v)) v) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.det_pos.ne'), one_mulVec,
      neg_vecMulVec, hstep, add_neg_cancel_right]
  rw [hf, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_neg, sub_eq_add_neg]

/-- Leverage lies strictly below one, even in the first round. -/
theorem leverage_mem (ha : A.PosDef) (hb : B.PosDef) (hstep : B = A + vecMulVec v v) :
    v ⬝ᵥ (B⁻¹ *ᵥ v) ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨Adaptive.energy_nonneg hb.inv.posSemidef v, ?_⟩
  have h := ha.det_pos
  rw [det_before_update hb hstep] at h
  exact sub_pos.mp (pos_of_mul_pos_right h hb.det_pos.le)

/-- Retain half the squared leverage in addition to the standard bound. -/
theorem leverage_with_square (ha : A.PosDef) (hb : B.PosDef)
    (hstep : B = A + vecMulVec v v) :
    v ⬝ᵥ (B⁻¹ *ᵥ v) + (v ⬝ᵥ (B⁻¹ *ᵥ v)) ^ 2 / 2 ≤
      Real.log B.det - Real.log A.det := by
  have hv := leverage_mem ha hb hstep
  rw [det_before_update hb hstep, Real.log_mul hb.det_pos.ne' (sub_pos.mpr hv.2).ne']
  have h := log_one_sub (b := 0) le_rfl (by simpa using hv.1) hv.2
  simp only [add_zero, mul_one] at h
  linarith only [h]

section Prior

variable {S : ℕ → Matrix ι ι ℝ} {g : ℕ → ι → ℝ} {T : ℕ}

omit [DecidableEq ι] in
/-- Positive definiteness propagates from any positive definite prior. -/
theorem posDef (h0 : (S 0).PosDef)
    (hu : ∀ t < T, S (t+1) = S t + vecMulVec (g t) (g t)) (t : ℕ) (ht : t ≤ T) :
    (S t).PosDef := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hu t ht]
    exact (ih (Nat.le_of_succ_le ht)).add_posSemidef (by
      simpa using posSemidef_vecMulVec_self_star (g t))

/-- Post-update leverage of each gradient. -/
noncomputable def leverage (S : ℕ → Matrix ι ι ℝ) (g : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  g t ⬝ᵥ ((S (t+1))⁻¹ *ᵥ g t)

/-- The trajectory keeps its actual log determinant, including a general prior. -/
theorem leverage_sum_corrected (h0 : (S 0).PosDef)
    (hu : ∀ t < T, S (t+1) = S t + vecMulVec (g t) (g t)) :
    (∑ t ∈ range T, leverage S g t) + (∑ t ∈ range T, leverage S g t ^ 2) / 2 ≤
      Real.log (S T).det - Real.log (S 0).det := by
  rw [sum_div, ← sum_add_distrib, ← sum_range_sub (fun t => Real.log (S t).det) T]
  apply sum_le_sum
  intro t ht
  have h := mem_range.mp ht
  exact leverage_with_square (posDef h0 hu t h.le) (posDef h0 hu (t+1) h) (hu t h)

/-- Compare a positive definite matrix with a scalar matrix of at least
the same trace. This is the arithmetic-geometric mean inequality for
the eigenvalues, derived here from the log determinant inequality. -/
theorem logdet_le_scalar {M : Matrix ι ι ℝ} (hM : M.PosDef) {a : ℝ} (ha : 0 < a)
    (htr : M.trace ≤ a * Fintype.card ι) :
    Real.log M.det ≤ (Fintype.card ι : ℝ) * Real.log a := by
  have hI : (a • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul ha
  have hinv : (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
      Matrix.one_mul]
  have h := trace_sub_le_logdet hI hM
  rw [Real.log_div hI.det_pos.ne' hM.det_pos.ne', hinv, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul, trace_sub, trace_smul, smul_eq_mul, trace_one, det_smul,
    det_one, mul_one, Real.log_pow] at h
  exact sub_nonneg.mp ((mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr htr)).trans h)

end Prior

variable {A : ℕ → Matrix ι ι ℝ} {g : ℕ → ι → ℝ} {ε G : ℝ} {T : ℕ}

/-- The regularizer makes all matrix iterates positive definite. -/
theorem ons_posDef (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (t : ℕ) (ht : t ≤ T) : (A t).PosDef := by
  exact posDef (S := A) (by rw [h0]; exact PosDef.one.smul hε) hstep t ht

/-- The trace is the initial trace plus the sum of squared gradient norms. -/
theorem ons_trace (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    (A T).trace = ε * Fintype.card ι + ∑ t ∈ range T, g t ⬝ᵥ g t := by
  have he : (∑ t ∈ range T, g t ⬝ᵥ g t) = (A T).trace - (A 0).trace := by
    rw [← sum_range_sub (fun t => (A t).trace) T]
    apply sum_congr rfl
    intro t ht
    rw [hstep t (mem_range.mp ht), trace_add, trace_vecMulVec, add_sub_cancel_left]
  rw [he, h0, trace_smul, trace_one, smul_eq_mul, add_sub_cancel]

/-- For one rank-one update, the leverage cost is bounded by the change
in log determinant. -/
theorem ons_leverage_step {M N : Matrix ι ι ℝ} {v : ι → ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hstep : N = M + vecMulVec v v) :
    v ⬝ᵥ (N⁻¹ *ᵥ v) ≤ Real.log N.det - Real.log M.det := by
  exact le_trans (le_add_of_nonneg_right (by positivity)) (leverage_with_square hM hN hstep)

theorem ons_leverage_telescope (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      Real.log (A T).det - Real.log (A 0).det := by
  exact (le_add_of_nonneg_right (by positivity)).trans
    (leverage_sum_corrected (ons_posDef hε h0 hstep 0 (Nat.zero_le _)) hstep)

variable [Nonempty ι]

/-- A bound using only the realized gradient energy. -/
theorem leverage_sum_data_corrected (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    (∑ t ∈ range T, leverage A g t) + (∑ t ∈ range T, leverage A g t ^ 2) / 2 ≤
      (Fintype.card ι : ℝ) * Real.log
        (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) / ((Fintype.card ι : ℝ) * ε)) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  have hT := ons_posDef hε h0 hstep T le_rfl
  have ha : 0 < (A T).trace / n := div_pos hT.trace_pos hn
  have hdet := logdet_le_scalar hT ha (div_mul_cancel₀ (A T).trace hn.ne').symm.le
  refine (leverage_sum_corrected (ons_posDef hε h0 hstep 0 (Nat.zero_le _)) hstep).trans ((sub_le_sub_right hdet _).trans ?_)
  · rw [h0, det_smul, det_one, mul_one, Real.log_pow, ← mul_sub,
      ← Real.log_div ha.ne' hε.ne', ons_trace h0 hstep]
    have he (s : ℝ) : (ε * n + s) / n / ε = 1 + s / (n * ε) := by
      field_simp
    exact le_of_eq (congrArg (fun z => n * Real.log z) (he _))

theorem ons_leverage_sum_data (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log
        (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) / ((Fintype.card ι : ℝ) * ε)) := by
  exact (le_add_of_nonneg_right (by positivity)).trans (leverage_sum_data_corrected hε h0 hstep)

/-- The sharper uniform bound obtained by averaging over the dimension. -/
theorem ons_leverage_sum_sharp (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G ^ 2) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + T * G ^ 2 / ((Fintype.card ι : ℝ) * ε)) := by
  have hsum : ∑ t ∈ range T, g t ⬝ᵥ g t ≤ T * G ^ 2 := by
    simpa using sum_le_sum (s := range T) (fun t ht => hg t (mem_range.mp ht))
  have hs : 0 ≤ ∑ t ∈ range T, g t ⬝ᵥ g t := by
    exact sum_nonneg fun t _ => sum_nonneg fun i _ => mul_self_nonneg _
  refine (ons_leverage_sum_data hε h0 hstep).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right hsum (by positivity)))) (by positivity)

/-- The leverage sum in the proof of Theorem 4.5. -/
theorem ons_leverage_sum (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G ^ 2) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + T * G ^ 2 / ε) := by
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  refine (ons_leverage_sum_sharp hε h0 hstep hg).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hε (le_mul_of_one_le_left hε.le hn))

end LeanOptimization.OnlineNewton
