module

public import LeanControl.SpectralPrediction

/-! Exercises 11.3–11.6. The reversal, the Hilbert trace and FIR weights. -/

@[expose] public section
namespace ControlSolutions.Hankel
open LeanOptimization.OnlineControl.Spectral Finset Matrix Real
noncomputable section
variable {n T : ℕ}

/-- The reversal matrix, with coordinates numbered from zero. -/
def reverseMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val + j.val + 1 = n then 1 else 0

theorem reversal (v : Fin n → ℝ) (i : Fin n) :
    (reverseMatrix n *ᵥ v) i = v i.rev := by
  have he (j : Fin n) : i.val + j.val + 1 = n ↔ j = i.rev := by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  simp [reverseMatrix, mulVec, dotProduct, he]

/-- 11.3. The reversal squares to the identity and fails positive
semidefiniteness as soon as the first and last coordinates differ. -/
theorem reversal_example (hn : 1 < n) :
    reverseMatrix n * reverseMatrix n = 1 ∧ ¬ (reverseMatrix n).PosSemidef := by
  constructor
  · apply Matrix.mulVec_injective
    funext x i
    rw [one_mulVec, ← mulVec_mulVec, reversal, reversal, Fin.rev_rev]
  · let a : Fin n := ⟨0, by omega⟩
    have hne : a ≠ a.rev := by
      rw [Ne, Fin.ext_iff, Fin.val_rev]
      simp only [a]; omega
    let v : Fin n → ℝ := Pi.single a 1 - Pi.single a.rev 1
    intro h
    have he := h.dotProduct_mulVec_nonneg v
    have hs : star v = v := by ext; simp
    rw [hs] at he
    change 0 ≤ (Pi.single a 1 - Pi.single a.rev 1) ⬝ᵥ (reverseMatrix n *ᵥ v) at he
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, reversal, reversal,
      Fin.rev_rev] at he
    norm_num [v, Pi.single_apply, hne, hne.symm] at he

/-- Every eigenvalue of an involution, even over the complex numbers, is ±1. -/
theorem reversal_spectrum {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (eig : ∀ i, v i.rev = μ * v i) : μ = 1 ∨ μ = -1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h; exact hv (funext h)
  have h := eig i.rev
  rw [Fin.rev_rev, eig i, ← mul_assoc, ← sq] at h
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  exact mul_right_cancel₀ hi (by rw [one_pow, one_mul, ← h])

/-- 11.4(a). Each entry is a moment of the scalar impulse response. -/
theorem entry (i j : Fin T) :
    (∫ a : ℝ in (0:ℝ)..1, a ^ i.val * a ^ j.val) = H T i j := by
  simp_rw [← pow_add]
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
  rfl

theorem trace_formula (T : ℕ) :
    (H T).trace = ∑ i ∈ range T, 1 / (2 * (i : ℝ) + 1) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [H, two_mul]

private theorem log_bounds {x : ℝ} (hx : 0 < x) :
    log (x+2) - log x ≤ 2 / x ∧ 2 / (x+2) ≤ log (x+2) - log x := by
  rw [← log_div (by positivity) hx.ne']
  constructor
  · exact (log_le_sub_one_of_pos (by positivity : 0 < (x+2)/x)).trans_eq (by field_simp; ring)
  · refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (by positivity : 0 < (x+2)/x))
    rw [inv_div]; field_simp; ring

/-- 11.4(c). Explicit bounds with additive error at most one. -/
theorem trace_bounds (T : ℕ) :
    log (2 * (T : ℝ) + 1) / 2 ≤ (H T).trace ∧
    (H T).trace ≤ 1 + log (2 * (T : ℝ) + 1) / 2 := by
  rw [trace_formula]
  suffices h : log (2 * (T : ℝ) + 1) / 2 ≤ ∑ i ∈ range T, 1 / (2 * (i : ℝ) + 1) ∧
      (∑ i ∈ range T, 1 / (2 * (i : ℝ) + 1)) + 1 / (2 * (T : ℝ) + 1) ≤
        1 + log (2 * (T : ℝ) + 1) / 2 from
    ⟨h.1, (le_add_of_nonneg_right (by positivity)).trans h.2⟩
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, Nat.cast_succ, show 2 * ((T : ℝ) + 1) + 1 = 2 * T + 1 + 2 by ring]
    obtain ⟨lo, hi⟩ := log_bounds (show 0 < 2 * (T : ℝ) + 1 by positivity)
    simp only [div_eq_mul_inv] at lo hi ih ⊢
    constructor <;> linarith only [lo, hi, ih.1, ih.2]

/-- 11.5. The two roots and their ratio. -/
theorem two :
    H 2 = !![1,1/2;1/2,1/3] ∧
    (∀ μ : ℝ, (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ H 2 *ᵥ v = μ • v) ↔
      μ = (4 + √13) / 6 ∨ μ = (4 - √13) / 6) ∧
    ((4 + √13) / 6) / ((4 - √13) / 6) = (29 + 8 * √13) / 3 := by
  have mat : H 2 = !![1,1/2;1/2,1/3] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  refine ⟨mat, fun x => ?_, ?_⟩
  · have e (v : Fin 2 → ℝ) : H 2 *ᵥ v = x • v ↔ (H 2 - x • 1) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    simp_rw [e]
    rw [Matrix.exists_mulVec_eq_zero_iff, mat, det_fin_two]
    have hp : (1-x)*(1/3-x) - (1/2)*(1/2) =
        (x - (4+√13)/6) * (x - (4-√13)/6) := by nlinarith only [hs]
    have het := congrArg (· = (0:ℝ)) hp
    simpa [sub_eq_zero, mul_eq_zero] using (iff_of_eq het)
  · have hp : 0 < 4 - √13 := by nlinarith only [hs]
    rw [div_eq_iff (by positivity)]
    nlinarith only [hs]

/-- 11.6(a). The FIR weight is the synthesis matrix times the feature weights. -/
theorem equivalent (Φ : Matrix (Fin T) (Fin n) ℝ) (θ : Fin n → ℝ) (u : Fin T → ℝ) :
    θ ⬝ᵥ (Φᵀ *ᵥ u) = (Φ *ᵥ θ) ⬝ᵥ u := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- 11.6(b). With a complete basis, analysis followed by synthesis is exact. -/
theorem complete (Φ : Matrix (Fin T) (Fin T) ℝ) (orth : Φ * Φᵀ = 1) (w : Fin T → ℝ) :
    Φ *ᵥ (Φᵀ *ᵥ w) = w := by
  rw [mulVec_mulVec, orth, one_mulVec]

/-- 11.3. For every n ≥ 2 both signs occur. The sum and difference of the
first and last coordinate vectors have eigenvalues 1 and -1. -/
theorem reversal_indefinite (hn : 1 < n) :
    ∃ u v : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧
      reverseMatrix n *ᵥ u = u ∧ reverseMatrix n *ᵥ v = -v := by
  let a : Fin n := ⟨0, by omega⟩
  have hne : a ≠ a.rev := by
    rw [Ne, Fin.ext_iff, Fin.val_rev]
    simp only [a]; omega
  let e : Fin n → ℝ := Pi.single a 1
  let f : Fin n → ℝ := Pi.single a.rev 1
  have flip (i j : Fin n) : i.rev = j ↔ i = j.rev := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  refine ⟨e + f, e - f, ?_, ?_, ?_, ?_⟩
  · intro h
    simpa [e, f, Pi.single_apply, hne] using congrFun h a
  · intro h
    simpa [e, f, Pi.single_apply, hne] using congrFun h a
  · funext i
    rw [reversal]
    simp [e, f, Pi.single_apply, flip, add_comm]
  · funext i
    rw [reversal]
    simp [e, f, Pi.single_apply, flip]

end
end ControlSolutions.Hankel
