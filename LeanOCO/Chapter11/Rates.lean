module

public import LeanOCO.Chapter11.EG
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Round and compression bounds for boosting

Section 11.2.4 and Exercise 4. The logarithms are natural. The integer
rounding cost is absorbed in the upper bound on the horizon.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open Real

variable {m k T : ℕ} {γ δ : ℝ}

private theorem half_log (hm : 2 ≤ m) : 1/2 ≤ log (m : ℝ) := by
  have ht : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith only [h, log_le_log (by norm_num : (0 : ℝ) < 2) ht]

noncomputable def rounds (m : ℕ) (γ : ℝ) : ℕ := ⌈2 * log m / γ^2⌉₊

/-- The regret at rate γ is at most half the cumulative edge. -/
theorem rounds_spec (hm : 2 ≤ m) (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    0 < rounds m γ ∧
    log m / (2*γ) + (rounds m γ : ℝ) * γ / 4 ≤ rounds m γ * γ / 2 ∧
    (rounds m γ : ℝ) ≤ 3 * log m / γ^2 := by
  have hl := half_log hm
  have hp : 0 < log (m : ℝ) := by linarith
  have lo : 2 * log m / γ^2 ≤ (rounds m γ : ℝ) := Nat.le_ceil _
  have hi : (rounds m γ : ℝ) < 2 * log m / γ^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * log m / γ^2)
  refine ⟨?_, ?_, hi.le.trans ?_⟩
  · have ht : (0 : ℝ) < rounds m γ := lt_of_lt_of_le (by positivity) lo
    exact_mod_cast ht
  · rw [div_le_iff₀ (by positivity)] at lo
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [lo]
  · have hu : 1 ≤ log m / γ^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hl, pow_le_pow_left₀ hg.le hg' 2]
    rw [show 3 * log m / γ^2 = 2 * log m / γ^2 + log m / γ^2 by ring]
    exact add_le_add le_rfl hu

/-- For a compression of size at most half the sample, the displayed
rate satisfies the exact confidence inequality of Chapter 9. -/
theorem compression_rate (hm : 2 ≤ m) (hk : 1 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ht : (T : ℝ) ≤ 3 * log m / γ^2)
    (hs : 2 * (T*k) ≤ m) :
    (↑(T*k) : ℝ) * log m + log (1/δ) ≤
      (8 * k * log (m/δ)^2 / (γ^2 * m)) * (m-T*k : ℕ) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0 : ℝ) < m := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := half_log hm
  have hL : log m ≤ log (m/δ) :=
    log_le_log hm' ((le_div_iff₀ hd).mpr (by simpa using mul_le_mul_of_nonneg_left hd' hm'.le))
  have hdL : log (1/δ) ≤ log (m/δ) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hp : 0 ≤ log (m/δ) := by linarith
  have hb : γ^2 ≤ (k : ℝ) * log (m/δ) := by
    refine le_trans ?_ (le_mul_of_one_le_left hp hk')
    linarith only [hl, hL, pow_le_pow_left₀ hg.le hg' 2]
  have hc : γ^2 * log (1/δ) ≤ (k : ℝ) * log (m/δ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hdL (sq_nonneg γ),
      mul_le_mul_of_nonneg_right hb hp]
  have htt : (T : ℝ) * γ^2 ≤ 3 * log (m/δ) :=
    ((le_div_iff₀ (by positivity)).mp ht).trans (by linarith only [hL])
  have ha : γ^2 * ((T : ℝ) * k * log m) ≤ 3 * k * log (m/δ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ γ^2 * T * k by positivity),
      mul_le_mul_of_nonneg_right htt (show 0 ≤ (k : ℝ) * log (m/δ) by positivity)]
  have hmhalf : (m : ℝ) ≤ 2 * ((m - T*k : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 2 * (m-T*k) by omega)
  rw [Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha hm'.le, mul_le_mul_of_nonneg_right hc hm'.le,
    mul_le_mul_of_nonneg_left hmhalf (show 0 ≤ 4 * (k : ℝ) * log (m/δ)^2 by positivity)]

/-- Enlarging the constant also covers small samples, where the
claimed upper bound on a probability is already at least one. -/
theorem compression_rate_or_trivial (hm : 2 ≤ m) (hk : 1 ≤ k) (hg : 0 < γ)
    (hg' : γ ≤ 1/2) (hd : 0 < δ) (hd' : δ ≤ 1) (ht : (T : ℝ) ≤ 3 * log m / γ^2) :
    1 ≤ 16 * k * log (m/δ)^2 / (γ^2 * m) ∨
    (T*k < m ∧ (↑(T*k) : ℝ) * log m + log (1/δ) ≤
      (16 * k * log (m/δ)^2 / (γ^2 * m)) * (m-T*k : ℕ)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0 : ℝ) < m := by linarith
  by_cases hs : 2 * (T*k) ≤ m
  · refine Or.inr ⟨by omega, (compression_rate hm hk hg hg' hd hd' ht hs).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (by positivity)
    linarith only [show 0 ≤ (k : ℝ) * log (m/δ)^2 by positivity]
  left
  have hL : log m ≤ log (m/δ) :=
    log_le_log hm' ((le_div_iff₀ hd).mpr (by simpa using mul_le_mul_of_nonneg_left hd' hm'.le))
  have hl := (half_log hm).trans hL
  have hp : 0 ≤ log (m/δ) := by linarith
  have hmT : (m : ℝ) ≤ 2 * ((T : ℝ) * k) := by
    exact_mod_cast (show m ≤ 2 * (T*k) by omega)
  have htt : (T : ℝ) * γ^2 ≤ 3 * log (m/δ) :=
    ((le_div_iff₀ (by positivity)).mp ht).trans (by linarith only [hL])
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hmT (sq_nonneg γ),
    mul_le_mul_of_nonneg_right htt (show (0 : ℝ) ≤ k by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (k : ℝ) * log (m/δ) by positivity),
    show 0 ≤ (k : ℝ) * log (m/δ)^2 by positivity]

end LeanOCO.Chapter11
