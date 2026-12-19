module

public import LeanOCO.Chapter11.Rates
public import Mathlib.Analysis.Real.Sqrt

/-!
# An explicit sample size for Exercise 4

Writing a = 16k/(γ²ε), it suffices to take m ≥ 16a log²(a/δ).
The bound holds for every larger sample as well.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open Real

private theorem invert_rate {a M δ : ℝ} (ha : 16 ≤ a) (hm : 2 ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : 16 * a * log (a/δ)^2 ≤ M) :
    a * log (M/δ)^2 ≤ M := by
  have ha0 : 0 < a := by linarith
  have hm0 : 0 < M := by linarith
  have h16 : 16 ≤ a/δ := (le_div_iff₀ hd).mpr (by linarith)
  have hl : 0 ≤ log (a/δ) := log_nonneg (by linarith)
  let s := √(M/a)
  have hp : 0 < s := by unfold s; positivity
  have hsq : s^2 = M/a := sq_sqrt (by positivity)
  have hlarge : 4 * log (a/δ) ≤ s := by
    apply (sq_le_sq₀ (show 0 ≤ 4 * log (a/δ) by positivity) hp.le).mp
    rw [hsq, le_div_iff₀ ha0]
    linarith only [hs]
  have hfactor : M/δ = 16 * (a/δ) * (s/4)^2 := by
    rw [div_pow, hsq]
    field_simp
    ring
  have hlog : log (M/δ) ≤ s := by
    rw [hfactor, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    norm_num
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 16) h16,
      log_le_sub_one_of_pos (by positivity : 0 < s/4), hlarge]
  have hn : 0 ≤ log (M/δ) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hb := pow_le_pow_left₀ hn hlog 2
  rw [hsq, le_div_iff₀ ha0, mul_comm] at hb
  exact hb

/-- An explicit sufficient sample size for the error bound in §11.2.4. -/
theorem sufficient_sample_size {m k : ℕ} {γ δ ε : ℝ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 16 * (16 * k / (γ^2 * ε)) * log ((16 * k / (γ^2 * ε)) / δ)^2 ≤ (m : ℝ)) :
    16 * k * log (m/δ)^2 / (γ^2 * m) ≤ ε := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 16 ≤ 16 * k / (γ^2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hk1, pow_le_pow_left₀ hg.le hg' 2,
      mul_le_mul_of_nonneg_left he' (sq_nonneg γ)]
  have hb := invert_rate ha hm2 hd hd' hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb]

end LeanOCO.Chapter11
