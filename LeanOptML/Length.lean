module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Epoch lengths for Algorithm 11

C = 2048 suffices, including at the boundary of the constraint set.
The estimate works for any larger integer length as well.
-/

@[expose] public section

namespace LeanOptML.Chapter07

open Real

variable {α L p κ : ℝ} {T : ℕ}

theorem length_conditions (hk : 1 ≤ κ) (hp : 0 < p) (hp1 : p < 1)
    (ht : 2048 * κ^2 * log (2 * κ / p) ≤ (T : ℝ)) :
    0 < T ∧ 16 * κ^2 * (1 + log T) ≤ (T : ℝ) ∧
      2048 * κ^2 * log (1 / p) ≤ (T : ℝ) := by
  have hk0 : 0 < κ := by linarith
  have hu : 2 ≤ 2 * κ / p := by
    rw [le_div_iff₀ hp]
    linarith
  have hu' : 0 < log (2 * κ / p) := log_pos (by linarith)
  have ht0 : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) ht
  refine ⟨by exact_mod_cast ht0, ?_, ?_⟩
  · have h2 := log_le_log (by norm_num : (0 : ℝ) < 2) hu
    have hκ := log_le_log hk0 (show κ ≤ 2 * κ / p by
      rw [le_div_iff₀ hp]
      nlinarith)
    have h := log_le_sub_one_of_pos (show 0 < (T : ℝ) / (2^6 * κ^2) by positivity)
    rw [log_div ht0.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    have hx : 1 + log T ≤ (T : ℝ) / (2^6 * κ^2) + 8 * log (2 * κ / p) := by
      linarith only [h, h2, hκ]
    have he : 16 * κ^2 * ((T : ℝ) / (2^6 * κ^2)) = (T : ℝ) / 4 := by
      field_simp
      ring
    linarith only [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 16 * κ^2 by positivity),
      he, ht, ht0.le]
  · have h := log_le_log (show 0 < (1:ℝ)/p by positivity)
      (div_le_div_of_nonneg_right (show (1:ℝ) ≤ 2 * κ by linarith) hp.le)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ht

theorem error_budget (ha : 0 < α) (hl : α ≤ L) (hp : 0 < p) (hp1 : p < 1)
    (ht : 2048 * (L / α)^2 * log (2 * (L / α) / p) ≤ (T : ℝ)) (D : ℝ) :
    2 * L^2 * D^2 * (1 + log T) / (α * T) +
      (4 * L * D^2) * √(2 * log (1 / p) / T) ≤ α * D^2 / 4 := by
  obtain ⟨hT, h1, h2⟩ := length_conditions ((one_le_div ha).mpr hl) hp hp1 ht
  have hL : 0 < L := ha.trans_le hl
  have hT' : 0 < (T : ℝ) := by positivity
  have hdet : 2 * L^2 * (1 + log T) / (α * T) ≤ α / 8 := by
    field_simp at h1 ⊢
    linarith only [h1]
  have hs : √(2 * log (1 / p) / T) ≤ α / (32 * L) := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    field_simp at h2 ⊢
    linarith only [h2]
  have hs' : 4 * L * √(2 * log (1 / p) / T) ≤ α / 8 := by
    rw [le_div_iff₀ (by positivity)] at hs
    linarith
  calc
    _ = (2 * L^2 * (1 + log T) / (α * T) +
        4 * L * √(2 * log (1 / p) / T)) * D^2 := by ring
    _ ≤ (α / 8 + α / 8) * D^2 := mul_le_mul_of_nonneg_right (add_le_add hdet hs') (sq_nonneg D)
    _ = _ := by ring

end LeanOptML.Chapter07
