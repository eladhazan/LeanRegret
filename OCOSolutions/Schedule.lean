module

public import OCOSolutions.Geometry

@[expose] public section

/-!
# A horizon-free smoothing schedule for Exercise 6.5

Time is zero based. The learner keeps an unscaled iterate, uses a smaller
radius to play than to compare, and takes a projected step on the original
body. The comparison pays the cost of contraction and the variance of
the estimator from one potential increment.
-/

set_option autoImplicit false

namespace OCOSolutions.Geometry

open Metric LeanOCO.Chapter06.FKM

noncomputable section

variable {n H : ℝ}

/-- The cube-root factor in the estimator on round t+1. -/
def clock (t : ℕ) : ℝ := ((t : ℝ) + 1) ^ (1/3 : ℝ)

/-- The outer ball is used only to compare against a fixed action. -/
def outerRadius (t : ℕ) : ℝ := 1 / (1 + clock t)

/-- This is the actual query radius. -/
def innerRadius (n : ℝ) (t : ℕ) : ℝ := n * outerRadius t / (n+1)

theorem clock_ge_one (t : ℕ) : 1 ≤ clock t :=
  Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)

theorem clock_pos (t : ℕ) : 0 < clock t := zero_lt_one.trans_le (clock_ge_one t)

theorem clock_cube (t : ℕ) : clock t ^ 3 = (t : ℝ) + 1 := by
  unfold clock
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem outerRadius_pos (t : ℕ) : 0 < outerRadius t := by
  have := clock_pos t
  unfold outerRadius
  positivity

theorem outerRadius_le_half (t : ℕ) : outerRadius t ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [clock_ge_one t] : 2 ≤ 1 + clock t)

theorem innerRadius_pos (hn : 0 < n) (t : ℕ) : 0 < innerRadius n t := by
  have := outerRadius_pos t
  unfold innerRadius
  positivity

theorem innerRadius_lt (hn : 0 < n) (t : ℕ) : innerRadius n t < outerRadius t := by
  unfold innerRadius
  rw [div_lt_iff₀ (by positivity)]
  linarith [outerRadius_pos t]

theorem radius_diff (hn : 0 < n) (t : ℕ) :
    outerRadius t - innerRadius n t = innerRadius n t / n := by
  unfold innerRadius
  field_simp
  ring

theorem radius_scaling (hn : 0 < n) (t : ℕ) :
    (1 - outerRadius t) * (n / innerRadius n t) = (n+1) * clock t := by
  have := clock_pos t
  unfold innerRadius outerRadius
  field_simp
  ring

/-- A closed form for the telescoping bound. -/
def scheduleBudget (n H : ℝ) (t : ℕ) : ℝ :=
  3 * ((n+1)^2 / H + 1) * (t : ℝ) ^ (2/3 : ℝ)

@[simp] theorem scheduleBudget_zero (n H : ℝ) : scheduleBudget n H 0 = 0 := by
  simp [scheduleBudget, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]

/-- For a and b the cube roots of t+1 and t, the polynomial inequality
2(a³-b³) ≤ 3a(a²-b²) is just (a-b)²(a+2b) ≥ 0. -/
theorem clock_increment (t : ℕ) :
    2 / clock t ≤ 3 * (((t : ℝ)+1)^(2/3 : ℝ) - (t : ℝ)^(2/3 : ℝ)) := by
  let b := (t : ℝ) ^ (1/3 : ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb3 : b ^ 3 = (t : ℝ) := by
    unfold b
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h2 (x : ℝ) (hx : 0 ≤ x) : x ^ (2/3 : ℝ) = (x ^ (1/3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  rw [h2 _ (by positivity), h2 (t : ℝ) (by positivity), div_le_iff₀ (clock_pos t)]
  change 2 ≤ 3 * (clock t ^ 2 - b ^ 2) * clock t
  have := clock_pos t
  linarith only [clock_cube t, hb3, mul_nonneg (sq_nonneg (clock t - b))
    (show 0 ≤ clock t + 2*b by positivity)]

/-- Pay the variance of this estimate and the price of contracting the
comparator. No summation of a harmonic series is needed. -/
theorem schedule_increment (hH : 0 < H) (n : ℝ) (t : ℕ) :
    ((n+1) * clock t)^2 / (2 * (H / 4 * ((t : ℝ)+1))) + 2 * outerRadius t ≤
      scheduleBudget n H (t+1) - scheduleBudget n H t := by
  have ha := clock_pos t
  have hvar : ((n+1) * clock t)^2 / (2 * (H / 4 * ((t : ℝ)+1))) =
      (n+1)^2 / H * (2 / clock t) := by
    rw [← clock_cube t]
    field_simp
    ring
  have hR : outerRadius t ≤ 1 / clock t :=
    one_div_le_one_div_of_le ha (le_add_of_nonneg_left zero_le_one)
  have hi := mul_le_mul_of_nonneg_left (clock_increment t)
    (show 0 ≤ (n+1)^2 / H + 1 by positivity)
  rw [hvar]
  unfold scheduleBudget
  rw [Nat.cast_succ]
  simp only [div_eq_mul_inv] at hi hR ⊢
  linarith only [hi, hR]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

/-- Chain rule for the scaled center. Exactly one evaluation is used. -/
def scheduledEstimate (t : ℕ) (f : E → ℝ) (z : E) (v : Dir) : E :=
  (1 - outerRadius t) • estimate (innerRadius dimE t) f ((1 - outerRadius t) • z) v

theorem scheduledEstimate_eq [FiniteDimensional ℝ E] [Nontrivial E]
    (t : ℕ) (f : E → ℝ) (z : E) (v : Dir) :
    scheduledEstimate t f z v =
      ((dimE + 1) * clock t * f (query (innerRadius dimE t)
        ((1 - outerRadius t) • z) v)) • (v : E) := by
  have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
  rw [scheduledEstimate, estimate, smul_smul, ← mul_assoc, radius_scaling hn]

theorem scheduledEstimate_bound [FiniteDimensional ℝ E] [Nontrivial E]
    (t : ℕ) (f : E → ℝ) (z : E) (v : Dir)
    (hunit : |f (query (innerRadius dimE t) ((1 - outerRadius t) • z) v)| ≤ 1) :
    ‖scheduledEstimate t f z v‖ ≤ (dimE+1) * clock t := by
  have := clock_pos t
  rw [scheduledEstimate_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (dimE+1) * clock t)]
  exact mul_le_of_le_one_right (by positivity) hunit

/-- The effective curvature on the fixed domain is at least H/4. -/
theorem scheduled_comparison (hH : 0 < H) (t : ℕ) (x u g : E) {L : ℝ}
    (hl : L + H/2 * ‖(1-outerRadius t) • x - (1-outerRadius t) • u‖^2 ≤
      inner ℝ ((1-outerRadius t) • x - (1-outerRadius t) • u) g + 2 * outerRadius t) :
    L + H/8 * ‖x-u‖^2 ≤ inner ℝ (x-u) ((1-outerRadius t) • g) + 2 * outerRadius t := by
  have hr : 1/2 ≤ 1 - outerRadius t := by linarith [outerRadius_le_half t]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hr 2
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - outerRadius t),
    real_inner_smul_left] at hl
  rw [real_inner_smul_right]
  linarith only [hl, mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ H * ‖x-u‖^2 by positivity)]

/-- The projection inequality before averaging over the fresh direction. -/
theorem scheduled_projection (hH : 0 < H) (t : ℕ) {x z u g : E}
    (hd : ‖z-u‖ ≤ ‖x - (4 / (H * ((t : ℝ)+1))) • g - u‖)
    (hg : ‖g‖ ≤ (n+1) * clock t) :
    H/8 * ((t : ℝ)+1) * ‖z-u‖^2 + inner ℝ (x-u) g + 2 * outerRadius t ≤
      H/8 * ((t : ℝ)+1) * ‖x-u‖^2 + scheduleBudget n H (t+1) - scheduleBudget n H t := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) hg 2
  have hp : H/8 * ((t : ℝ)+1) * ‖z-u‖^2 + inner ℝ (x-u) g ≤
      H/8 * ((t : ℝ)+1) * ‖x-u‖^2 + ((n+1) * clock t)^2 / (2 * (H/4 * ((t : ℝ)+1))) := by
    rw [show x - (4 / (H * ((t : ℝ)+1))) • g - u =
          x - u - (4 / (H * ((t : ℝ)+1))) • g by abel,
      norm_sub_sq_real (x-u) _, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 4 / (H * ((t : ℝ)+1))),
      real_inner_smul_right] at hs
    field_simp at hs ⊢
    linarith only [hs, hb]
  linarith only [hp, schedule_increment hH n t]

end
end OCOSolutions.Geometry
