module

public import LeanOCO.Chapter02.Projection

/-!
# Algorithm 3, the distance estimates, and Polyak descent

Hazan, *Introduction to Online Convex Optimization*, §§2.2.1–2.2.3.
The model inequalities are stated on the entire space. The lower model
can use any subgradient selection, including at the minimizer.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Finset Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {u x x₀ : E} {α β : ℝ} {T : ℕ}

/-- The global strong convexity inequality with a chosen subgradient at each point. -/
def LowerModel (f : E → ℝ) (g : E → E) (α : ℝ) : Prop :=
  ∀ x y, f x + inner ℝ (g x) (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- The global smoothness inequality. -/
def UpperModel (f : E → ℝ) (g : E → E) (β : ℝ) : Prop :=
  ∀ x y, f y ≤ f x + inner ℝ (g x) (y - x) + β / 2 * ‖y - x‖ ^ 2

theorem LowerModel.support (h : LowerModel f g α) (ha : 0 ≤ α) : LowerModel f g 0 := by
  intro x y
  have hn : 0 ≤ α / 2 * ‖y - x‖ ^ 2 := by positivity
  linarith only [hn, h x y]

/-- Lemma 2.4(1). A short segment from the minimizer removes the need
to assume a particular subgradient is chosen there. -/
theorem LowerModel.distance_le (h : LowerModel f g α) (hmin : ∀ z, f u ≤ f z) (x : E) :
    α / 2 * ‖x - u‖ ^ 2 ≤ f x - f u := by
  let b := α / 2 * ‖x - u‖ ^ 2
  have hl : Tendsto (fun s : ℝ => b * (1 - s)) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun s : ℝ => b * (1 - s)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    simpa only [sub_zero, mul_one] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  let z := u + s • (x - u)
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have hx := h z x
  have hu := h z u
  rw [show x - z = (1 - s) • (x - u) by
        unfold z
        rw [sub_smul, one_smul]
        abel,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hq.le] at hx
  rw [show u - z = -(s • (x - u)) by unfold z; abel,
      inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hp.le] at hu
  apply le_of_mul_le_mul_left _ hp
  dsimp only [b]
  linarith only [mul_le_mul_of_nonneg_left hx hp.le,
    mul_le_mul_of_nonneg_left hu hq.le, hmin z]

/-- Lemma 2.4(3). Test the quadratic upper model at the full gradient step. -/
theorem UpperModel.gradient_le (h : UpperModel f g β) (hb : 0 < β)
    (hmin : ∀ z, f u ≤ f z) (x : E) : ‖g x‖ ^ 2 / (2 * β) ≤ f x - f u := by
  have hm := (hmin _).trans (h x (x - β⁻¹ • g x))
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hm
  field_simp at hm ⊢
  linarith only [hm]

/-- Lemma 2.4(2). Global smoothness forces the gradient at the minimum to vanish. -/
theorem UpperModel.gap_le_distance (h : UpperModel f g β) (hb : 0 < β)
    (hmin : ∀ z, f u ≤ f z) (x : E) : f x - f u ≤ β / 2 * ‖x - u‖ ^ 2 := by
  have hh := h.gradient_le hb hmin u
  rw [sub_self, div_le_iff₀ (by positivity), zero_mul] at hh
  have hz : g u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  have ht := h u x
  rw [hz, inner_zero_left] at ht
  linarith

/-- Lemma 2.4(4), by completing the square in the lower model. -/
theorem LowerModel.gap_le_gradient (h : LowerModel f g α) (ha : 0 < α) (x u : E) :
    f x - f u ≤ ‖g x‖ ^ 2 / (2 * α) := by
  have hx := h x u
  rw [← neg_sub x u, inner_neg_right, norm_neg] at hx
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hx ha.le,
    mul_le_mul_of_nonneg_left (real_inner_le_norm (g x) (x - u)) ha.le,
    sq_nonneg (‖g x‖ - α * ‖x - u‖)]

/-- A zero gradient gives a zero step. With a supporting gradient, such a
point is already optimal. -/
noncomputable def polyakStep (f : E → ℝ) (g : E → E) (fmin : ℝ) (x : E) : E :=
  x - ((f x - fmin) / ‖g x‖ ^ 2) • g x

/-- Algorithm 3 uses the known optimal value, without the minimizing point. -/
noncomputable def polyak (f : E → ℝ) (g : E → E) (fmin : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => polyakStep f g fmin (polyak f g fmin x₀ t)

section Best
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem best_exists (f : E → ℝ) (x : ℕ → E) (T : ℕ) :
    ∃ t ≤ T, ∀ j ≤ T, f (x t) ≤ f (x j) := by
  obtain ⟨t, ht, hm⟩ := (range (T + 1)).exists_min_image (fun i => f (x i))
    ⟨0, mem_range.mpr (Nat.zero_lt_succ T)⟩
  exact ⟨t, Nat.le_of_lt_succ (mem_range.mp ht),
    fun j hj => hm j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩

/-- Return a best iterate among all T+1 points, including the initial point. -/
noncomputable def bestIterate (f : E → ℝ) (x : ℕ → E) (T : ℕ) : E :=
  x (best_exists f x T).choose

theorem bestIterate_mem (f : E → ℝ) (x : ℕ → E) (T : ℕ) :
    ∃ j ≤ T, bestIterate f x T = x j :=
  ⟨_, (best_exists f x T).choose_spec.1, rfl⟩

theorem bestIterate_le (f : E → ℝ) (x : ℕ → E) {j : ℕ} (hj : j ≤ T) :
    f (bestIterate f x T) ≤ f (x j) :=
  (best_exists f x T).choose_spec.2 j hj

theorem bestIterate_le_average (f : E → ℝ) (x : ℕ → E) (u : E) (ht : 0 < T) :
    f (bestIterate f x T) - f u ≤ (∑ t ∈ range T, (f (x t) - f u)) / T := by
  rw [le_div_iff₀ (by positivity)]
  have hs : ∑ _t ∈ range T, (f (bestIterate f x T) - f u) ≤
      ∑ t ∈ range T, (f (x t) - f u) :=
    sum_le_sum fun t hm => sub_le_sub (bestIterate_le f x (mem_range.mp hm).le) le_rfl
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm] using hs

end Best

/-- A division-free form of Polyak descent that also works for a zero gradient. -/
theorem LowerModel.polyak_descent (h : LowerModel f g α) (ha : 0 ≤ α)
    (hmin : ∀ z, f u ≤ f z) (x : E) :
    (f x - f u) ^ 2 + α * (f x - f u) * ‖x - u‖ ^ 2 ≤
      ‖g x‖ ^ 2 * (‖x - u‖ ^ 2 - ‖polyakStep f g (f u) x - u‖ ^ 2) := by
  have hgap := sub_nonneg.mpr (hmin x)
  have hs := h x u
  rw [← neg_sub x u, inner_neg_right, norm_neg] at hs
  by_cases hz : g x = 0
  · rw [hz, inner_zero_left] at hs
    have he : f x = f u := by
      linarith only [hgap, hs, show 0 ≤ α / 2 * ‖x - u‖ ^ 2 by positivity]
    simp [he, hz]
  · have hn := norm_pos_iff.mpr hz
    unfold polyakStep
    rw [sub_right_comm x _ u, norm_sub_sq_real (x - u), real_inner_smul_right, real_inner_comm (g x),
        norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hs hgap]

/-- Equation (2.2), with no division by a nonzero norm required at the optimum. -/
theorem LowerModel.polyak_progress (h : LowerModel f g 0)
    (hmin : ∀ z, f u ≤ f z) (x : E) :
    ‖polyakStep f g (f u) x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - (f x - f u) ^ 2 / ‖g x‖ ^ 2 := by
  by_cases hz : g x = 0
  · simp [polyakStep, hz]
  rw [le_sub_comm, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _), mul_comm _ (‖g x‖ ^ 2)]
  simpa using h.polyak_descent le_rfl hmin x

end LeanOCO.Chapter02
