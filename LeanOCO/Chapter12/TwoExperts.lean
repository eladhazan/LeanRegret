module

public import LeanOCO.Chapter12.Extension
public import Mathlib.Analysis.Convex.Hull

/-!
# The two-expert example, §12.2.2

The same quadratic loss on [-1,1] gives regret T/2 for every realization
of the sampled signs. Its tangent lines beyond the endpoints preserve the
global Lipschitz bound. The linear feedback depends on the sign just drawn.
-/

@[expose] public section

namespace LeanOCO.Chapter12.TwoExperts

open Finset LeanOCO.Chapter02

variable {p : ℝ → ℝ} {w : ℕ → ℝ} {T : ℕ}

/-- The quadratic on the decision interval, extended by its endpoint tangents. -/
noncomputable def loss (x : ℝ) : ℝ :=
  if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2

theorem loss_on_interval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    loss x = x ^ 2 / 2 := ite_eq_left (abs_le.mpr hx)

/-- On the interval the quadratic upper and lower models coincide. -/
theorem quadratic_remainder {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    loss y = loss x + x * (y - x) + (y - x) ^ 2 / 2 := by
  rw [loss_on_interval hx, loss_on_interval hy]
  ring

/-- Each tangent of the quadratic on the interval supports the whole extension. -/
private theorem tangent {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (y : ℝ) :
    x * y - x ^ 2 / 2 ≤ loss y := by
  unfold loss
  split
  · linarith only [sq_nonneg (x - y)]
  · rename_i hy
    have h := mul_nonneg (sub_nonneg.mpr (abs_le.mpr hx)) (sub_nonneg.mpr (le_of_not_ge hy))
    have hs := sq_nonneg (1 - |x|)
    have hp := le_abs_self (x * y)
    rw [abs_mul] at hp
    linarith only [h, hs, hp, sq_abs x]

private theorem attained (x : ℝ) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, loss x = u * x - u ^ 2 / 2 := by
  unfold loss
  split
  · rename_i hx
    exact ⟨x, abs_le.mp hx, by ring⟩
  · rcases le_total 0 x with h | h
    · exact ⟨1, by norm_num [Set.mem_Icc], by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, by norm_num [Set.mem_Icc], by rw [abs_of_nonpos h]; ring⟩

theorem loss_convex : ConvexOn ℝ Set.univ loss := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨u, hu, he⟩ := attained (a * x + b * y)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (tangent hu x) ha,
    mul_le_mul_of_nonneg_left (tangent hu y) hb, congrArg (fun r => r * u ^ 2) hab]

theorem loss_lipschitz : LipschitzWith 1 loss := by
  have aux (x y : ℝ) : loss x - loss y ≤ |x - y| := by
    obtain ⟨u, hu, he⟩ := attained x
    calc
      loss x - loss y ≤ u * (x - y) := by linarith only [he, tangent hu y]
      _ ≤ |u * (x - y)| := le_abs_self _
      _ ≤ |x - y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hu)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by linarith only [aux y x, abs_sub_comm x y], aux x y⟩

/-- The equal mixture is feasible and minimizes the cumulative loss. -/
theorem best_mixture (T : ℕ) :
    0 ∈ convexHull ℝ ({-1, 1} : Set ℝ) ∧
    ∀ x : ℝ, (∑ _t ∈ range T, loss 0) ≤ ∑ _t ∈ range T, loss x := by
  constructor
  · have ha : (-1 : ℝ) ∈ convexHull ℝ ({-1, 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hb : (1 : ℝ) ∈ convexHull ℝ ({-1, 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have h := convex_convexHull ℝ ({-1, 1} : Set ℝ) ha hb (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [show (1/2 : ℝ) • (-1 : ℝ) + (1/2 : ℝ) • (1 : ℝ) = 0 by norm_num [smul_eq_mul]] at h
    exact h
  · intro x
    apply sum_le_sum
    intro _ _
    have h := tangent (x := 0) (by norm_num [Set.mem_Icc]) x
    rw [loss_on_interval (x := 0) (by norm_num [Set.mem_Icc])]
    norm_num at h ⊢
    exact h

private theorem sign_mem {x : ℝ} (hx : x = -1 ∨ x = 1) :
    x ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hx with rfl | rfl <;> norm_num [Set.mem_Icc]

/-- With γ = 1, rescaling and projecting leave each sampled sign unchanged. -/
theorem projected_sign (hp : ∀ x, IsProjection (Set.Icc (-1 : ℝ) 1) x (p x))
    {x : ℝ} (hx : x = -1 ∨ x = 1) : p (x / 1) = x := by
  have h := distance_zero hp (sign_mem hx)
  rw [distance, norm_eq_zero, sub_eq_zero] at h
  rw [div_one, ← h]

/-- A valid subgradient of the penalized loss at any point of the interval,
including both endpoints and the initial mean zero. -/
theorem supporting_slope (hp : ∀ x, IsProjection (Set.Icc (-1 : ℝ) 1) x (p x))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (y : ℝ) :
    penalize p 1 loss x + inner ℝ x (y - x) ≤ penalize p 1 loss y := by
  have hd : 0 ≤ distance p y := norm_nonneg _
  simp only [penalize, NNReal.coe_one, one_mul, distance_zero hp hx, add_zero,
    Real.inner_apply, loss_on_interval hx]
  linarith only [hd, tangent hx y]

/-- Against the best fixed mixture the gap is exactly T/2 on every sample path. -/
theorem quadratic_regret (hp : ∀ x, IsProjection (Set.Icc (-1 : ℝ) 1) x (p x))
    (hw : ∀ t < T, w t = -1 ∨ w t = 1) :
    (∑ t ∈ range T, loss (p (w t / 1))) - (∑ _t ∈ range T, loss 0) = (T : ℝ) / 2 := by
  have h (t : ℕ) (ht : t ∈ range T) : loss (p (w t / 1)) = 1 / 2 := by
    have hs := hw t (mem_range.mp ht)
    rw [projected_sign hp hs, loss_on_interval (sign_mem hs)]
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  rw [sum_congr rfl h, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    loss_on_interval (x := 0) (by norm_num [Set.mem_Icc])]
  ring

/-- For G = 1 and D = 2, the feedback has slope w/4. -/
noncomputable def feedback (w x : ℝ) : ℝ := w * x / 4

theorem feedback_range {x y z : ℝ} (hx : x = -1 ∨ x = 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    feedback x y - feedback x z ≤ 1 := by
  unfold feedback
  rcases hx with rfl | rfl <;> linarith only [hy.1, hy.2, hz.1, hz.2]

/-- Even though each loss has range at most one, the resulting cumulative
loss is T/4 and one of the two experts has nonpositive cumulative loss. -/
theorem linear_regret (hw : ∀ t < T, w t = -1 ∨ w t = 1) :
    (∑ t ∈ range T, feedback (w t) (w t)) = (T : ℝ) / 4 ∧
    min (∑ t ∈ range T, feedback (w t) (-1)) (∑ t ∈ range T, feedback (w t) 1) ≤ 0 := by
  constructor
  · have h (t : ℕ) (ht : t ∈ range T) : feedback (w t) (w t) = 1 / 4 := by
      rcases hw t (mem_range.mp ht) with hs | hs <;> norm_num [feedback, hs]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
    ring
  · have h : (∑ t ∈ range T, feedback (w t) (-1)) + (∑ t ∈ range T, feedback (w t) 1) = 0 := by
      rw [← sum_add_distrib]
      exact sum_eq_zero fun t _ => by unfold feedback; ring
    rcases le_total (∑ t ∈ range T, feedback (w t) 1) 0 with hs | hs
    · exact (min_le_right _ _).trans hs
    · exact (min_le_left _ _).trans (by linarith only [h, hs])

end LeanOCO.Chapter12.TwoExperts
