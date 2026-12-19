import LeanOptimization

/-!
# A three-round test of the stochastic hypothesis

A fair sign is drawn once and reused as the oracle output in every round.
Each round has zero mean error after averaging over the two trajectories.
This is too weak for the weighted SGD guarantee. The error must be tested
against the actual displacement, as in `linearAverage_expected_bound`.
-/

namespace DependentNoise

open LeanOptimization Finset

noncomputable def mean (h : ℝ → ℝ) : ℝ := (h 1 + h (-1)) / 2
noncomputable def f (z : ℝ) : ℝ := z ^ 2 / 2

/-- Start at the minimizer and use the same sign for all three updates. -/
noncomputable def x (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => x s t - linearRate 1 t * s

theorem valid_run (s : ℝ) :
    IsProjectedRun Set.univ 3 (linearRate 1) (x s) (fun _ => s) := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro t _ z _
  simp only [x, smul_eq_mul, sub_self, norm_zero]
  exact norm_nonneg _

theorem convex : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ p q hp hq h
  simp only [f, smul_eq_mul]
  have he : q = 1 - p := by linarith
  have hn := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a - b))
  rw [he] at hn ⊢
  linarith only [hn]

/-- The reference direction is `z` and the curvature is one. -/
theorem model (z u : ℝ) :
    f z - f u + 1 / 2 * ‖z - u‖ ^ 2 = inner ℝ z (z - u) := by
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
  unfold f
  ring

theorem marginal (t : ℕ) :
    mean (fun s => s - x s t) = 0 ∧ mean (fun s => ‖s‖ ^ 2) = 1 := by
  have h : x (-1) t = -x 1 t := by
    induction t with
    | zero => simp [x]
    | succ t ih => simp only [x, ih]; ring
  dsimp only [mean]
  rw [h]
  constructor
  · ring
  · norm_num [Real.norm_eq_abs]

/-- At the second play the error pairing has strictly negative mean. -/
theorem second_pairing :
    mean (fun s => inner ℝ (s - x s 1) (x s 1 - 0)) = -2 := by
  norm_num [mean, x, linearRate, Real.inner_apply]

/-- The predicted bound at T = 3, α = G = 1 would be 1/2. -/
theorem counterexample :
    mean (fun s => f (linearAverage 3 (x s))) - f 0 = 49 / 72 ∧
    (2 : ℝ) / (1 * (3 + 1)) < mean (fun s => f (linearAverage 3 (x s))) - f 0 := by
  norm_num [mean, f, linearAverage_eq_sum, sum_range_succ, smul_eq_mul, x, linearRate]

end DependentNoise
