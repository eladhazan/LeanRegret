module

public import LeanOptimization.OnlineControl.Learning
public import LeanOptimization.OnlineControl.Nonlinear
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Prediction with vector outputs and randomized learners

For Theorem 11.5 use the feature map that multiplies each coefficient
block by its filtered input and sums the results. In Theorem 12.1 the
seed can have an arbitrary distribution. The hard initial state is
chosen once for that distribution and cannot depend on the realized seed.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl
open Finset MeasureTheory

/-- Vector-output form of Theorem 11.5. The gradient identity is the
adjoint of the feature map applied to twice the current residual. -/
theorem vector_filter_regret {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {T : ℕ} {D G : ℝ} {K : Set E} {x g : ℕ → E}
    (z : ℕ → E →ₗ[ℝ] Y) (y : ℕ → Y)
    (run : IsProjectedRun K T (convexRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (diam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (grad : ∀ t < T, ‖g t‖ ≤ G)
    (adj : ∀ t < T, ∀ v, inner ℝ (g t) v =
      2 * inner ℝ (z t (x t) - y t) (z t v)) :
    (∑ t ∈ range T, ‖y t - z t (x t)‖ ^ 2) -
      (⨅ u : K, ∑ t ∈ range T, ‖y t - z t u.val‖ ^ 2) ≤ 2 * G * D * Real.sqrt T := by
  refine prediction_regret (fun t p => z t p) (fun t a => ‖y t - a‖^2)
    run hK hD hG diam grad ?_
  intro t ht u _
  rw [adj t ht, map_sub, norm_sub_rev (y t), norm_sub_rev (y t)]
  have h := norm_add_sq_real (z t (x t) - y t) (z t u - z t (x t))
  rw [show z t (x t) - y t + (z t u - z t (x t)) = z t u - y t by abel] at h
  linarith only [h, sq_nonneg ‖z t u - z t (x t)‖]

open Nonlinear in
/-- Theorem 12.1 for any random seed with integrable cumulative losses. -/
theorem randomized_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) [NeZero d] {T : ℕ} (hT : d ≤ T)
    (g : Ω → ℕ → (ℕ → ℝ) → ℝ)
    (online : ∀ r t y z, (∀ i < t, y i = z i) → g r t y = g r t z)
    (hi : ∀ ω : Fin d → Bool, Integrable (fun r =>
      ∑ t ∈ range T, (signStream ω t - g r t (signStream ω))^2) μ) :
    ∃ ω : Fin d → Bool, (d : ℝ) ≤ ∫ r,
      ∑ t ∈ range T, (signStream ω t - g r t (signStream ω))^2 ∂μ := by
  let c := fun (ω : Fin d → Bool) (r : Ω) =>
    ∑ t ∈ range T, (signStream ω t - g r t (signStream ω))^2
  have bound (r : Ω) : (∑ _ω : Fin d → Bool, (d : ℝ)) ≤ ∑ ω, c ω r := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast Fintype.card_pos)).mp
      (sign_lower_bound d hT (g r) (online r))
  have h := integral_mono (integrable_const _) (integrable_finsetSum _ (fun ω _ => hi ω)) bound
  rw [integral_finsetSum _ (fun ω _ => hi ω), integral_const, probReal_univ, one_smul] at h
  by_contra! he
  exact h.not_gt (sum_lt_sum_of_nonempty univ_nonempty (fun ω _ => he ω))

end LeanOptimization.OnlineControl
