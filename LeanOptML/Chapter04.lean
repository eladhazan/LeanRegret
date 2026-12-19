module

public import LeanOptimization.Reductions.OnlineToBatch
public import LeanOCO.Chapter03.MeasureLowerBound
public import LeanOCO.Chapter03.MeasureSGD
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Optimization for Machine Learning · Chapter 4

The online-to-batch result draws a **round** uniformly, including repeated
decisions with their multiplicity. The hypotheses allow an arbitrary law of
examples. We need independence only between a prediction and its current
example. The projected updates, sign-game lower bound and noisy gradient
model are those of LeanOCO. Round zero is the first round in the notes.
-/

@[expose] public section

namespace LeanOptML.Chapter04

open Finset MeasureTheory ProbabilityTheory LeanOCO.Chapter03

section Generalization

variable {Ω H Z : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]

/-- A fresh example replaces the current loss by the population risk,
even when the current decision is random. -/
theorem fresh_example {X : Ω → H} {Y : Ω → Z} {loss : H × Z → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hlaw : P.map Y = ν)
    (hfresh : IndepFun X Y P) (hi : Integrable loss ((P.map X).prod ν)) :
    Integrable (fun ω => loss (X ω, Y ω)) P ∧
    (∫ ω, ∫ z, loss (X ω, z) ∂ν ∂P) = ∫ ω, loss (X ω, Y ω) ∂P := by
  exact (LeanOptimization.OnlineToBatch.fresh_example hx hy hlaw hfresh hi).2

/-- Lemma 4.1. The left side is the expectation over an independent
uniform index and the entire run. No convexity or finite hypothesis
space is required. The regret upper bound holds against a fixed u. -/
theorem random_iterate {T : ℕ} (hT : 0 < T) (loss : H × Z → ℝ)
    (X : ℕ → Ω → H) (Y : ℕ → Ω → Z) (u : H) (R : ℝ)
    (hx : ∀ t < T, Measurable (X t)) (hy : ∀ t < T, Measurable (Y t))
    (hlaw : ∀ t < T, P.map (Y t) = ν) (hfresh : ∀ t < T, IndepFun (X t) (Y t) P)
    (hi : ∀ t < T, Integrable loss ((P.map (X t)).prod ν))
    (hu : Integrable (fun z => loss (u, z)) ν)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, loss (X t ω, Y t ω) ≤
      (∑ t ∈ range T, loss (u, Y t ω)) + R) :
    (∑ t ∈ range T, ∫ ω, ∫ z, loss (X t ω, z) ∂ν ∂P) / (T : ℝ) ≤
      (∫ z, loss (u, z) ∂ν) + R / T := by
  have hpos : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simpa using hT
  have h := LeanOptimization.OnlineToBatch.random_iterate loss X Y u
    (fun _ _ => zero_le_one) hpos hx hy hlaw hfresh hi hu (integrable_const R) (by
      filter_upwards [hr] with ω hω
      simp only [one_mul, sum_sub_distrib]
      exact sub_le_iff_le_add'.mpr hω)
  simpa using h

end Generalization

section Online

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {T : ℕ} {D G α : ℝ} {x g : ℕ → E} {f : ℕ → E → ℝ}

/-- Theorem 4.2 (Algorithm 4). The imported result has coefficient 3/2. -/
theorem online_gradient_descent (run : IsOGDRun K T (ogdRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      3 * G * D * Real.sqrt T := by
  refine (run.regret_le_best hK hD hG hd hg hsub).trans ?_
  linarith only [show 0 ≤ G * D * Real.sqrt T by positivity]

/- Theorem 4.3. The independent random signs already give the expectation
lower bound in dimension one. The second version fixes one sequence in
advance, even for an arbitrary independent random seed. -/
export LeanOCO.Chapter03 (measure_expected_regret_lower_bound measure_regret_lower_bound)

/-- Theorem 4.4. Keep the actual squared gradients in the intermediate
bound. Indices start at zero, so the first denominator is 2α. -/
theorem strongly_convex (run : IsOGDRun K T (ogdStrongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) + α / 2 * ‖z - x t‖ ^ 2 ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      (∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1))) ∧
    (∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1))) ≤
      G ^ 2 / (2 * α) * (1 + Real.log T) := by
  refine ⟨LeanOptimization.regret_inf ⟨_, run.start⟩ ?_, LeanOptimization.observed_le_log hα hg⟩
  intro u hu
  exact run.projected.strong_observed hK hα hu (fun t ht => hsub t ht u hu)

end Online

section Stochastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Set E} {T : ℕ} {D G : ℝ} {f : E → ℝ} {grad : E → E}
    {x g : Ω → ℕ → E}

/-- Theorem 4.5 (Algorithm 5). Only the second moment is bounded.
The imported inequality even gives the smaller coefficient 3/2. -/
theorem stochastic_gradient_descent (hne : K.Nonempty)
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, LeanOCO.Chapter06.UnbiasedAt P (fun ω => x ω t) (fun ω => g ω t)
      (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, ∀ u ∈ K, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) ≤
      (⨅ z : K, f z.val) + 3 * G * D / Real.sqrt T := by
  refine (sgd_measure_bound_best hne run hf hD hG hT hd hsub hunb hi he hs hg).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith only [Real.sqrt_nonneg (T : ℝ)]))

end Stochastic

end LeanOptML.Chapter04

