import LeanRegret
import LeanOCO

/-! Regression checks for projection, adaptive observations and ball smoothing.
Import the public roots so the tests also check what a downstream user sees. -/

open MeasureTheory Metric LeanOCO.Chapter02 LeanOCO.Chapter06 LeanOCO.Chapter06.FKM
open scoped MatrixOrder

section
variable {ι : Type*} [Fintype ι]

-- Changing the target mass preserves the nearest-point certificate.
example (u v : ι → ℝ) (θ m : ℝ)
    (hp : ∑ i, LeanOptimization.Simplex.threshold u θ i = m)
    (hv : ∀ i, 0 ≤ v i) (hm : ∑ i, v i = m) :
    ∑ i, (u i - LeanOptimization.Simplex.threshold u θ i)^2 ≤ ∑ i, (u i - v i)^2 :=
  (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans
    (LeanOptimization.Simplex.pythagorean hp hv hm)

-- Each positive definite metric supplies its own trace budget.
example [DecidableEq ι] [Nonempty ι] (A X : Matrix ι ι ℝ)
    (ha : A.PosDef) (hx : X.PosDef) :
    (CFC.sqrt A).trace ^ 2 / X.trace ≤ (X⁻¹ * A).trace :=
  ((LeanOptimization.Adaptive.optimal_trace_budget ha hx.trace_pos).2.2.2 X hx le_rfl).1

-- A common transition and zero comparison costs preserve a uniform energy bound.
example {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (step : S → Ω → S)
    (F : ι → ℕ → S → ℝ) (B : ℝ)
    (hs : ∀ s, Measurable (step s)) (hf : ∀ i r, Measurable (F i r))
    (h0 : ∀ s, ∑ i, F i 0 s ^ 2 ≤ B)
    (h : ∀ i r s, F i (r+1) s ^ 2 ≤ ∫ z, F i r (step s z) ^ 2 ∂μ)
    (n : ℕ) (s : S) : ∑ i, F i n s ^ 2 ≤ B := by
  simpa using LeanOptimization.Sampling.sum_sq_forecast_le μ (fun _ => step) F
    (fun _ _ _ => 0) (fun _ => 0) (fun _ => hs) hf h0
    (by simpa using h) (by simp) n s
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} {δ R : ℝ}

-- The expected estimator is independent of the choice of baseline.
example (hf : Continuous f) (hd : 0 < δ) (x : E) (a b : ℝ) :
    (∫ v, centeredEstimate δ f x a v ∂uniformSphere μ) =
      ∫ v, centeredEstimate δ f x b v ∂uniformSphere μ :=
  (centeredEstimate_unbiased μ hf hd x a).gradient.symm.trans
    (centeredEstimate_unbiased μ hf hd x b).gradient

-- At zero curvature the two-radius estimate requires only convexity and boundedness.
example {K : Set E} (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdr : δ < R) (hr : R ≤ 1)
    (hm : R - δ = δ / (Module.finrank ℝ E : ℝ))
    {x u : E} (hx : x ∈ shrink K R) (hu : u ∈ K)
    (hf : ConvexOn ℝ K f) (hunit : ∀ y ∈ K, |f y| ≤ 1) :
    sphereAverage μ δ f x - f u ≤
      inner ℝ (x - (1-R) • u) (∫ v, estimate δ f x v ∂uniformSphere μ) + 2*R := by
  simpa only [zero_div, zero_mul, add_zero] using
    two_radius_bound μ hf.1 hb hd hdr hr hm hx hu le_rfl (strongConvexOn_zero.mpr hf) hunit
end
