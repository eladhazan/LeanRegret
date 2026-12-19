module

public import LeanOCO.Chapter02.Smoothing
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The unit-ball formulation of Algorithm 6

Scaling the domain of integration multiplies both the integral and its
normalizing volume by the same dimension-dependent factor.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {δ : ℝ}

/-- The radius-δ average is exactly the expectation of f(x + δv) for
v uniform on the closed unit ball. -/
theorem ballSmooth_unitBall (hδ : 0 < δ) (f : E → ℝ) (x : E) :
    ballSmooth μ δ f x =
      (∫ v in closedBall (0 : E) 1, f (x + δ • v) ∂μ) / μ.real (closedBall (0 : E) 1) := by
  have he := Measure.setIntegral_comp_smul_of_pos μ (fun z => f (x + z))
    (closedBall (0 : E) 1) hδ
  rw [_root_.smul_closedBall δ 0 zero_le_one, smul_zero, Real.norm_of_nonneg hδ.le,
    mul_one, smul_eq_mul] at he
  rw [ballSmooth_center, he, Measure.addHaar_real_closedBall' μ 0 hδ.le]
  ring

end LeanOCO.Chapter02
