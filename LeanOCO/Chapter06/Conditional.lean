module

public import LeanOCO.Chapter06.Bandit
public import LeanOptimization.FirstOrder.Conditional

/-! # Conditional means and the test in Definition 6.4 -/

public section

namespace LeanOCO.Chapter06
open MeasureTheory

/-- A conditional mean with respect to the entire observed history passes
every integrable continuous test of the current play. -/
theorem UnbiasedAt.of_condExp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x g d : Ω → E}
    (hm : m ≤ mΩ) (hx : StronglyMeasurable[m] x)
    (hg : Integrable g P) (hc : P[g | m] =ᵐ[P] d) : UnbiasedAt P x g d := by
  intro v hv hi
  exact LeanOptimization.integral_inner_sub_condExp_eq_zero hm
    (hv.comp_stronglyMeasurable hx) hg hc hi

end LeanOCO.Chapter06
