module

public import LeanControl.PredictionBounds

/-! Exercise 13.1. The full ball requires exponentially many centers.
The centers need not be inside the ball. -/
@[expose] public section
namespace ControlSolutions.Grid

open MeasureTheory Metric Module

theorem lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R ε : ℝ} {a : E} (hR : 0 ≤ R) (he : 0 < ε) (s : Finset E)
    (net : ∀ x ∈ closedBall a R, ∃ z ∈ s, dist x z ≤ ε) :
    (R / ε)^finrank ℝ E ≤ (s.card : ℝ) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have h : closedBall a R ⊆ ⋃ z ∈ s, closedBall z ε := by
    intro x hx
    obtain ⟨z,hz,hd⟩ := net x hx
    exact Set.mem_iUnion₂.mpr ⟨z,hz,hd⟩
  have vol := (measure_mono (μ := μ) h).trans
    (measure_biUnion_finset_le s (fun z => closedBall z ε))
  have fin : (∑ z ∈ s, μ (closedBall z ε)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_closedBall_lt_top.ne
  have v := ENNReal.toReal_mono fin vol
  rw [ENNReal.toReal_sum (fun _ _ => measure_closedBall_lt_top.ne)] at v
  change μ.real (closedBall a R) ≤ ∑ z ∈ s, μ.real (closedBall z ε) at v
  simp only [μ.addHaar_real_closedBall _ hR, μ.addHaar_real_closedBall _ he.le,
    Finset.sum_const, nsmul_eq_mul] at v
  rw [div_pow, div_le_iff₀ (pow_pos he _)]
  apply le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  exact v

end ControlSolutions.Grid
