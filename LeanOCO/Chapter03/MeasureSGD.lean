module

public import LeanOCO.Chapter03.SGD
public import LeanOCO.Chapter06.Bandit

/-!
# Stochastic gradient descent on a probability space

Theorem 3.4 with an arbitrary probability law on the trajectories.
We use the weak form of conditional unbiasedness from Chapter 6, tested
only against the displacement from a fixed comparator. The one-step
inequality retains the realized squared norm until integration.
-/

@[expose] public section

namespace LeanOCO.Chapter03

open MeasureTheory Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {K : Set E} {T : ℕ} {D G : ℝ} {f : E → ℝ} {grad : E → E}
variable {x g : Ω → ℕ → E}

/-- Algorithm 9 against any fixed comparator. No independence between rounds
or almost sure bound on the size of individual draws is required. -/
theorem sgd_measure_bound {u : E}
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, Chapter06.UnbiasedAt P (fun ω => x ω t) (fun ω => g ω t)
      (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) (hu : u ∈ K) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) ≤ f u + 3 * G * D / (2 * Real.sqrt T) := by
  refine LeanOptimization.uniformAverage_expected_bound (x := x) (g := g) (grad := grad)
    (run.mono fun _ h => h.projected) hf hD hG hT hd hsub ?_ hi he hs hg hu
  exact fun t ht => hunb t ht (fun y => y - u) (continuous_id.sub continuous_const) (he t ht)

/-- Theorem 3.4 with the infimum of the objective over the feasible set. -/
theorem sgd_measure_bound_best (hne : K.Nonempty)
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, Chapter06.UnbiasedAt P (fun ω => x ω t) (fun ω => g ω t)
      (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, ∀ u ∈ K, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) ≤
      (⨅ z : K, f z.val) + 3 * G * D / (2 * Real.sqrt T) := by
  let _ : Nonempty K := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro z
  exact sub_le_iff_le_add.mpr (sgd_measure_bound run hf hD hG hT hd hsub hunb hi
    (fun t ht => he t ht z.val z.property) hs hg z.property)

end LeanOCO.Chapter03
