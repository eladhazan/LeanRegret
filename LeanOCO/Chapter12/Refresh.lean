module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refreshing a weak learner's random tape

For any probability space of tapes, replacing one tape by an independent
draw preserves the product law. This is the integral version of Chapter 9's
finite resampling identity.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open MeasureTheory Finset

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {N : ℕ}

/-- On a measurable rectangle the other N−1 coordinates and the fresh draw
supply exactly the original product of the N marginal masses. -/
theorem update_preserving (i : Fin N) :
    MeasurePreserving (fun z : (Fin N → S) × S => Function.update z.1 i z.2)
      ((Measure.pi (fun _ : Fin N => ν)).prod ν) (Measure.pi (fun _ : Fin N => ν)) := by
  have hm : Measurable (fun z : (Fin N → S) × S => Function.update z.1 i z.2) := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply (X := fun _ : Fin N => S) j).comp measurable_fst
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro b hb
  have he : (fun z : (Fin N → S) × S => Function.update z.1 i z.2) ⁻¹' Set.univ.pi b =
      (((univ.erase i : Finset (Fin N)) : Set (Fin N)).pi b) ×ˢ (b i) := by
    ext z
    change (∀ j ∈ (Set.univ : Set (Fin N)), Function.update z.1 i z.2 j ∈ b j) ↔
      (∀ j ∈ (univ.erase i : Finset (Fin N)), z.1 j ∈ b j) ∧ z.2 ∈ b i
    constructor
    · intro hz
      refine ⟨fun j hj => ?_, ?_⟩
      · have h := hz j (Set.mem_univ j)
        rwa [Function.update_of_ne (mem_erase.mp hj).1] at h
      · have h := hz i (Set.mem_univ i)
        rwa [Function.update_self] at h
    · intro hz j _
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact hz.2
      · rw [Function.update_of_ne hj]
        exact hz.1 j (mem_erase.mpr ⟨hj, mem_univ j⟩)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hb), he, Measure.prod_prod,
    Measure.pi_pi_finset]
  exact prod_erase_mul _ (fun j => ν (b j)) (mem_univ i)

/-- Integrate first over a fresh tape at i and then over the original tapes. -/
theorem refresh (i : Fin N) {f : (Fin N → S) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : Fin N => ν))) :
    (∀ᵐ ω ∂Measure.pi (fun _ : Fin N => ν), Integrable (fun s => f (Function.update ω i s)) ν) ∧
    Integrable (fun ω => ∫ s, f (Function.update ω i s) ∂ν) (Measure.pi (fun _ : Fin N => ν)) ∧
    (∫ ω, f ω ∂Measure.pi (fun _ : Fin N => ν)) =
      ∫ ω, ∫ s, f (Function.update ω i s) ∂ν ∂Measure.pi (fun _ : Fin N => ν) := by
  have hp := update_preserving (ν := ν) i
  let F := fun z : (Fin N → S) × S => f (Function.update z.1 i z.2)
  have hi : Integrable F ((Measure.pi (fun _ : Fin N => ν)).prod ν) :=
    hp.integrable_comp_of_integrable hf
  refine ⟨hi.prod_right_ae, hi.integral_prod_left, ?_⟩
  have h := integral_map (μ := (Measure.pi (fun _ : Fin N => ν)).prod ν)
    hp.measurable.aemeasurable (f := f) (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.trans (integral_prod F hi)

end LeanOCO.Chapter12.ProductLaw
