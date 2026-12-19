module

public import LeanOCO.Chapter12.RandomScore

/-!
# Integrability of sampled linear scores

At a fixed stage the learner sees only earlier feedback. Measurability
of its response and the diameter bound suffice for both score integrals.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open MeasureTheory

variable {A S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
variable {T : ℕ}

/-- For each context history, the response is jointly measurable in
the learner's random seed and the preceding feedback vectors. -/
def LearnerMeasurable (W : S → Learner A E) (T : ℕ) : Prop :=
  ∀ t < T, ∀ b : Fin (t+1) → A, Measurable (fun z : S × (Fin t → E) => W z.1 t b z.2)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [BorelSpace E] {K : Set E} {c : E} {H : Set (A → E)} {γ R D : ℝ}

/-- A bounded direction can depend on the entire perturbation sequence.
This covers both the true gradient and its one-sample estimate. -/
theorem score_integrable {ρ : Measure E} [IsProbabilityMeasure ρ]
    {ν : Measure S} [IsProbabilityMeasure ν] {W : S → Learner A E}
    (hw : IsWeakInMean W ν K c H γ R T) (hmeas : LearnerMeasurable W T)
    (hγ : 0 < γ) (hc : c ∈ K) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (a : ℕ → A) (B : ℝ) (v : ℕ → E → E) (hmv : ∀ t < T, Measurable (v t))
    {t : ℕ} (ht : t < T) (u : E) (r : (Fin T → E) → E) (hmr : Measurable r)
    {L : ℝ} (hr : ∀ ξ, ‖r ξ‖ ≤ L) :
    Integrable (fun ω : (Fin T → E) × S => inner ℝ (r ω.1)
      (amplify c γ (response (W ω.2) a (normalize B (noisyStream v ω.1)) t) - u))
      ((Measure.pi (fun _ : Fin T => ρ)).prod ν) := by
  let w := fun ω : (Fin T → E) × S =>
    response (W ω.2) a (normalize B (noisyStream v ω.1)) t
  have hhist : Measurable (fun ξ : Fin T → E => fun j : Fin t =>
      normalize B (noisyStream v ξ) j.val) := by
    refine Measurable.of_eval fun j => ?_
    have hj := j.isLt.trans ht
    simp only [normalize, noisyStream, dite_eq_left hj]
    have hs : Continuous (fun x : E => B⁻¹ • x) := by fun_prop
    exact hs.measurable.comp ((hmv j.val hj).comp
      (measurable_pi_apply (X := fun _ : Fin T => E) ⟨j.val, hj⟩))
  have hw' : Measurable w :=
    (hmeas t ht (fun j => a j.val)).comp (measurable_snd.prodMk (hhist.comp measurable_fst))
  have hf : Continuous (fun p : E × E => inner ℝ p.1 (amplify c γ p.2 - u)) := by
    unfold amplify
    fun_prop
  have hm := hf.measurable.comp ((hmr.comp measurable_fst).prodMk hw')
  refine (integrable_const (L * (‖c‖ + γ⁻¹ * D + ‖u‖))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hwK : w ω ∈ K := hw.feasible ω.2 a _ t ht
  have hh : ‖γ⁻¹ • (w ω - c)‖ ≤ γ⁻¹ * D := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact mul_le_mul_of_nonneg_left (hd _ hwK _ hc) (inv_nonneg.mpr hγ.le)
  have hu : ‖amplify c γ (w ω) - u‖ ≤ ‖c‖ + γ⁻¹ * D + ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hh)) le_rfl)
  exact (norm_inner_le_norm (𝕜 := ℝ) (r ω.1) (amplify c γ (w ω) - u)).trans
    (mul_le_mul (hr ω.1) hu (norm_nonneg _) ((norm_nonneg _).trans (hr ω.1)))

end LeanOCO.Chapter12.ProductLaw
