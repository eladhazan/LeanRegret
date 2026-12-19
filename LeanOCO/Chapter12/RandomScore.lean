module

public import LeanOCO.Chapter12.Product

/-!
# Sampled linear feedback in Algorithm 37

For one copy, fix the preceding copies and their perturbations. Its response
on round t depends only on the past, so refreshing the perturbation at t
preserves the response. In the other order of integration, fixing the
perturbations gives a fixed sequence for the weak learner.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open Finset MeasureTheory

variable {A E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : ℕ}

/-- The feedback before normalization, using one perturbation per round. -/
def noisyStream (v : ℕ → E → E) (ξ : Fin T → E) (t : ℕ) : E :=
  if ht : t < T then v t (ξ ⟨t,ht⟩) else 0

private theorem past_preserved (W : Learner A E) (a : ℕ → A) (B : ℝ)
    (v : ℕ → E → E) (ξ : Fin T → E) {t : ℕ} (ht : t < T) (z : E) :
    response W a (normalize B (noisyStream v (Function.update ξ ⟨t,ht⟩ z))) t =
      response W a (normalize B (noisyStream v ξ)) t := by
  unfold response
  apply congrArg (W t (fun s => a s.val))
  funext j
  have hj : j.val < T := j.isLt.trans ht
  have hne : (⟨j.val,hj⟩ : Fin T) ≠ ⟨t,ht⟩ := fun e => j.isLt.ne (congrArg Fin.val e)
  simp only [normalize, noisyStream, dite_eq_left hj, Function.update_of_ne hne]

variable [MeasurableSpace E] [MeasurableSpace S]
variable {ρ : Measure E} {ν : Measure S} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]

private theorem score_refresh {t : ℕ} (ht : t < T) (v : ℕ → E → E) (g : E)
    (w : (Fin T → E) × S → E)
    (hu : ∀ u, (∫ z, inner ℝ (v t z) u ∂ρ) = inner ℝ g u)
    (hfix : ∀ ξ s z, w (Function.update ξ ⟨t,ht⟩ z, s) = w (ξ,s))
    (he : Integrable (fun ω => inner ℝ g (w ω)) ((Measure.pi (fun _ : Fin T => ρ)).prod ν))
    (hn : Integrable (fun ω => inner ℝ (noisyStream v ω.1 t) (w ω))
      ((Measure.pi (fun _ : Fin T => ρ)).prod ν)) :
    (∫ ω, inner ℝ g (w ω) ∂(Measure.pi (fun _ : Fin T => ρ)).prod ν) =
      ∫ ω, inner ℝ (noisyStream v ω.1 t) (w ω) ∂(Measure.pi (fun _ : Fin T => ρ)).prod ν := by
  rw [integral_prod_symm _ he, integral_prod_symm _ hn]
  apply integral_congr_ae
  filter_upwards [hn.prod_left_ae] with s hs
  obtain ⟨_, _, hr⟩ := refresh (ν := ρ) (⟨t,ht⟩ : Fin T)
    (f := fun ξ => inner ℝ (noisyStream v ξ t) (w (ξ,s))) hs
  refine Eq.trans ?_ hr.symm
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [hfix, noisyStream, dite_eq_left ht, Function.update_self]
  exact (hu _).symm

variable {K : Set E} {c : E} {γ D L R : ℝ}
variable {H : Set (A → E)} {h : A → E} {W : S → Learner A E}

/-- The expected score against the true gradients has the same bound as
the score against the normalized, sampled feedback seen by the learner. -/
theorem sampled_scaled (hw : IsWeakInMean W ν K c H γ R T)
    (hγ : 0 < γ) (hB : 0 < L*D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (a : ℕ → A) (v : ℕ → E → E) (g : ℕ → E) (hv : ∀ t < T, ∀ z, ‖v t z‖ ≤ L)
    (hu : ∀ t < T, ∀ u, (∫ z, inner ℝ (v t z) u ∂ρ) = inner ℝ (g t) u)
    (hh : h ∈ convexHull ℝ H) :
    let P := (Measure.pi (fun _ : Fin T => ρ)).prod ν
    let w := fun (ω : (Fin T → E) × S) t =>
      amplify c γ (response (W ω.2) a (normalize (L*D) (noisyStream v ω.1)) t) - h (a t)
    (∀ t < T, Integrable (fun ω => inner ℝ (g t) (w ω t)) P) →
    (∀ t < T, Integrable (fun ω => inner ℝ (noisyStream v ω.1 t) (w ω t)) P) →
    Integrable (fun ω => ∑ t ∈ range T, inner ℝ (g t) (w ω t)) P ∧
    (∫ ω, ∑ t ∈ range T, inner ℝ (g t) (w ω t) ∂P) ≤ L*D*R/γ := by
  intro P w htrue hsample
  let e (t : ℕ) (ω : (Fin T → E) × S) := inner ℝ (g t) (w ω t)
  let n (t : ℕ) (ω : (Fin T → E) × S) := inner ℝ (noisyStream v ω.1 t) (w ω t)
  have he : ∀ t ∈ range T, Integrable (e t) P := fun t ht => htrue t (mem_range.mp ht)
  have hn : ∀ t ∈ range T, Integrable (n t) P := fun t ht => hsample t (mem_range.mp ht)
  have heq : (∫ ω, ∑ t ∈ range T, e t ω ∂P) = ∫ ω, ∑ t ∈ range T, n t ω ∂P := by
    rw [integral_finsetSum _ he, integral_finsetSum _ hn]
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    refine score_refresh ht' v (g t) (fun ω => w ω t) (hu t ht') ?_ (he t ht) (hn t ht)
    intro ξ s z
    dsimp only [w]
    rw [past_preserved]
  refine ⟨integrable_finsetSum _ he, heq.le.trans ?_⟩
  let Q := Measure.pi (fun _ : Fin T => ρ)
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hint : Integrable (fun ω => ∑ t ∈ range T, n t ω) (Q.prod ν) :=
    integrable_finsetSum _ hn
  refine (integral_prod _ hint).le.trans ?_
  refine le_trans (b := ∫ _ξ, L*D*R/γ ∂Q)
    (integral_mono hint.integral_prod_left (integrable_const _) ?_) ?_
  · intro ξ
    refine (hw.scaled hγ hB hd a (noisyStream v ξ) ?_ hh).2
    intro t ht
    simpa only [noisyStream, dite_eq_left ht] using hv t ht (ξ ⟨t,ht⟩)
  · simp only [integral_const, probReal_univ, one_smul, le_refl]

end LeanOCO.Chapter12.ProductLaw
