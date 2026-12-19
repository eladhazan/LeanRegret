module

public import LeanOCO.Chapter12.BallOracle
public import LeanOCO.Chapter12.SampledCascade

/-!
# Efficient implementation of Algorithm 37

Remark 3 after Theorem 12.5 of Hazan, *Introduction to Online Convex
Optimization*. The learner queries one subgradient of the penalized
loss at a random point per copy per round. The smoothed losses and
their exact gradients appear only in the analysis.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open Finset MeasureTheory LeanOCO.Chapter02
open scoped NNReal

variable {A E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {G : ℝ≥0} {f : ℕ → E → ℝ}
variable {N T : ℕ} {W : ℕ → S → Learner A E} {K : Set E} {c : E}
variable {γ D R : ℝ} {H : Set (A → E)} {h : A → E} {q : ℕ → E → E}
local notation "d" => (Module.finrank ℝ E : ℝ)

/-- Remark 3. For fixed contexts and losses, sample a fresh uniform displacement
from the radius-δ ball for every copy and round, independently of the learner
seeds. The expected bound has the constants of Theorem 12.5. As in
`boost_book_mean`, we assume integrability of the gaps used in the proof. -/
theorem sampled_boost (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hmw : ∀ i < N, LearnerMeasurable (W i) T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (hq : ∀ t < T, ∀ x, OneCall.Supports (penalize (projection ⟨c,hc⟩ hcl hK) G (f t)) x (q t x))
    (hmq : ∀ t < T, Measurable (q t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ u ∈ H, ∀ x, u x ∈ K) :
    let δ := D * Real.sqrt d / (γ * Real.sqrt N)
    let proj := projection ⟨c,hc⟩ hcl hK
    let P := Measure.pi (fun _ : Fin N => stageLaw T (ballLaw μ δ) ν)
    let F' := fun t => extension μ proj G δ (f t)
    let x := fun (ω : Fin N → StageTape T E S) =>
      sampledCascade W a c γ (2 * G * D) (fun t y z => q t (y + z)) ω
    let actual := fun ω => ∑ t ∈ range T, (f t (proj (x ω N t)) - f t (h (a t)))
    (∀ i ≤ N, Integrable (fun ω => ∑ t ∈ range T, (F' t (x ω i t) - F' t (h (a t)))) P) →
    Integrable actual P →
    (∫ ω, actual ω ∂P) ≤
      6 * Real.sqrt d * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  intro δ proj P F' x actual hint ha
  have hdim : 0 < d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hδ : 0 < δ := by unfold δ; positivity
  let _ : IsProbabilityMeasure (ballLaw μ δ) := ballLaw_prob μ hδ
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hproj : ∀ x, IsProjection K x (proj x) := projection_spec ⟨c,hc⟩ hcl hK
  let Q := fun t (y z : E) => q t (y + z)
  have hnorm (t : ℕ) (ht : t < T) (y z : E) : ‖Q t y z‖ ≤ 2 * (G : ℝ) := by
    simpa only [Q, NNReal.coe_add, two_mul] using
      (hq t ht (y + z)).bound (penalty_lipschitz hproj (hl t ht) G)
  have hmeas (t : ℕ) (ht : t < T) (y : E) : Measurable (Q t y) :=
    (hmq t ht).comp (show Measurable (fun z : E => y + z) from measurable_const.add measurable_id)
  have hunbiased (t : ℕ) (ht : t < T) (y u : E) :
      (∫ z, inner ℝ (Q t y z) u ∂ballLaw μ δ) = inner ℝ (feedback μ proj G δ f t y) u :=
    ball_unbiased μ hδ (penalty_lipschitz hproj (hl t ht) G) (hq t ht) (hmq t ht) y u
  have hs := sampled_smooth hw hmw hK hc hγ (by positivity : 0 < 2 * (G : ℝ) * D)
    hd (by positivity) (extension_models μ hproj hK hδ hf hl) hnorm hmeas hunbiased a hN hh hint
  let gap ω := ∑ t ∈ range T, (F' t (x ω N t) - F' t (h (a t)))
  have hcomp (ω : Fin N → StageTape T E S) : actual ω ≤ gap ω + T * (2 * G * δ) := by
    have e : (T : ℝ) * (2 * G * δ) = ∑ _t ∈ range T, 2 * (G : ℝ) * δ := by
      rw [sum_const, card_range, nsmul_eq_mul]
    dsimp only [actual, gap]
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    have he := (abs_le.mp (extension_error_book μ hproj hδ (hl t ht')
      (hull_mem hK hH hh (a t)))).2
    dsimp only [F']
    linarith only [he, projection_le_extension μ hproj hK hδ (hf t ht') (hl t ht') (x ω N t)]
  have hg : Integrable gap P := hint N le_rfl
  have hg' : Integrable (fun ω => gap ω + (T : ℝ) * (2 * G * δ)) P :=
    hg.add (integrable_const _)
  have hb := integral_mono ha hg' hcomp
  rw [integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  refine hb.trans ?_
  exact (add_le_add hs (le_refl ((T : ℝ) * (2 * (G : ℝ) * δ)))).trans_eq
    (book_radius_cost hdim hD hγ hN G R T)

end LeanOCO.Chapter12.ProductLaw
