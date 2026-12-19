module

public import LeanOCO.Chapter02.Projection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# First-order algorithms and bandit feedback

Hazan, *Introduction to Online Convex Optimization*, §6.3, Definition 6.4
and Lemma 6.5. We specify a first-order policy by its action on gradients.
Only past gradients are visible. A deterministic guarantee for every
compatible loss sequence then applies to the perturbed losses as well.
-/

@[expose] public section

namespace LeanOCO.Chapter06

open MeasureTheory Finset
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {T : ℕ}

/-- An algorithm receiving the first t feedback vectors, with zeros elsewhere. -/
noncomputable def play (A : ℕ → (ℕ → E) → E) (g : ℕ → E) (t : ℕ) : E :=
  A t (fun s => if s < t then g s else 0)

omit [InnerProductSpace ℝ E] in
theorem play_congr (A : ℕ → (ℕ → E) → E) {g g' : ℕ → E} {t : ℕ}
    (h : ∀ s < t, g s = g' s) : play A g t = play A g' t := by
  unfold play
  congr 1
  funext s
  split
  · exact h s ‹_›
  · rfl

/-- Weak form of conditional unbiasedness. The error has mean zero
against every continuous test of the current play for which the
pairing is integrable. Conditioning on the full past implies this test. -/
def UnbiasedAt (P : Measure Ω) (x g d : Ω → E) : Prop :=
  ∀ v : E → E, Continuous v →
    Integrable (fun ω => inner ℝ (g ω - d ω) (v (x ω))) P →
    (∫ ω, inner ℝ (g ω - d ω) (v (x ω)) ∂P) = 0

/-- Integrating a pathwise estimate with one centered error per round.
This form also handles noisy linear losses and a random upper bound. -/
theorem remove_centered_errors {loss err : ℕ → Ω → ℝ} {B : Ω → ℝ}
    (hl : ∀ t < T, Integrable (loss t) P) (he : ∀ t < T, Integrable (err t) P)
    (hB : Integrable B P) (hz : ∀ t < T, (∫ ω, err t ω ∂P) = 0)
    (hh : ∀ᵐ ω ∂P, ∑ t ∈ range T, (loss t ω + err t ω) ≤ B ω) :
    ∑ t ∈ range T, (∫ ω, loss t ω ∂P) ≤ ∫ ω, B ω ∂P := by
  have hi (t : ℕ) (ht : t ∈ range T) :
      Integrable (fun ω => loss t ω + err t ω) P :=
    (hl t (mem_range.mp ht)).add (he t (mem_range.mp ht))
  have h := integral_mono_ae (integrable_finsetSum _ hi) hB hh
  rw [integral_finsetSum _ hi] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro t ht
  have ht' := mem_range.mp ht
  rw [integral_add (hl t ht') (he t ht'), hz t ht', add_zero]

variable [CompleteSpace E]

/-- Adding a linear error to a differentiable objective changes its gradient
at the play from the true gradient d to the observed feedback g. -/
theorem tilt_gradient {f : E → ℝ} {x d : E} (g : E) (h : HasGradientAt f d x) :
    HasGradientAt (fun y => f y + inner ℝ (g - d) y) g x := by
  have ht := h.hasFDerivAt.add (InnerProductSpace.toDual ℝ E (g - d)).hasFDerivAt
  rw [← map_add, add_sub_cancel] at ht
  exact ht

/-- Algorithm 22, Lemma 6.5. The loss class is closed under linear tilts.
The comparator is fixed before sampling. The left side evaluates the
centers, so the cost of exploring away from them must still be accounted for. -/
theorem first_order_reduction (A : ℕ → (ℕ → E) → E) (F : Set (E → ℝ))
    (hfam : ∀ f ∈ F, ∀ v : E, (fun x => f x + inner ℝ v x) ∈ F)
    (u : E) (bound : (ℕ → E) → ℝ)
    (hdet : ∀ (h : ℕ → E → ℝ) (g : ℕ → E), (∀ t < T, h t ∈ F) →
      (∀ t < T, HasGradientAt (h t) (g t) (play A g t)) →
      ∑ t ∈ range T, (h t (play A g t) - h t u) ≤ bound g)
    (f : ℕ → E → ℝ) (g : Ω → ℕ → E) (d : ℕ → Ω → E)
    (hf : ∀ t < T, f t ∈ F)
    (hd : ∀ t < T, ∀ ω, HasGradientAt (f t) (d t ω) (play A (g ω) t))
    (hunb : ∀ t < T, UnbiasedAt P (fun ω => play A (g ω) t) (fun ω => g ω t) (d t))
    (hl : ∀ t < T, Integrable (fun ω => f t (play A (g ω) t) - f t u) P)
    (he : ∀ t < T, Integrable (fun ω =>
      inner ℝ (g ω t - d t ω) (play A (g ω) t - u)) P)
    (hB : Integrable (fun ω => bound (g ω)) P) :
    ∑ t ∈ range T, (∫ ω, f t (play A (g ω) t) - f t u ∂P) ≤ ∫ ω, bound (g ω) ∂P := by
  refine remove_centered_errors hl he hB (fun t ht =>
    hunb t ht (fun x => x - u) (continuous_id.sub continuous_const) (he t ht)) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  have h := hdet (fun t x => f t x + inner ℝ (g ω t - d t ω) x) (g ω)
    (fun t ht => hfam _ (hf t ht) _) (fun t ht => tilt_gradient _ (hd t ht ω))
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro t _
  rw [inner_sub_right]
  ring

/-- Example 6.6. A single random sign gives the centered difference. -/
theorem random_sign_estimate (f : ℝ → ℝ) (x δ : ℝ) :
    (1 / 2 : ℝ) * (f (x + δ) / δ) + 1 / 2 * (-f (x - δ) / δ) =
      (f (x + δ) - f (x - δ)) / (2 * δ) := by
  ring

end LeanOCO.Chapter06
