module

public import LeanOCO.OracleRegret.SignBlocks
public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Playing the sign game on the whole decision set

Symmetrize the minimum of the Lipschitz cones for the data and their
negatives. Opposite signs then give opposite functions at *every* decision.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory

variable {X B Ω : Type*} [MetricSpace X] [Finite B] [Nonempty B]
  {G : ℝ} (p : B → X)

private noncomputable def cone (G : ℝ) (f : B → ℝ) (x : X) : ℝ :=
  ⨅ b, f b + G * dist x (p b)

omit [Nonempty B] in
private theorem cone_le (G : ℝ) (f : B → ℝ) (x : X) (b : B) :
    cone p G f x ≤ f b + G * dist x (p b) :=
  ciInf_le (Finite.bddBelow_range _) b

private theorem cone_lip (hG : 0 < G) (f : B → ℝ) (x y : X) :
    cone p G f x - cone p G f y ≤ G * dist x y := by
  rw [sub_le_comm]
  apply le_ciInf
  intro b
  linarith only [cone_le p G f x b, mul_le_mul_of_nonneg_left (dist_triangle x y (p b)) hG.le]

private theorem cone_eq (f : B → ℝ)
    (hf : ∀ b c, |f b - f c| ≤ G * dist (p b) (p c)) (b : B) :
    cone p G f (p b) = f b := by
  apply le_antisymm
  · simpa using cone_le p G f (p b) b
  · apply le_ciInf
    intro c
    linarith only [(le_abs_self _).trans (hf b c)]

/-- A Lipschitz extension commuting with sign reversal. -/
theorem odd_extension (hG : 0 < G) :
    ∃ F : (B → ℝ) → X → ℝ, (∀ f, F (-f) = -F f) ∧
      (∀ f x y, |F f x - F f y| ≤ G * dist x y) ∧
      ∀ f, (∀ b c, |f b - f c| ≤ G * dist (p b) (p c)) → ∀ b, F f (p b) = f b := by
  refine ⟨fun f x => (cone p G f x - cone p G (-f) x) / 2, ?_, ?_, ?_⟩
  · intro f
    funext x
    simp only [neg_neg, Pi.neg_apply]
    ring
  · intro f x y
    have h (u v : X) := cone_lip p hG (-f) u v
    have h1 := cone_lip p hG f y x
    have h2 := h y x
    rw [dist_comm y x] at h1 h2
    exact abs_sub_le_iff.mpr ⟨by linarith only [cone_lip p hG f x y, h2],
      by linarith only [h x y, h1]⟩
  · intro f hf b
    have hn : ∀ c e, |(-f) c - (-f) e| ≤ G * dist (p c) (p e) := by
      intro c e
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
      exact hf c e
    simp only [cone_eq p f hf, cone_eq p (-f) hn, Pi.neg_apply]
    ring

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MeasurableSpace Ω]

omit [Finite B] [Nonempty B] in
/-- Expected costs on extended loss histories sum to the expected total cost. -/
theorem extended_total (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : List (X → ℝ) → Ω → X) (hA : ∀ h, Measurable (A h))
    (F : (B → ℝ) → X → ℝ) (hF : ∀ f, Continuous (F f)) (h : List (B → ℝ)) :
    Integrable (fun ω => totalCost (fun l f => f (A l ω)) (h.map F)) μ ∧
    (∫ ω, totalCost (fun l f => f (A l ω)) (h.map F) ∂μ) =
      totalCost (fun l f => ∫ ω, F f (A (l.map F) ω) ∂μ) h := by
  induction h with
  | nil => simp [totalCost]
  | cons f h ih =>
    have hi : Integrable (fun ω => F f (A (h.map F) ω)) μ :=
      (integrable_map_measure (hF f).measurable.aestronglyMeasurable
        (hA _).aemeasurable).mp
        ((hF f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp only [List.map_cons, totalCost]
    exact ⟨hi.add ih.1, by rw [integral_add hi ih.1, ih.2]⟩

end LeanOCO.OracleRegret
