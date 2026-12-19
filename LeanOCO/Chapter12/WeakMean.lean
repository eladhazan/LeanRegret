module

public import LeanOCO.Chapter12.Weak
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weak learning in expectation

Section 12.2.2. A seed specifies a complete random tape. The weak guarantee
is required in expectation for each fixed sequence of contexts and linear
losses. A mixed policy uses the same mixture weights at all contexts.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open Finset MeasureTheory

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : ℕ} {K : Set E} {c : E} {γ D L R : ℝ}
variable {H : Set (A → E)} {h : A → E} {V : S → Learner A E}

/-- Definition 12.1 in expectation for fixed feedback. The range
condition is imposed before averaging over the random tape. -/
structure IsWeakInMean (V : S → Learner A E) (ν : Measure S)
    (K : Set E) (c : E) (H : Set (A → E)) (γ R : ℝ) (T : ℕ) : Prop where
  feasible : ∀ s a g, ∀ t < T, response (V s) a g t ∈ K
  integrable : ∀ a g, (∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (g t) (x-y) ≤ 1) →
    Integrable (fun s => ∑ t ∈ range T, inner ℝ (g t) (response (V s) a g t)) ν
  compete : ∀ a g, (∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (g t) (x-y) ≤ 1) →
    ∀ h ∈ H, (∫ s, ∑ t ∈ range T, inner ℝ (g t) (response (V s) a g t) ∂ν) ≤
      γ * (∑ t ∈ range T, inner ℝ (g t) (h (a t))) +
        (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R

theorem IsWeakInMean.compete_hull (hw : IsWeakInMean V ν K c H γ R T)
    (a : ℕ → A) (g : ℕ → E)
    (hr : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (g t) (x-y) ≤ 1)
    (hh : h ∈ convexHull ℝ H) :
    (∫ s, ∑ t ∈ range T, inner ℝ (g t) (response (V s) a g t) ∂ν) ≤
      γ * (∑ t ∈ range T, inner ℝ (g t) (h (a t))) +
        (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R := by
  exact linear_hull a g (hw.compete a g hr) hh

private theorem amplified_gap {B : ℝ} (hγ : 0 < γ) (hB : 0 < B) (v w c u : E) :
    inner ℝ v (amplify c γ w - u) =
      B / γ * (inner ℝ (B⁻¹ • v) w -
        (γ * inner ℝ (B⁻¹ • v) u + (1 - γ) * inner ℝ (B⁻¹ • v) c)) := by
  simp only [amplify, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left]
  field_simp
  ring

/-- The normalized scores are integrable. Amplifying about the baseline
converts the expected weak guarantee into expected regret against a mixture. -/
theorem IsWeakInMean.scaled [IsProbabilityMeasure ν] (hw : IsWeakInMean V ν K c H γ R T)
    (hγ : 0 < γ) (hB : 0 < L * D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (a : ℕ → A) (g : ℕ → E)
    (hg : ∀ t < T, ‖g t‖ ≤ L) (hh : h ∈ convexHull ℝ H) :
    Integrable (fun s => ∑ t ∈ range T, inner ℝ (g t)
      (amplify c γ (response (V s) a (normalize (L*D) g) t) - h (a t))) ν ∧
    (∫ s, ∑ t ∈ range T, inner ℝ (g t)
      (amplify c γ (response (V s) a (normalize (L*D) g) t) - h (a t)) ∂ν) ≤ L * D * R / γ := by
  let b := normalize (L*D) g
  let raw := fun s => ∑ t ∈ range T, inner ℝ (b t) (response (V s) a b t)
  let C := γ * (∑ t ∈ range T, inner ℝ (b t) (h (a t))) +
    (1 - γ) * (∑ t ∈ range T, inner ℝ (b t) c)
  have hi : Integrable raw ν := hw.integrable a b (normalized_range hB hd hg)
  have hc : (∫ s, raw s ∂ν) ≤ C + R := hw.compete_hull a b (normalized_range hB hd hg) hh
  have he : (fun s => ∑ t ∈ range T, inner ℝ (g t)
      (amplify c γ (response (V s) a b t) - h (a t))) =
      (fun s => L * D / γ * (raw s - C)) := by
    funext s
    simp only [raw, C, b, normalize, amplified_gap hγ hB, ← mul_sum,
      sum_sub_distrib, sum_add_distrib]
  change Integrable (fun s => ∑ t ∈ range T, inner ℝ (g t)
      (amplify c γ (response (V s) a b t) - h (a t))) ν ∧
    (∫ s, ∑ t ∈ range T, inner ℝ (g t)
      (amplify c γ (response (V s) a b t) - h (a t)) ∂ν) ≤ _
  rw [he]
  refine ⟨(hi.sub (integrable_const C)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub hi (integrable_const C),
    integral_const, probReal_univ, one_smul]
  have hs := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hc) (div_pos hB hγ).le
  exact hs.trans_eq (by ring)

end LeanOCO.Chapter12.ProductLaw
