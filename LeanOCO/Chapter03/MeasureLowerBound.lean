module

public import LeanOCO.Chapter03.LowerBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Theorem 3.2 with an arbitrary independent random seed

Fixing the seed gives a causal strategy. Since there are only finitely many
sign histories of length `T`, we can exchange the two expectations directly.
-/

@[expose] public section

namespace LeanOCO.Chapter03

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Exchange the seed integral with the average over the binary tree.
Only the terminal values need to be integrable. -/
theorem integral_signMean (T : ℕ) (f : Ω → List Bool → ℝ)
    (hf : ∀ s : List Bool, s.length = T → Integrable (fun ω => f ω s) μ) :
    Integrable (fun ω => signMean T (f ω)) μ ∧
      (∫ ω, signMean T (f ω) ∂μ) = signMean T (fun s => ∫ ω, f ω s ∂μ) := by
  induction T generalizing f with
  | zero => exact ⟨hf [] rfl, rfl⟩
  | succ t ih =>
    let g (ω : Ω) (s : List Bool) := (f ω (true :: s) + f ω (false :: s)) / 2
    have hi (s : List Bool) (hs : s.length = t) (b : Bool) :
        Integrable (fun ω => f ω (b :: s)) μ := hf (b :: s) (by simp [hs])
    obtain ⟨hg, he⟩ := ih g (fun s hs =>
      ((hi s hs true).add (hi s hs false)).div_const 2)
    refine ⟨hg, he.trans ?_⟩
    rw [signMean_succ t (fun s => ∫ ω, f ω s ∂μ)]
    have h (s : List Bool) (hs : s.length = t) :
        (∫ ω, g ω s ∂μ) =
          ((∫ ω, f ω (true :: s) ∂μ) + (∫ ω, f ω (false :: s) ∂μ)) / 2 := by
      unfold g
      rw [integral_div, integral_add (hi s hs true) (hi s hs false)]
    exact le_antisymm (signMean_mono fun s hs => (h s hs).le)
      (signMean_mono fun s hs => (h s hs).ge)

variable [IsProbabilityMeasure μ] {D G : ℝ}

/-- The same i.i.d. sign law works for every randomized strategy. -/
theorem measure_expected_regret_lower_bound (hD : 0 ≤ D) (hG : 0 ≤ G)
    (A : Ω → IntervalPlayer D) (T : ℕ)
    (hi : ∀ s : List Bool, s.length = T →
      Integrable (fun ω => intervalRegret G (A ω) s) μ) :
    D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      signMean T (fun s => ∫ ω, intervalRegret G (A ω) s ∂μ) := by
  obtain ⟨hint, he⟩ := integral_signMean (μ := μ) T (fun ω => intervalRegret G (A ω)) hi
  have h := integral_mono (integrable_const (D * G / 2 * (Real.sqrt T / Real.sqrt 3)))
    hint (fun ω => expected_regret_lower_bound hD hG (A ω) T)
  rw [integral_const, probReal_univ, one_smul, he] at h
  exact h

/-- There is a single sequence, fixed before the learner draws its seed. -/
theorem measure_regret_lower_bound (hD : 0 ≤ D) (hG : 0 ≤ G)
    (A : Ω → IntervalPlayer D) (T : ℕ)
    (hi : ∀ s : List Bool, s.length = T →
      Integrable (fun ω => intervalRegret G (A ω) s) μ) :
    ∃ s : List Bool, s.length = T ∧ D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      ∫ ω, intervalRegret G (A ω) s ∂μ := by
  obtain ⟨s, hs, hle⟩ := signMean_exists_ge (T := T)
    (fun s => ∫ ω, intervalRegret G (A ω) s ∂μ)
  exact ⟨s, hs, (measure_expected_regret_lower_bound hD hG A T hi).trans hle⟩

end LeanOCO.Chapter03
