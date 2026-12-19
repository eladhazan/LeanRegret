module

public import LeanOptimization.Reductions.Bounded
public import LeanOCO.Chapter09.Azuma
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Azuma's inequality for general filtrations

Theorem 9.7 with an arbitrary underlying probability measure.
We only use the conditional expectation identity against bounded
predictable exponential factors.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open MeasureTheory Real Filter
open scoped MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℕ m} {X : ℕ → Ω → ℝ} {T : ℕ}

/-- An exponential bound for the centered terminal value. -/
theorem martingale_mgf (h : MeasureTheory.Martingale X F μ)
    (hd : ∀ t < T, ∀ᵐ ω ∂μ, |X (t+1) ω - X t ω| ≤ 1) (a : ℝ) :
    Integrable (fun ω => exp (a * (X T ω - X 0 ω))) μ ∧
    (∫ ω, exp (a * (X T ω - X 0 ω)) ∂μ) ≤ exp (T * (a^2 / 2)) := by
  have hp := LeanOptimization.OnlineToBatch.martingale_mgf h hd
  refine ⟨hp.integrable_exp_mul a, (hp.mgf_le a).trans_eq ?_⟩
  rw [NNReal.coe_natCast, mul_div_assoc]

/-- One-sided Azuma with respect to any probability law. -/
theorem martingale_upper (h : MeasureTheory.Martingale X F μ)
    (hd : ∀ t < T, ∀ᵐ ω ∂μ, |X (t+1) ω - X t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    μ.real {ω | c < X T ω - X 0 ω} ≤ exp (-(c^2 / (2*T))) := by
  let a := c / T
  have ha : 0 ≤ a := by unfold a; positivity
  let S := {ω | c < X T ω - X 0 ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    (((h.stronglyMeasurable T).mono (F.le _)).measurable.sub
      ((h.stronglyMeasurable 0).mono (F.le _)).measurable)
  obtain ⟨hi,hm⟩ := martingale_mgf h hd a
  have hp (ω : Ω) : S.indicator (fun _ => exp (a*c)) ω ≤ exp (a * (X T ω - X 0 ω)) := by
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt (show c < _ from hw)) ha)
    · rw [Set.indicator_of_notMem hw]
      exact (exp_pos _).le
  have hu := (integral_mono ((integrable_const _).indicator hs) hi hp).trans hm
  rw [integral_indicator_const _ hs, smul_eq_mul] at hu
  apply le_of_mul_le_mul_right _ (exp_pos (a*c))
  rw [← exp_add]
  exact hu.trans_eq (congrArg exp (by unfold a; field_simp; ring))

/-- Theorem 9.7 for an arbitrary real martingale. -/
theorem measure_azuma (h : MeasureTheory.Martingale X F μ)
    (hd : ∀ t < T, ∀ᵐ ω ∂μ, |X (t+1) ω - X t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    μ.real {ω | c < |X T ω - X 0 ω|} ≤ 2 * exp (-(c^2 / (2*T))) := by
  have hn := martingale_upper h.neg (T := T) (fun t ht => by
    filter_upwards [hd t ht] with ω hw
    simp only [Pi.neg_apply]
    rw [neg_sub_neg, abs_sub_comm]
    exact hw) hT hc
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (martingale_upper h hd hT hc) hn))
  intro ω hω
  simp only [Set.mem_ofPred, Set.mem_union, Pi.neg_apply] at hω ⊢
  by_contra! hcon
  exact not_lt_of_ge (abs_le.mpr ⟨by linarith, hcon.1⟩) hω

end LeanOCO.Chapter09
