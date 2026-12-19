module

public import LeanOCO.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Empirical risk minimization on arbitrary probability spaces

For each hypothesis the losses on distinct rounds are independent.
Losses of different hypotheses on the same example can be dependent.
Mathlib's Hoeffding inequality gives the two tails needed for the
uniform convergence proof of Theorem 9.4.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : ℕ}

private theorem centered_loss_mgf (X : Fin T → Ω → ℝ) (L : ℝ)
    (hi : iIndepFun X μ) (hm : ∀ t, AEMeasurable (X t) μ)
    (hb : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ t, (∫ ω, X t ω ∂μ) = L) :
    HasSubgaussianMGF (fun ω => ∑ t, (X t ω - L))
      ((T : ℝ≥0) * ((1 : ℝ≥0) / 2)^2) μ := by
  let Y (t : Fin T) (ω : Ω) := X t ω - L
  have hY : iIndepFun Y μ :=
    hi.comp (γ := fun _ => ℝ) (fun _ x => x - L)
      (fun _ => measurable_id.sub measurable_const)
  have hg (t : Fin T) : HasSubgaussianMGF (Y t) (((1 : ℝ≥0) / 2)^2) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (hm t) (hb t)
    rw [sub_zero, nnnorm_one, he t] at h
    exact h
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hY
    (c := fun _ => ((1 : ℝ≥0) / 2)^2) (s := univ) (fun t _ => hg t)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs

variable [Fintype H]

/-- Simultaneous control of every empirical loss. Each deviation is a sum
over T observations, so the threshold is T times half the target error. -/
theorem uniform_loss_tail (X : H → Fin T → Ω → ℝ) (L : H → ℝ)
    (hi : ∀ h, iIndepFun (X h) μ) (hm : ∀ h t, AEMeasurable (X h t) μ)
    (hb : ∀ h t, ∀ᵐ ω ∂μ, X h t ω ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ h t, (∫ ω, X h t ω ∂μ) = L h) (hT : 0 < T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ h, T * ε / 2 < |∑ t, (X h t ω - L h)|} ≤
      2 * Fintype.card H * exp (-(T * ε^2 / 2)) := by
  let A (h : H) := {ω | T * ε / 2 < |∑ t, (X h t ω - L h)|}
  have bound (h : H) : μ.real (A h) ≤ 2 * exp (-(T * ε^2 / 2)) := by
    have g := centered_loss_mgf (X h) (L h) (hi h) (hm h) (hb h) (he h)
    have hc : 0 ≤ T * ε / 2 := by positivity
    have hp := g.measure_ge_le hc
    have hn := g.neg.measure_ge_le hc
    have hd : -(T * ε / 2)^2 / (2 * (↑((T : ℝ≥0) * ((1 : ℝ≥0) / 2)^2 : ℝ≥0) : ℝ)) =
        -(T * ε^2 / 2) := by
      push_cast
      field_simp
    rw [hd] at hp hn
    rw [two_mul]
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hp hn))
    intro ω hω
    change T * ε / 2 < |∑ t, (X h t ω - L h)| at hω
    change T * ε / 2 ≤ (∑ t, (X h t ω - L h)) ∨ T * ε / 2 ≤ -(∑ t, (X h t ω - L h))
    by_contra! hcon
    exact not_lt_of_ge (abs_le.mpr ⟨by linarith [hcon.2], hcon.1.le⟩) hω
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le A).trans ?_)
  · rintro ω ⟨h,hh⟩
    exact Set.mem_iUnion.mpr ⟨h,hh⟩
  refine (sum_le_sum (s := univ) (fun h _ => bound h)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Theorem 9.4 with the book's sample size. Any empirical minimizer
works. The probability bound is valid for outer measure as well, so
tie breaking needs no additional measurability assumptions. -/
theorem measure_erm_confidence [Nonempty H] (X : H → Fin T → Ω → ℝ) (L : H → ℝ)
    (hi : ∀ h, iIndepFun (X h) μ) (hm : ∀ h t, AEMeasurable (X h t) μ)
    (hb : ∀ h t, ∀ᵐ ω ∂μ, X h t ω ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ h t, (∫ ω, X h t ω ∂μ) = L h) (hT : 0 < T)
    (a : Ω → H) (ha : ∀ ω h, ∑ t, X (a ω) t ω ≤ ∑ t, X h t ω)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : 8 * log (2 * Fintype.card H / δ) / ε^2 ≤ T) :
    μ.real {ω | ∃ h, L h + ε < L (a ω)} ≤ δ := by
  refine le_trans (measureReal_mono ?_) ((uniform_loss_tail X L hi hm hb he hT hε.le).trans ?_)
  · rintro ω ⟨h,hh⟩
    change ∃ u, T * ε / 2 < |∑ t, (X u t ω - L u)|
    by_contra hn
    have hdev (u : H) : |∑ t, (X u t ω - L u)| ≤ T * ε / 2 :=
      le_of_not_gt (fun hu => hn ⟨u,hu⟩)
    have hlo := (abs_le.mp (hdev (a ω))).1
    have hhi := (abs_le.mp (hdev h)).2
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
    have ht : 0 < (T : ℝ) := by exact_mod_cast hT
    linarith only [hlo, hhi, ha ω h, mul_lt_mul_of_pos_left hh ht]
  have hc : 0 < 2 * (Fintype.card H : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity), log_div hc.ne' hδ.ne'] at hs
  rw [← exp_log hc, ← exp_add, ← exp_log hδ, exp_le_exp]
  linarith only [hs, show 0 ≤ (T : ℝ) * ε^2 by positivity]

end LeanOCO.Chapter09
