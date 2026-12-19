module

public import LeanOCO.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Translating the smoothing ball

A geometric estimate for Lemma 2.8 of Hazan, *Introduction to Online
Convex Optimization*. The two balls contain a common ball about their
midpoint. Comparing volumes bounds the mass lost under translation.
This works for any finite-dimensional real norm and any normalization
of the additive Haar measure.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (x y : E) {δ : ℝ}

/-- The fraction of a radius-δ ball outside its translate is at most
the dimension times the displacement divided by the diameter. -/
theorem ball_diff_bound (hδ : 0 < δ) :
    μ.real (closedBall x δ \ closedBall y δ) ≤
      μ.real (closedBall x δ) * ((Module.finrank ℝ E : ℝ) * ‖x - y‖ / (2 * δ)) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let u := ‖x - y‖ / (2 * δ)
  let n := Module.finrank ℝ E
  rw [mul_div_assoc]
  change _ ≤ μ.real (closedBall x δ) * ((n : ℝ) * u)
  by_cases hu : u ≤ 1
  · let r := (1 - u) * δ
    let m := midpoint ℝ x y
    have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hu) hδ.le
    have he : r + (2 : ℝ)⁻¹ * ‖x - y‖ = δ := by
      unfold r u
      field_simp
      ring
    have hx : closedBall m r ⊆ closedBall x δ := by
      apply closedBall_subset_closedBall'
      rw [show m = midpoint ℝ x y from rfl, dist_midpoint_left, dist_eq_norm,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact he.le
    have hy : closedBall m r ⊆ closedBall y δ := by
      apply closedBall_subset_closedBall'
      rw [show m = midpoint ℝ x y from rfl, dist_midpoint_right, dist_eq_norm,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact he.le
    have hvol : μ.real (closedBall m r) = (1 - u) ^ n * μ.real (closedBall x δ) := by
      rw [Measure.addHaar_real_closedBall' μ m hr, Measure.addHaar_real_closedBall' μ x hδ.le,
        show r = (1 - u) * δ from rfl, mul_pow, mul_assoc]
    have hbern : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
      simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -u) (by linarith) n
    have hint : μ.real (closedBall m r) ≤ μ.real (closedBall x δ ∩ closedBall y δ) :=
      measureReal_mono (Set.subset_inter hx hy)
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top).ne
    have hl := (mul_le_mul_of_nonneg_right hbern
      (measureReal_nonneg (μ := μ) (s := closedBall x δ))).trans (hvol.symm.le.trans hint)
    have hsum : μ.real (closedBall x δ \ closedBall y δ) +
        μ.real (closedBall x δ ∩ closedBall y δ) = μ.real (closedBall x δ) :=
      measureReal_sdiff_add_inter measurableSet_closedBall measure_closedBall_lt_top.ne
    linarith only [hl, hsum]
  · have hxy : x ≠ y := by
      rintro rfl
      simp [u] at hu
    let : Nontrivial E := ⟨x, y, hxy⟩
    have hn : 1 ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n from Module.finrank_pos (R := ℝ) (M := E))
    exact (measureReal_mono Set.sdiff_subset measure_closedBall_lt_top.ne).trans
      (le_mul_of_one_le_right measureReal_nonneg (one_le_mul_of_one_le_of_one_le hn (le_of_not_ge hu)))

/-- Total mass of the two parts remaining after the overlap cancels. -/
theorem ball_diff_bound_pair (hδ : 0 < δ) :
    μ.real (closedBall x δ \ closedBall y δ) + μ.real (closedBall y δ \ closedBall x δ) ≤
      μ.real (closedBall x δ) * ((Module.finrank ℝ E : ℝ) * ‖x - y‖ / δ) := by
  have h := add_le_add (ball_diff_bound μ x y hδ) (ball_diff_bound μ y x hδ)
  have he : μ.real (closedBall y δ) = μ.real (closedBall x δ) := by
    rw [Measure.addHaar_real_closedBall_center μ x, Measure.addHaar_real_closedBall_center μ y]
  rw [he, norm_sub_rev y x] at h
  exact h.trans_eq (by ring)

end LeanOCO.Chapter02
