module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Euclidean projection onto a simplex

Shift all coordinates by the same threshold and truncate at zero.
The sum on any subset before truncation bounds the resulting mass from
below. A set containing the positive coordinates and excluding the negative
ones gives equality. Once the mass is correct, the projection inequality
holds independently of how the threshold was found.
-/

@[expose] public section

namespace LeanOptimization.Simplex

open Finset

variable {ι : Type*}

/-- Shift by a scalar and project onto the nonnegative orthant. -/
noncomputable def threshold (u : ι → ℝ) (θ : ℝ) (i : ι) : ℝ := max (u i - θ) 0

variable [Fintype ι] {u v : ι → ℝ} {θ m : ℝ}

/-- A lower bound on the mass from any subset of coordinates. -/
theorem partial_mass_le (u : ι → ℝ) (θ : ℝ) (s : Finset ι) :
    ∑ i ∈ s, (u i - θ) ≤ ∑ i, threshold u θ i :=
  (sum_le_sum (s := s) (g := threshold u θ) (fun _ _ => le_max_left _ _)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _))

/-- An active set gives the exact mass. Coordinates equal to the threshold
may be placed on either side. -/
theorem mass_eq (s : Finset ι) (hin : ∀ i ∈ s, θ ≤ u i) (hout : ∀ i ∉ s, u i ≤ θ) :
    ∑ i, threshold u θ i = ∑ i ∈ s, (u i - θ) := by
  calc
    _ = ∑ i ∈ s, threshold u θ i := (sum_subset (subset_univ s)
      (fun i _ hi => max_eq_right (sub_nonpos.mpr (hout i hi)))).symm
    _ = _ := sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hin i hi))

/-- The thresholded point of mass `m` is the unique nearest point among
nonnegative vectors of mass `m`. The squared distance to that point
bounds the suboptimality from below. -/
theorem pythagorean (hp : ∑ i, threshold u θ i = m)
    (hv : ∀ i, 0 ≤ v i) (hm : ∑ i, v i = m) :
    (∑ i, (u i - threshold u θ i)^2) + (∑ i, (v i - threshold u θ i)^2) ≤
      ∑ i, (u i - v i)^2 := by
  let p := threshold u θ
  have hcoord (i : ι) : (u i - p i)^2 + (v i - p i)^2 + 2 * θ * (p i - v i)
      ≤ (u i - v i)^2 := by
    unfold p threshold
    rcases le_total (u i) θ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (hv i)]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact le_of_eq (by ring)
  have hs := sum_le_sum (s := univ) (fun i _ => hcoord i)
  change ∑ i, p i = m at hp
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hm, hp,
    sub_self, mul_zero, add_zero] at hs
  exact hs

end LeanOptimization.Simplex
