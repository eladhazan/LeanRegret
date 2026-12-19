module

public import LeanOCO.Chapter07.Schedule

/-!
# Cumulative tracking error in Theorem 7.3

The sum of fourth-root reciprocals can be bounded by a telescoping
difference of cubes. This keeps the constant 8/3 and uses only real
square roots and polynomial identities.
-/

@[expose] public section

namespace LeanOCO.Chapter07

private theorem fourth_root_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
  calc
    _ = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-- Take `a` and `b` to be fourth roots of consecutive nonnegative integers. -/
private theorem fourth_root_step {a b D z : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hD : 0 ≤ D)
    (hpow : b ^ 4 = a ^ 4 + 1) (hz : z * b ≤ 2 * D) :
    z ≤ 8 / 3 * D * (b ^ 3 - a ^ 3) := by
  have hdiff : 3 ≤ 4 * b * (b ^ 3 - a ^ 3) := by
    calc
      (3 : ℝ) = 3 * (b ^ 4 - a ^ 4) := by rw [hpow]; ring
      _ ≤ 3 * (b ^ 4 - a ^ 4) + (b - a) ^ 2 * (b ^ 2 + 2 * a * b + 3 * a ^ 2) :=
            le_add_of_nonneg_right (by positivity)
      _ = 4 * b * (b ^ 3 - a ^ 3) := by ring
  apply le_of_mul_le_mul_right _ hb
  calc
    z * b ≤ 2 * D := hz
    _ = (2 * D / 3) * 3 := by ring
    _ ≤ (2 * D / 3) * (4 * b * (b ^ 3 - a ^ 3)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 8 / 3 * D * (b ^ 3 - a ^ 3) * b := by ring

private theorem sqrt_gap_step {t : ℕ} {D z : ℝ} (hD : 0 ≤ D)
    (hz : z ≤ 2 * D ^ 2 * ocgStep t) :
    Real.sqrt z ≤ 8 / 3 * D *
      ((Real.sqrt (Real.sqrt ((t : ℝ) + 1))) ^ 3 - (Real.sqrt (Real.sqrt t)) ^ 3) := by
  refine fourth_root_step (a := Real.sqrt (Real.sqrt t))
    (b := Real.sqrt (Real.sqrt ((t : ℝ) + 1))) (by positivity) (by positivity) hD ?_ ?_
  · rw [fourth_root_pow_four (show 0 ≤ (t : ℝ) + 1 by positivity),
      fourth_root_pow_four (show 0 ≤ (t : ℝ) by positivity)]
  · have hp : 0 < Real.sqrt ((t : ℝ) + 1) := by positivity
    have hs := (le_div_iff₀ hp).mp (ocgStep_le t)
    rw [← Real.sqrt_mul' z hp.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      z * Real.sqrt ((t : ℝ) + 1)
          ≤ 2 * D ^ 2 * ocgStep t * Real.sqrt ((t : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hz hp.le
      _ = 2 * D ^ 2 * (ocgStep t * Real.sqrt ((t : ℝ) + 1)) := by ring
      _ ≤ 2 * D ^ 2 * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (2 * D) ^ 2 := by ring

/-- Sum the distances bounded by the square roots of the gaps in Lemma 7.4.
The last factor on the right is the real number `T^(3/4)`. -/
theorem sum_sqrt_gap_le_sharp {T : ℕ} {D : ℝ} {h : ℕ → ℝ} (hD : 0 ≤ D)
    (hh : ∀ t < T, h t ≤ 2 * D ^ 2 * ocgStep t) :
    (∑ t ∈ Finset.range T, Real.sqrt (h t)) ≤
      (8 / 3 : ℝ) * D * (Real.sqrt (Real.sqrt T)) ^ 3 := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hprev := ih (fun i hi => hh i (Nat.lt_succ_of_lt hi))
    have hlast := sqrt_gap_step hD (hh t (Nat.lt_succ_self t))
    exact (add_le_add hprev hlast).trans_eq (by ring)

/-- A convenient relaxation for obtaining a total regret constant of 5. -/
theorem sum_sqrt_gap_le {T : ℕ} {D : ℝ} {h : ℕ → ℝ} (hD : 0 ≤ D)
    (hh : ∀ t < T, h t ≤ 2 * D ^ 2 * ocgStep t) :
    (∑ t ∈ Finset.range T, Real.sqrt (h t)) ≤
      (23 / 8 : ℝ) * D * (Real.sqrt (Real.sqrt T)) ^ 3 := by
  exact (sum_sqrt_gap_le_sharp hD hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (8 / 3 : ℝ) ≤ 23 / 8) hD) (by positivity))

end LeanOCO.Chapter07
