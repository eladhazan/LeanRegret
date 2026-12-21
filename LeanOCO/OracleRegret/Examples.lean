module

public import LeanOCO.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.LocalExtr

/-!
# Examples for Regret Minimization with an Oracle

The opening example uses the cumulative cost before prediction to determine
which expert to play. The last example separates local optimality from the
value guarantee required of a perturbed optimization oracle.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset Filter
open scoped Topology

/-- Round zero is the first round of the book. The first expert has weight x. -/
noncomputable def alternatingCost (t : ℕ) (x : ℝ) : ℝ :=
  if t % 2 = 0 then x else 1 - x

/-- Before round t choose the cheaper expert on the prefix, preferring 1 on ties. -/
noncomputable def expertFTL (t : ℕ) : ℝ :=
  if (∑ s ∈ range t, alternatingCost s 1) ≤ ∑ s ∈ range t, alternatingCost s 0
  then 1 else 0

theorem cost_pairs (k : ℕ) (x : ℝ) :
    (∑ s ∈ range (2 * k), alternatingCost s x) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
    simp [alternatingCost, Nat.add_mod]

private theorem cost_unpaired (k : ℕ) (x : ℝ) :
    (∑ s ∈ range (2 * k + 1), alternatingCost s x) = k + x := by
  rw [sum_range_succ, cost_pairs]
  simp [alternatingCost]

/-- The tie occurs precisely at the beginning of each pair. -/
theorem expertFTL_pair (k : ℕ) :
    expertFTL (2 * k) = 1 ∧ expertFTL (2 * k + 1) = 0 := by
  simp [expertFTL, cost_pairs, cost_unpaired]

/-- The selected expert minimizes the past cost even over all mixtures. -/
theorem expertFTL_optimal (t : ℕ) :
    expertFTL t ∈ Set.Icc (0 : ℝ) 1 ∧
    IsMinOn (fun x => ∑ s ∈ range t, alternatingCost s x) (Set.Icc 0 1) (expertFTL t) := by
  rcases Nat.even_or_odd t with ⟨k, ht⟩ | ⟨k, rfl⟩
  · rw [ht, ← two_mul, (expertFTL_pair k).1, isMinOn_iff]
    simp [cost_pairs]
  · rw [(expertFTL_pair k).2, isMinOn_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [cost_unpaired, add_zero]
    exact le_add_of_nonneg_right hx.1

/-- Each play costs one, while every fixed comparator pays one per pair. -/
theorem expertFTL_regret {T : ℕ} (hT : Even T) (x : ℝ) :
    (∑ t ∈ range T, alternatingCost t (expertFTL t)) -
      (∑ t ∈ range T, alternatingCost t x) = (T : ℝ) / 2 := by
  have one (t : ℕ) : alternatingCost t (expertFTL t) = 1 := by
    rcases Nat.even_or_odd t with ⟨k, ht⟩ | ⟨k, rfl⟩
    · rw [ht, ← two_mul, (expertFTL_pair k).1]
      simp [alternatingCost]
    · rw [(expertFTL_pair k).2]
      simp [alternatingCost, Nat.add_mod]
  obtain ⟨k, hk⟩ := hT
  rw [hk, ← two_mul, cost_pairs]
  simp only [one, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Here m is the number of past examples, t − 1 in the text. -/
noncomputable def trainingObjective (m z x : ℝ) : ℝ :=
  m * (1 - x ^ 2) - z * x

theorem training_derivative (m z : ℝ) :
    HasDerivAt (trainingObjective m z) (2 * m - z) (-1) := by
  have h := hasDerivAt_id' (-1 : ℝ)
  convert (((h.pow 2).const_sub 1).const_mul m).sub (h.const_mul z) using 1
  · rfl
  norm_num
  ring

/-- For 0 < z < 2m, the left endpoint is a strict local minimum on the
interval, yet it costs exactly 2z more than the global minimum at 1. -/
theorem training_gap {m z : ℝ} (hz : 0 < z) (h : z < 2 * m) :
    (∀ᶠ x in 𝓝[Set.Icc (-1 : ℝ) 1] (-1), x ≠ -1 →
      trainingObjective m z (-1) < trainingObjective m z x) ∧
    IsMinOn (trainingObjective m z) (Set.Icc (-1) 1) 1 ∧
    trainingObjective m z (-1) - trainingObjective m z 1 = 2 * z := by
  refine ⟨?_, isMinOn_iff.mpr ?_, by unfold trainingObjective; ring⟩
  · have hc : Continuous (fun x : ℝ => m * (1 - x) - z) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const
    have hp : ∀ᶠ x in 𝓝[Set.Icc (-1 : ℝ) 1] (-1), 0 < m * (1 - x) - z :=
      hc.continuousWithinAt.eventually (lt_mem_nhds (by dsimp; linarith))
    filter_upwards [hp, eventually_mem_nhdsWithin] with x hx hI hne
    have hx' : 0 < x + 1 := by linarith only [lt_of_le_of_ne hI.1 (Ne.symm hne)]
    unfold trainingObjective
    linarith only [mul_pos hx' hx]
  · intro x hx
    have hp : 0 ≤ m * (1 + x) + z :=
      add_nonneg (mul_nonneg (by linarith) (by linarith only [hx.1])) hz.le
    unfold trainingObjective
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2) hp]

/-- Repeating a single cost gives an offline guarantee for the best iterate.
The inequality holds simultaneously for every fixed comparator. -/
theorem repeated_cost {X : Type*} {T : ℕ} (hT : 0 < T) (f : X → ℝ) (x : ℕ → X) :
    ∃ i < T, (∀ j < T, f (x i) ≤ f (x j)) ∧
      ∀ u : X, f (x i) ≤ f u + (∑ t ∈ range T, (f (x t) - f u)) / T := by
  obtain ⟨i, hi, hm⟩ := (range T).exists_min_image (fun t => f (x t)) (nonempty_range_iff.mpr hT.ne')
  refine ⟨i, mem_range.mp hi, fun j hj => hm j (mem_range.mpr hj), fun u => ?_⟩
  have h := sum_le_sum (s := range T) fun j hj => sub_le_sub (hm j hj) (le_refl (f u))
  rw [sum_const, card_range, nsmul_eq_mul] at h
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- If every available column has cost x on {0,1}, every mixture prefers
zero. With one past column, the perturbation −2x makes one strictly better. -/
theorem perturbation_changes_leader {Y : Type*} [Fintype Y]
    (q : Y → ℝ) (h : ∑ y, q y = 1) :
    let cost (x : ℝ) := ∑ y, q y * x
    cost 0 < cost 1 ∧ cost 1 - 2 * 1 < cost 0 - 2 * 0 := by
  simp [h]

end LeanOCO.OracleRegret
