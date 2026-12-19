module

public import LeanOCO.Chapter08.Minimax
public import Mathlib.Topology.Order.Basic

/-!
# Chapter 8, Exercises 1 and 4

Several equilibrium strategies can yield the same value. In repeated
play the average payoff converges to that value under sublinear regret.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset Filter LeanOCO.Chapter05
open scoped Topology

/-- Exercise 1. Two different row strategies occur in equilibria of
the same two-by-two zero game, even with the column strategy fixed. -/
theorem equilibrium_not_unique :
    ∃ (x x' y : Bool → ℝ), x ≠ x' ∧ Saddle (fun _ _ => 0) x y 0 ∧
      Saddle (fun _ _ => 0) x' y 0 := by
  have h (i : Bool) : Saddle (fun _ _ => 0) (purePlay i) (purePlay false) 0 := by
    refine ⟨pure_mem i, pure_mem false, ?_, ?_⟩ <;> simp [payoff, rowCost]
  refine ⟨_, _, _, ?_, h false, h true⟩
  intro he
  simpa [purePlay] using congrFun he false

variable {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℝ}
    {x : ℕ → I → ℝ} {y : ℕ → J → ℝ}

/-- Exercise 4. Compare each player's total payoff to every fixed action
distribution, then specialize both comparisons to an equilibrium. -/
theorem repeated_payoff_bounds {p : I → ℝ} {q : J → ℝ} {v R C : ℝ} {T : ℕ}
    (hs : Saddle A p q v) (ht : 0 < T)
    (hx : ∀ t, InSimplex (x t)) (hy : ∀ t, InSimplex (y t))
    (hr : ∀ u, InSimplex u → (∑ t ∈ range T, payoff A (x t) (y t)) ≤
      (∑ t ∈ range T, payoff A u (y t)) + R)
    (hc : ∀ w, InSimplex w → (∑ t ∈ range T, payoff A (x t) w) ≤
      (∑ t ∈ range T, payoff A (x t) (y t)) + C) :
    v - C / T ≤ (∑ t ∈ range T, payoff A (x t) (y t)) / T ∧
    (∑ t ∈ range T, payoff A (x t) (y t)) / T ≤ v + R / T := by
  have hu : (∑ t ∈ range T, payoff A p (y t)) ≤ ∑ _t ∈ range T, v :=
    sum_le_sum fun t _ => hs.2.2.1 _ (hy t)
  have hl : (∑ _t ∈ range T, v) ≤ ∑ t ∈ range T, payoff A (x t) q :=
    sum_le_sum fun t _ => hs.2.2.2 _ (hx t)
  simp only [sum_const, card_range, nsmul_eq_mul] at hu hl
  have hp : (0 : ℝ) < T := by positivity
  constructor
  · rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hl, hc q hs.2.1]
  · rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hu, hr p hs.1]

/-- Sublinear regrets suffice for convergence of the actual mean payoff. -/
theorem repeated_payoff_tendsto [Nonempty I] [Nonempty J] {R C : ℕ → ℝ}
    (hx : ∀ t, InSimplex (x t)) (hy : ∀ t, InSimplex (y t))
    (hr : ∀ T : ℕ, 0 < T → ∀ u, InSimplex u → (∑ t ∈ range T, payoff A (x t) (y t)) ≤
      (∑ t ∈ range T, payoff A u (y t)) + R T)
    (hc : ∀ T : ℕ, 0 < T → ∀ w, InSimplex w → (∑ t ∈ range T, payoff A (x t) w) ≤
      (∑ t ∈ range T, payoff A (x t) (y t)) + C T)
    (hR : Tendsto (fun T => R T / T) atTop (𝓝 0))
    (hC : Tendsto (fun T => C T / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (∑ t ∈ range T, payoff A (x t) (y t)) / T)
      atTop (𝓝 (sInf (rowValues A))) := by
  obtain ⟨v,p,q,hs⟩ := minimax A
  rw [(saddle_iff_values.mp ⟨p,q,hs⟩).1.csInf_eq]
  have hv : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have hl : Tendsto (fun T => v - C T / T) atTop (𝓝 v) := by simpa using hv.sub hC
  have hu : Tendsto (fun T => v + R T / T) atTop (𝓝 v) := by simpa using hv.add hR
  have h (T : ℕ) (ht : 0 < T) := repeated_payoff_bounds hs ht hx hy (hr T ht) (hc T ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_gt_atTop 0).mono fun t ht => (h t ht).1)
    ((eventually_gt_atTop 0).mono fun t ht => (h t ht).2)

end LeanOCO.Chapter08
