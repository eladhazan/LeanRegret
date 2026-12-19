module

public import LeanOCO.Chapter10.History

/-!
# The sign of the logarithmic correction in Proposition 10.8

The renormalization occurs after each posterior is computed. A
continuing expert pays the positive log ratio of two adjacent dates.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset Real LeanOCO.Chapter04

/-- Raw posterior after the t-th loss, written as p̂_(t+1) in the book. -/
noncomputable def afterLoss (S : ℕ → Finset ℕ) (α : ℝ) (l : ℕ → ℕ → ℝ) (t : ℕ) : ℕ → ℝ :=
  posterior (S t) α (history S α l t) (l t)

/-- Corrected first part of Proposition 10.8, stated at time t+1. -/
theorem Schedule.raw_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {f : ℕ → E → ℝ} {a : ℕ → ℕ → E} {S : ℕ → Finset ℕ}
    {α : ℝ} {i t : ℕ} (hS : Schedule S) (ht : 1 ≤ t) (hi : i ∈ S t)
    (hi' : i ∈ S (t+1))
    (hf : ExpConcaveOn K α (f (t+1))) (ha : ∀ i ∈ S (t+1), a (t+1) i ∈ K) :
    α * (f (t+1) (historyPlay S α f a (t+1)) - f (t+1) (a (t+1) i)) ≤
      log (afterLoss S α (fun t i => f t (a t i)) (t+1) i) -
      log (afterLoss S α (fun t i => f t (a t i)) t i) + log (((t:ℝ)+1)/t) := by
  let l := fun t i => f t (a t i)
  let q := afterLoss S α l t
  have hp := hS.history_weights α l ht
  have hq : Weights (S t) q := hp.posterior α (l t)
  have hl := hS.insert_lower ht hq hi'
  have hne : i ≠ t+1 := by have := (mem_Icc.mp (hS.dates _ hi)).2; omega
  rw [augment, ite_eq_right hne] at hl
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hj := log_le_log (div_pos (mul_pos ht' (hq.pos i hi)) (by positivity)) hl
  rw [log_div (mul_pos ht' (hq.pos i hi)).ne' (by positivity),
    log_mul ht'.ne' (hq.pos i hi).ne'] at hj
  refine ((hS.history_weights α l (by omega : 1 ≤ t+1)).loss_step hf ha hi').trans ?_
  change log (afterLoss S α l (t+1) i) - log (history S α l (t+1) i) ≤
    log (afterLoss S α l (t+1) i) - log (q i) + log (((t:ℝ)+1)/t)
  rw [log_div (by positivity) ht'.ne', history_succ _ _ _ ht]
  change _ - log (insertExpert S t q i) ≤ _
  linarith only [hj]

/-- At time two with both experts active, all losses zero, and α = 1,
the printed right-hand side is strictly negative. The left side is zero. -/
theorem printed_ratio_counterexample :
    ExpConcaveOn (Set.univ : Set ℝ) 1 (fun _ => 0) ∧
    1 ∈ alive 1 ∧ 1 ∈ alive 2 ∧
    log (afterLoss alive 1 (fun _ _ => 0) 2 1) -
      log (afterLoss alive 1 (fun _ _ => 0) 1 1) + log (1/2) < 0 := by
  have h₁ := alive_schedule.born 1 le_rfl
  have h₂ : 1 ∈ alive 2 := mem_alive.mpr ⟨le_rfl,by omega,0,by simp,by omega⟩
  have hq : Weights (alive 2) (afterLoss alive 1 (fun _ _ => 0) 2) :=
    (alive_schedule.history_weights 1 (fun _ _ => 0) (by omega : 1 ≤ 2)).posterior _ _
  have he : alive 1 = {1} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      have := mem_Icc.mp (alive_schedule.dates _ hi)
      omega
    · rintro rfl
      exact h₁
  have hq₁ : afterLoss alive 1 (fun _ _ => 0) 1 1 = 1 := by
    simp [afterLoss, posterior, history, he]
  refine ⟨?_,h₁,h₂,?_⟩
  · exact ⟨convex_univ, by
      intro x _ y _ a b _ _ h
      simp [smul_eq_mul, h]⟩
  · rw [hq₁, log_one, sub_zero]
    exact add_neg_of_nonpos_of_neg (log_nonpos (hq.pos 1 h₂).le (hq.le_one h₂))
      (log_neg (by norm_num) (by norm_num))

end LeanOCO.Chapter10
