module

meta import LeanOCO.BookAliases

public import LeanOCO.Chapter07.Offline
public import LeanOptimization.FrankWolfe.ConditionalGradient
public import Lemmata.FrankWolfe.Proof.Sequences
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt

/-!
# Optimization for Machine Learning · Chapter 9

Algorithm 13 uses the Hilbert-space iterates of Sebastian Pokutta's
*Frank–Wolfe: the core*. The shared estimate covers the clipped schedule
and retains the dependence on H. Index zero is the first point
in the notes. All bounds begin after at least one update.
-/

@[expose] public section

namespace LeanOptML.Chapter09

open Lemmata.FrankWolfe.Hilbert
open scoped Gradient

/-- Step from the book's iterate t + 1 to t + 2. -/
noncomputable def weight (H : ℝ) (t : ℕ) : ℝ :=
  LeanOptimization.FrankWolfe.weight H t

run_cmd LeanOCO.bookAliases `LeanOptimization.FrankWolfe.weight `LeanOptML.Chapter09.weight [`_proof_1, `eq_1]

theorem weight_mem {H : ℝ} (hH : 1 ≤ H) (t : ℕ) :
    weight H t ∈ Set.Icc (0 : ℝ) 1 := by
  exact LeanOptimization.FrankWolfe.weight_mem (zero_le_one.trans hH) t

/-- Specialize the shared clipped recurrence to the book constant.
The step at time zero removes the initial gap. -/
theorem clipped_rate {h : ℕ → ℝ} {H c : ℝ} {T : ℕ}
    (hH : 1 ≤ H) (hc : 0 ≤ c)
    (hrec : ∀ t, h (t + 1) ≤ (1 - weight H t) * h t + c * weight H t ^ 2)
    (hT : 0 < T) :
    h T ≤ 4 * H * c / ((T : ℝ) + 1) := by
  exact LeanOptimization.FrankWolfe.clipped_rate hH hc (fun t _ => hrec t) hT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} {oracle : E → E} {f : E → ℝ} {x₁ u : E} {H β D : ℝ} {T : ℕ}

/-- Algorithm 13 with the schedule of Theorem 9.1. -/
noncomputable def conditionalGradient (oracle : E → E) (f : E → ℝ) (x₁ : E)
    (H : ℝ) : ℕ → E :=
  fwIterates oracle f (fun t _ => weight H t) x₁

/-- The specialization H = 1 is exactly Algorithm 25 from LeanOCO. -/
theorem unit_schedule (oracle : E → E) (f : E → ℝ) (x₁ : E) :
    conditionalGradient oracle f x₁ 1 = LeanOCO.Chapter07.conditionalGradient oracle f x₁ := by
  simp only [conditionalGradient, weight, LeanOptimization.FrankWolfe.weight, mul_one, LeanOCO.Chapter07.conditionalGradient,
    LeanOCO.Chapter07.fwWeight]

theorem feasible (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hH : 1 ≤ H) (hx : x₁ ∈ K) (t : ℕ) :
    conditionalGradient oracle f x₁ H t ∈ K := by
  unfold conditionalGradient
  induction t with
  | zero => simpa only [fwIterates] using hx
  | succ t ih =>
    rw [fwIterates]
    exact LeanOCO.Chapter07.fwStep_mem hK ho ih (weight_mem hH t)

/-- Theorem 9.1, for all real H ≥ 1 and every feasible comparator.
The two first-order inequalities need only hold on K. -/
theorem conditionalGradient_rate_on (hK : Convex ℝ K)
    (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ a ∈ K, ∀ b ∈ K, f a + inner ℝ (∇ f a) (b - a) ≤ f b)
    (hs : ∀ a ∈ K, ∀ b ∈ K,
      f b ≤ f a + inner ℝ (∇ f a) (b - a) + β / 2 * ‖b - a‖ ^ 2)
    (hx : x₁ ∈ K) (hu : u ∈ K) (hH : 1 ≤ H) (hT : 0 < T) :
    f (conditionalGradient oracle f x₁ H T) - f u ≤
      2 * β * H * D ^ 2 / ((T : ℝ) + 1) := by
  exact LeanOptimization.FrankWolfe.rate_on (grad := ∇ f)
    (x := conditionalGradient oracle f x₁ H) hK ho hd hβ hl hs hx hu hH hT (fun _ _ => rfl)

/-- A version using the differential assumptions of Lemmata. -/
theorem conditionalGradient_rate (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hf : ConvexOn ℝ Set.univ f)
    {L : NNReal} (hs : Lemmata.FrankWolfe.IsSmooth f L)
    (hx : x₁ ∈ K) (hu : u ∈ K) (hH : 1 ≤ H) (hT : 0 < T) :
    f (conditionalGradient oracle f x₁ H T) - f u ≤
      2 * (L : ℝ) * H * D ^ 2 / ((T : ℝ) + 1) := by
  have hid (a b : E) : inner ℝ (∇ f a) b = fderiv ℝ f a b := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  refine conditionalGradient_rate_on hK ho hd L.coe_nonneg ?_ ?_ hx hu hH hT
  · intro a _ b _
    rw [hid]
    exact Lemmata.FrankWolfe.add_fderiv_le_of_convexOn hf hs.1 a b
  · intro a _ b _
    rw [hid]
    exact hs.le_quadratic a b

/-- Section 9.2. The observed entries in the first row and first column
are 0, 1, 1. The bottom-right entry d is unobserved. Rank at most one
for a two-by-two matrix is the equation a d = b c. -/
noncomputable def observedLoss (a b c : ℝ) : ℝ :=
  (a ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2) / 2

/-- Every feasible completion has positive loss, yet there are feasible
completions with loss below every positive tolerance. -/
theorem completion_nonattainment :
    (∀ a b c d : ℝ, a * d = b * c → 0 < observedLoss a b c) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a b c d : ℝ, a * d = b * c ∧ observedLoss a b c < ε) := by
  constructor
  · intro a b c d h
    unfold observedLoss
    by_contra! hle
    have ha : a = 0 := by
      by_contra ha
      linarith only [hle, sq_pos_of_ne_zero ha, sq_nonneg (b - 1), sq_nonneg (c - 1)]
    rw [ha, zero_mul] at h
    rcases mul_eq_zero.mp h.symm with hb | hc
    · rw [hb] at hle
      linarith only [hle, sq_nonneg a, sq_nonneg (c - 1)]
    · rw [hc] at hle
      linarith only [hle, sq_nonneg a, sq_nonneg (b - 1)]
  · intro ε hε
    refine ⟨Real.sqrt ε, 1, 1, (Real.sqrt ε)⁻¹, ?_, ?_⟩
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
    · unfold observedLoss
      rw [Real.sq_sqrt hε.le]
      linarith only [hε]

end LeanOptML.Chapter09
