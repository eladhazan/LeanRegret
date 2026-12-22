module

public import LeanOptimization.OnlineControl.Learning

/-!
# A one-round memory advantage in partial observation

Exercise 14.6. Take the state (a,b,e), observation (a,e), next state
(ξ,a,u-b), and cost e². The initial state is (0,0,1). In the real space
of square-integrable random variables, c is the constant one and the
independent standard Gaussian draws ξ are centered orthogonal unit vectors.
Only their first and second moments are used below.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.MemoryExample

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- The current observation does not include b. A fixed linear feedback
u = p a + q e incurs at least half a unit of expected loss after warmup. -/
theorem static_loss [InnerProductSpace ℝ E] (c : E) (a b e : ℕ → E) (p q : ℝ)
    (unit : ‖c‖ = 1) (a0 : a 0 = 0) (b0 : b 0 = 0) (e0 : e 0 = c)
    (delay : ∀ j, b (j+1) = a j)
    (step : ∀ j, e (j+1) = p • a j + q • e j - b j)
    (variance : ∀ j, ‖a (j+1)‖ = 1) (center : ∀ j, ⟪a j,c⟫ = 0)
    (fresh : ∀ j k, k < j → ⟪a j,a k⟫ = 0) (t : ℕ) :
    1/2 ≤ ‖e (t+3)‖ ^ 2 := by
  rcases le_total 1 |q| with large | small
  · -- The initial error contributes q^j to the mean.
    have mean (j : ℕ) : ⟪e j,c⟫ = q ^ j := by
      induction j with
      | zero => rw [e0, real_inner_self_eq_norm_sq, unit, one_pow, pow_zero]
      | succ j ih =>
        have h : ⟪b j,c⟫ = 0 := by
          cases j with
          | zero => simp [b0]
          | succ i => rw [delay, center]
        rw [step j, inner_sub_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, center, ih, h, pow_succ']
        ring
    have h := abs_real_inner_le_norm (e (t+3)) c
    rw [mean, abs_pow, unit, mul_one] at h
    have h₁ : 1 ≤ ‖e (t+3)‖ := (one_le_pow₀ large).trans h
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans (one_le_pow₀ h₁)
  -- Each new draw is orthogonal to the preceding errors and the hidden lag.
  have lag (j k : ℕ) (hk : k ≤ j) : ⟪a j,b k⟫ = 0 := by
    cases k with
    | zero => simp [b0]
    | succ k =>
      rw [delay]
      cases k with
      | zero => simp [a0]
      | succ k => exact fresh j (k+1) (by omega)
  have past (j k : ℕ) : k ≤ j → ⟪a j,e k⟫ = 0 := by
    induction k with
    | zero => intro _; rw [e0, center]
    | succ k ih =>
      intro hk
      rw [step k, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, fresh j k (by omega), ih (by omega), lag j k (by omega)]
      ring
  have cross (j : ℕ) : ⟪a j, q • e j - b j⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, past j j le_rfl, lag j j le_rfl]
    ring
  -- The last two draws have coefficients p and qp-1.
  have expanded (j : ℕ) : e (j+1) = p • a j + (q • e j - b j) := by
    rw [step j]
    abel
  let r := q • e (t+2) - b (t+2)
  have orth : ⟪a (t+2), r⟫ = 0 := cross (t+2)
  have coef : ⟪a (t+1), r⟫ = q * p - 1 := by
    unfold r
    rw [delay (t+1), expanded (t+1), inner_sub_right,
      real_inner_smul_right, inner_add_right, real_inner_smul_right, cross,
      real_inner_self_eq_norm_sq, variance t]
    ring
  have lower : (q * p - 1)^2 ≤ ‖r‖^2 := by
    have h := abs_real_inner_le_norm (a (t+1)) r
    rw [coef, variance t, one_mul] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have eq : e (t+3) = p • a (t+2) + r := expanded (t+2)
  have hq := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs, one_pow] at hq
  rw [eq, norm_add_sq_real, real_inner_smul_left, orth, norm_smul, Real.norm_eq_abs,
    variance (t+1), mul_one, sq_abs]
  linarith only [lower, sq_nonneg (2*q*p-1), mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg p)]

/-- Sum the per-round estimate over the final T observations. -/
theorem static_total (e : ℕ → E) (lower : ∀ t, 1/2 ≤ ‖e (t+3)‖^2) (T : ℕ) :
    (T:ℝ)/2 ≤ ∑ t ∈ range (T+3), ‖e t‖^2 := by
  rw [Nat.add_comm T 3, sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _) ?_
  calc
    _ = ∑ _t ∈ range T, (1:ℝ)/2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun t _ => by rw [Nat.add_comm 3 t]; exact lower t

/-- The controller uses its previous observation, padded with zero initially.
Its only cost is the initial unit error. -/
theorem memory_loss (a b e : ℕ → E) (b0 : b 0 = 0) (delay : ∀ j, b (j+1) = a j)
    (start : ‖e 0‖ = 1)
    (step : ∀ j, e (j+1) = (if j = 0 then 0 else a (j-1)) - b j) (T : ℕ) :
    (∀ t, e (t+1) = 0) ∧ ∑ t ∈ range (T+1), ‖e t‖^2 = 1 := by
  have h (t : ℕ) : e (t+1) = 0 := by
    rw [step]
    cases t with
    | zero => simp [b0]
    | succ t => simp [delay]
  refine ⟨h, ?_⟩
  rw [sum_range_succ']
  simp [h, start]

end LeanOptimization.OnlineControl.MemoryExample
