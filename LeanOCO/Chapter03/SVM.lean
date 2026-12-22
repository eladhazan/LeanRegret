module

public import LeanOCO.Chapter02.SVM
public import LeanOCO.Chapter03.SGD

/-!
# Single-example stochastic SVM training

Hazan, *Introduction to Online Convex Optimization*, Algorithm 10.
The expectation is a finite tree with one independent uniform choice at
each node. We use 1/(t+1) at zero-based time t. The reported objective
is evaluated at the mean of the pre-update iterates.
-/

@[expose] public section

namespace LeanOCO.Chapter03.SVM

open Finset LeanOCO.Chapter02.SVM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} (z : Fin n → E) (c : ℝ)

/-- The stochastic subgradient at x obtained from a single signed example. -/
noncomputable def sample (x : E) (i : Fin n) : E := x - c • active (z i) x

noncomputable def next (t : ℕ) (x : E) (i : Fin n) : E :=
  x - (1 / ((t : ℝ) + 1)) • sample z c x i

/-- Adding one point to a running average. -/
noncomputable def includePoint (t : ℕ) (w x : E) : E :=
  ((t : ℝ) / (t + 1)) • w + (1 / ((t : ℝ) + 1)) • x

theorem includePoint_sum (t : ℕ) (x : ℕ → E) :
    includePoint t (sgdAverage t x) (x t) = sgdAverage (t+1) x := by
  by_cases ht : t = 0
  · simp [ht, includePoint, sgdAverage, LeanOptimization.uniformAverage]
  rw [includePoint, sgdAverage, sgdAverage, sum_range_succ, Nat.cast_succ, smul_add, smul_smul]
  rw [show (t : ℝ) / (t+1) * (t : ℝ)⁻¹ = ((t : ℝ) + 1)⁻¹ by field_simp, one_div]

/-- Expected excess objective with t samples already seen and k still to
draw, starting at center x with running average w. -/
noncomputable def expected (u : E) : ℕ → ℕ → E → E → ℝ
  | _, 0, _, w => objective z c w - objective z c u
  | t, k+1, x, w =>
    (∑ i, expected u (t+1) k (next z c t x i) (includePoint t w x)) / n

theorem unbiased (hn : 0 < n) (x : E) :
    ((n : ℝ)⁻¹) • (∑ i, sample z c x i) = gradient z c x := by
  simp only [sample, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← smul_sum, Chapter02.SVM.gradient, direction, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul, div_eq_inv_mul]

variable {c} {x : E} {B : ℝ}

private theorem active_bound (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hz : ∀ i, c * ‖z i‖ ≤ B) (x : E) (i : Fin n) :
    ‖c • active (z i) x‖ ≤ B := by
  unfold active
  split
  · simpa using hB
  · rw [norm_smul, Real.norm_of_nonneg hc]
    exact hz i

theorem next_bound (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hz : ∀ i, c * ‖z i‖ ≤ B) (hx : ‖x‖ ≤ B) (t : ℕ) (i : Fin n) :
    ‖next z c t x i‖ ≤ B := by
  let η := 1 / ((t : ℝ) + 1)
  have he : 0 ≤ η := by unfold η; positivity
  have he' : η ≤ 1 := by unfold η; rw [div_le_iff₀ (by positivity)]; simp
  have h : next z c t x i = (1-η) • x + η • c • active (z i) x := by
    change x - η • (x - c • active (z i) x) = _
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg he, Real.norm_of_nonneg (sub_nonneg.mpr he')]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he'),
    mul_le_mul_of_nonneg_left (active_bound z hc hB hz x i) he]

private theorem mean_gap (hc : 0 ≤ c) (w x u : E) (t : ℕ) :
    ((t : ℝ) + 1) * (objective z c (includePoint t w x) - objective z c u) ≤
      t * (objective z c w - objective z c u) + (objective z c x - objective z c u) := by
  have hp : 0 < (t : ℝ) + 1 := by positivity
  have h := (convex z hc).2 (Set.mem_univ w) (Set.mem_univ x)
    (by positivity : 0 ≤ (t : ℝ) / (t+1)) (by positivity : 0 ≤ 1 / ((t : ℝ) + 1))
    (by rw [← add_div, div_self hp.ne'])
  rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, le_div_iff₀ hp] at h
  unfold includePoint
  linarith only [h]

private theorem distance_step (hc : 0 ≤ c) (hB : 0 ≤ B) (hz : ∀ i, c * ‖z i‖ ≤ B)
    (hx : ‖x‖ ≤ B) (t : ℕ) (i : Fin n) (u : E) :
    ((t : ℝ) + 1)/2 * ‖next z c t x i - u‖^2 ≤
      ((t : ℝ) + 1)/2 * ‖x-u‖^2 + inner ℝ (sample z c x i) (u-x) +
        2*B^2 * (1/((t : ℝ)+1)) := by
  have hg : ‖sample z c x i‖ ≤ 2*B :=
    (norm_sub_le _ _).trans ((add_le_add hx (active_bound z hc hB hz x i)).trans_eq (two_mul B).symm)
  rw [next, sub_right_comm x, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_right, real_inner_comm (sample z c x i), ← neg_sub x u, inner_neg_right]
  field_simp
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hg 2]

private noncomputable def budget (t : ℕ) := if t = 0 then (0 : ℝ) else 1 + Real.log t

private theorem budget_step (t : ℕ) :
    1 / ((t : ℝ)+1) ≤ budget (t+1) - budget t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [budget]
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((t : ℝ)+1) / t)
  rw [Real.log_div (by positivity) (by positivity), inv_div] at h
  simp only [budget, Nat.succ_ne_zero, ht.ne', ite_false, Nat.cast_succ]
  rw [show 1 - (t : ℝ)/(t+1) = 1/((t : ℝ)+1) by field_simp; ring] at h
  linarith

private theorem expected_aux (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hz : ∀ i, c * ‖z i‖ ≤ B) (u : E) (t k : ℕ) (w : E) (hx : ‖x‖ ≤ B) :
    ((t : ℝ) + k) * expected z c u t k x w ≤
      t * (objective z c w - objective z c u) + t/2 * ‖x-u‖^2 +
      2*B^2 * (budget (t+k) - budget t) := by
  induction k generalizing t w x with
  | zero =>
    simp only [expected, Nat.cast_zero, add_zero, sub_self, mul_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    let w' := includePoint t w x
    let A := ((t : ℝ) + 1) * (objective z c w' - objective z c u) +
      ((t : ℝ) + 1) / 2 * ‖x-u‖^2 + 2 * B^2 * (budget (t+(k+1)) - budget t)
    have hstep (i : Fin n) : ((t : ℝ) + (k+1 : ℕ)) *
        expected z c u (t+1) k (next z c t x i) w' ≤ A + inner ℝ (sample z c x i) (u-x) := by
      have hh := ih (t+1) w' (next_bound z hc hB hz hx t i)
      rw [Nat.cast_succ, show t + 1 + k = t + (k+1) by omega] at hh
      rw [Nat.cast_succ]
      unfold A
      linarith only [hh, distance_step z hc hB hz hx t i u,
        mul_le_mul_of_nonneg_left (budget_step t) (sq_nonneg B)]
    have hs := sum_le_sum (s := univ) (fun i _ => hstep i)
    rw [← mul_sum, sum_add_distrib, ← sum_inner, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    have hu := lower_model z hc x u
    rw [← unbiased z c hn, real_inner_smul_left, norm_sub_rev u x] at hu
    rw [expected, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (n : ℝ))).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0), div_eq_inv_mul]
    unfold A w'
    linarith only [hu, mean_gap z hc w x u t]

/-- Algorithm 10 at step 1/(t+1). The bound depends only on the data
through an upper bound on the scaled example norms. -/
theorem expected_bound (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hz : ∀ i, c * ‖z i‖ ≤ B) (u : E) {T : ℕ} (hT : 0 < T) :
    expected z c u 0 T 0 0 ≤ 2 * B^2 * (1 + Real.log T) / T := by
  have h := expected_aux z hn hc hB hz u 0 T 0 (x := 0) (by simpa using hB)
  simp only [budget, hT.ne', ite_false, ite_true, Nat.cast_zero, zero_add,
    zero_mul, zero_div, sub_zero, add_zero] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

end LeanOCO.Chapter03.SVM
