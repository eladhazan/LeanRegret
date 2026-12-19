module

public import LeanOptimization.VarianceReduction.Projected

/-!
# Fixed-step SVRG with a randomly chosen next anchor

The component index is drawn uniformly with replacement at each step.
Each epoch chooses one of its pre-update iterates uniformly as the next
anchor. Nested finite averages compute the expectation over all choices.
The strong growth assumption is used only at the start of each epoch.
-/

@[expose] public section

namespace LeanOptimization.VarianceReduction

open Finset

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ι → E → E} {grad : E → E} {f : E → ℝ} {u : E} {L α : ℝ}

/-- A smooth upper model at the query and a supporting plane at the
optimum suffice for the usual component estimate. -/
theorem component_bound {F : E → ℝ} {x a b : E} (hL : 0 < L)
    (hu : ∀ y, F u + inner ℝ b (y-u) ≤ F y)
    (hx : ∀ y, F y ≤ F x + inner ℝ a (y-x) + L/2 * ‖y-x‖^2) :
    ‖a-b‖^2 ≤ 2 * L * (F x - F u - inner ℝ b (x-u)) := by
  let y := x - (1/L) • (a-b)
  have h := (hu y).trans (hx y)
  rw [show y-u = x-u - (1/L) • (a-b) by unfold y; abel,
      show y-x = -((1/L) • (a-b)) by unfold y; abel,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  have e := real_inner_self_eq_norm_sq (a-b)
  rw [inner_sub_left] at e
  field_simp at h
  linarith only [h, e]

variable [Fintype ι]

/-- Individual smooth convex models imply expected smoothness at a stationary
optimum of the average, even if no component is stationary there. -/
theorem expected_smoothness {F : ι → E → ℝ}
    (hL : 0 < L) (havg : ∀ x, ∑ j, F j x = Fintype.card ι * f x)
    (hu : ∑ j, g j u = 0)
    (hsub : ∀ j y, F j u + inner ℝ (g j u) (y-u) ≤ F j y)
    (hs : ∀ j x y, F j y ≤ F j x + inner ℝ (g j x) (y-x) + L/2 * ‖y-x‖^2)
    (x : E) :
    (∑ j, ‖g j x - g j u‖^2) ≤ Fintype.card ι * (2 * L * (f x - f u)) := by
  refine (sum_le_sum (s := univ) fun j _ =>
    component_bound hL (hsub j) (hs j x)).trans_eq ?_
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← sum_inner, hu, inner_zero_left,
    havg, havg]
  ring

/-- The mean objective needs a supporting plane towards `u` and quadratic
growth. The components only need a second moment relative to `u`. -/
structure Model (f : E → ℝ) (g : ι → E → E) (grad : E → E)
    (u : E) (α L : ℝ) : Prop where
  strong : 0 < α
  smooth : 0 < L
  mean : IsMean Set.univ g grad
  stationary : grad u = 0
  support : ∀ x, f x - f u ≤ inner ℝ (grad x) (x-u)
  growth : ∀ x, α/2 * ‖x-u‖^2 ≤ f x - f u
  moment : ∀ x, (∑ j, ‖g j x - g j u‖^2) ≤ Fintype.card ι * (2 * L * (f x - f u))

/-- One SVRG update with step size `1/(8L)`. -/
noncomputable def step (g : ι → E → E) (grad : E → E) (L : ℝ) (c x : E) (j : ι) : E :=
  x - (1/(8*L)) • estimate g grad c x j

/-- Expected cumulative reward over an epoch of length `T`, starting at
`x` with anchor `c`. The reference gradient remains fixed. -/
noncomputable def epochSum (g : ι → E → E) (grad : E → E)
    (L : ℝ) (c : E) (reward : E → ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | n+1, x => reward x +
      (∑ j, epochSum g grad L c reward n (step g grad L c x j)) / Fintype.card ι

/-- Expected final objective gap after `N` epochs. Averaging the continuation
over the first epoch's plays chooses a uniform random next anchor. -/
noncomputable def expectedGap (f : E → ℝ) (g : ι → E → E) (grad : E → E)
    (u : E) (L : ℝ) (T : ℕ) : ℕ → E → ℝ
  | 0, c => f c - f u
  | n+1, c => epochSum g grad L c (expectedGap f g grad u L T n) T c / T

namespace Model

variable (h : Model f g grad u α L)
include h

/-- Both terms decay at the solution. A uniform bound on component
gradient norms is unnecessary. -/
theorem second_moment (c x : E) :
    (∑ j, ‖estimate g grad c x j‖^2) ≤
      Fintype.card ι * (4 * L * ((f x - f u) + (f c - f u))) := by
  have hc : (∑ j, ‖estimate g grad u c j - grad c‖^2) ≤
      Fintype.card ι * (2 * L * (f c - f u)) :=
    (le_add_of_nonneg_right (by positivity)).trans
      ((h.mean.variance_identity (Set.mem_univ u) (Set.mem_univ c)).le.trans (h.moment c))
  have aux (j : ι) : ‖estimate g grad c x j‖^2 ≤
      2 * ‖g j x - g j u‖^2 + 2 * ‖estimate g grad u c j - grad c‖^2 := by
    let a := g j x - g j u
    let b := estimate g grad u c j - grad c
    rw [show estimate g grad c x j = a - b by
      unfold a b estimate
      rw [h.stationary]
      abel]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans ?_
    change _ ≤ 2 * ‖a‖^2 + 2 * ‖b‖^2
    linarith only [sq_nonneg (‖a‖ - ‖b‖)]
  refine (sum_le_sum (s := univ) fun j _ => aux j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [hc, h.moment x]

variable [Nonempty ι]

/-- One step, averaged only over the fresh index, with the anchor fixed. -/
theorem progress (c x : E) :
    (∑ j, 16 * L * ‖step g grad L c x j - u‖^2) / Fintype.card ι +
      3 * (f x - f u) ≤ 16 * L * ‖x-u‖^2 + (f c - f u) := by
  have hl := h.smooth
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have aux (j : ι) : 16 * L * ‖step g grad L c x j - u‖^2 =
      16 * L * ‖x-u‖^2 - 4 * inner ℝ (estimate g grad c x j) (x-u) +
        ‖estimate g grad c x j‖^2 / (4*L) := by
    rw [step, sub_right_comm, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  simp only [aux, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, smul_eq_mul,
    ← mul_sum, ← sum_inner, h.mean.estimate_sum (Set.mem_univ c) (Set.mem_univ x),
    ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, ← sum_div]
  have hb := (div_le_iff₀ (show 0 < 4*L by positivity)).2
    ((h.second_moment c x).trans_eq (show _ =
      (Fintype.card ι * ((f x - f u) + (f c - f u))) * (4*L) by ring))
  rw [← le_sub_iff_add_le, div_le_iff₀ hcard]
  linarith only [hb, mul_le_mul_of_nonneg_left (h.support x) hcard.le]

/-- Sum the one-step inequalities along all sample paths without a
worst-case bound on any of the gradients. -/
theorem epoch_sum (c : E) (T : ℕ) (x : E) :
    3 * epochSum g grad L c (fun y => f y - f u) T x ≤
      16 * L * ‖x-u‖^2 + T * (f c - f u) := by
  have hl := h.smooth
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  induction T generalizing x with
  | zero => simp only [epochSum, Nat.cast_zero, zero_mul, add_zero, mul_zero]; positivity
  | succ t ih =>
    have hi := div_le_div_of_nonneg_right
      (sum_le_sum (s := univ) fun j _ => ih (step g grad L c x j)) hcard.le
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hcard.ne'] at hi
    rw [mul_div_assoc] at hi
    rw [epochSum, Nat.cast_succ]
    linarith only [hi, h.progress c x]

/-- At least 64 times the condition number gives a halving in expectation. -/
theorem contraction {T : ℕ} (ht : 64 * L ≤ α * T) (c : E) :
    epochSum g grad L c (fun y => f y - f u) T c / T ≤ (f c - f u) / 2 := by
  have hl := h.smooth
  have ha := h.strong
  have hT : 0 < (T : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ht) ha.le
  rw [div_le_iff₀ hT]
  linarith only [h.epoch_sum c T c,
    mul_le_mul_of_nonneg_right ht (sq_nonneg ‖c-u‖),
    mul_le_mul_of_nonneg_right (h.growth c) hT.le]

omit h [Nonempty ι] in
private theorem reward_comparison {a : ℝ} {reward gap : E → ℝ}
    (hr : ∀ z, reward z ≤ gap z / a) (c : E) (T : ℕ) (x : E) :
    epochSum g grad L c reward T x ≤ epochSum g grad L c gap T x / a := by
  induction T generalizing x with
  | zero => simp [epochSum]
  | succ t ih =>
    rw [epochSum, epochSum, add_div]
    refine add_le_add (hr x) ?_
    rw [div_right_comm _ _ a]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sum_div]
    exact sum_le_sum fun j _ => ih _

/-- Geometric convergence of SVRG. The next anchor is sampled uniformly
from the epoch, and all future component draws are fresh. -/
theorem geometric {T : ℕ} (ht : 64 * L ≤ α * T) (N : ℕ) (c : E) :
    expectedGap f g grad u L T N c ≤ (f c - f u) / 2^N := by
  induction N generalizing c with
  | zero => simp [expectedGap]
  | succ n ih =>
    rw [expectedGap]
    have hr := reward_comparison (g := g) (grad := grad) (L := L)
      (gap := fun z => f z - f u) ih c T c
    refine (div_le_div_of_nonneg_right hr (Nat.cast_nonneg T)).trans ?_
    rw [div_right_comm, pow_succ', div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (h.contraction ht c) (by positivity)

end Model

end LeanOptimization.VarianceReduction
