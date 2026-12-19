module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inexact preconditioned descent

An exact solution `p` of `P p = g` is a witness for the proof. The algorithm
uses `w` with relative **squared** error at most `δ` in the metric `P`.
Only the lower model towards the comparator and the upper model along the
step are used. Each iteration can change the metric, solver and tolerances.
-/

@[expose] public section

namespace LeanOptimization.Preconditioned

open Finset Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L δ : ℝ} {f : E → ℝ} {x u g p w y : E} {P : E →ₗ[ℝ] E}

/-- Local quadratic lower and upper models for a single inexact linear solve.
The metric can be singular. -/
structure Step (f : E → ℝ) (u x y g p w : E) (P : E →ₗ[ℝ] E) (μ L δ : ℝ) : Prop where
  strong : 0 < μ
  order : μ ≤ L
  tolerance : δ ∈ Set.Icc (0:ℝ) 1
  positive : ∀ a, 0 ≤ inner ℝ (P a) a
  symmetric : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b)
  solve : P p = g
  error : inner ℝ (P (w-p)) (w-p) ≤ δ * inner ℝ (P p) p
  lower : f x + inner ℝ g (u-x) + μ / 2 * inner ℝ (P (u-x)) (u-x) ≤ f u
  upper : f y ≤ f x + inner ℝ g (y-x) + L / 2 * inner ℝ (P (y-x)) (y-x)
  update : y = x - L⁻¹ • w

/-- Completing a square around the exact solution controls the current gap. -/
theorem Step.gap (h : Step f u x y g p w P μ L δ) :
    2*μ * (f x - f u) ≤ inner ℝ g p := by
  have hq := h.positive (μ • (u-x) + p)
  have hs : inner ℝ (P (u-x)) p = inner ℝ g (u-x) := by
    rw [h.symmetric, h.solve, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h.solve, hs] at hq
  linarith only [hq, mul_le_mul_of_nonneg_left h.lower h.strong.le]

/-- The loss in guaranteed improvement equals the error energy in the upper model. -/
theorem Step.decrease (h : Step f u x y g p w P μ L δ) :
    (1-δ) * inner ℝ g p ≤ 2*L * (f x - f y) := by
  have hl := h.strong.trans_le h.order
  have he := h.error
  have hs : inner ℝ (P w) p = inner ℝ g w := by
    rw [h.symmetric, h.solve, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, h.solve, hs] at he
  have hu := h.upper
  have hy : y - x = -(L⁻¹ • w) := by rw [h.update]; abel
  rw [hy] at hu
  simp only [map_neg, map_smul, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right] at hu
  field_simp at hu
  linarith only [hu, he]

/-- Exact and inexact solves share the contraction `1 - (1-δ)μ/L`. -/
theorem Step.contraction (h : Step f u x y g p w P μ L δ) :
    f y - f u ≤ (1 - (1-δ)*μ/L) * (f x - f u) := by
  have hl := h.strong.trans_le h.order
  field_simp
  linarith only [h.decrease, mul_le_mul_of_nonneg_left h.gap (sub_nonneg.mpr h.tolerance.2)]

/-- Exact-solve specialization for the fixed model of OptML Algorithm 15. -/
theorem exact_step (hpos : ∀ a, 0 ≤ inner ℝ (P a) a)
    (hs : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b)) (hi : P p = g)
    (hl : f x + inner ℝ g (u-x) + inner ℝ (P (u-x)) (u-x) / 4 ≤ f u)
    (hu : f y ≤ f x + inner ℝ g (y-x) + inner ℝ (P (y-x)) (y-x))
    (hy : y = x - (1/2 : ℝ) • p) : f y - f u ≤ (3/4) * (f x - f u) := by
  have h : Step f u x y g p p P (1/2) 2 0 :=
    ⟨by norm_num, by norm_num, by simp, hpos, hs, hi, by simp,
      by linarith only [hl], by linarith only [hu], by simpa only [one_div] using hy⟩
  convert h.contraction using 2
  norm_num

variable {T : ℕ}

/-- A pathwise product bound with time-varying relative errors and metrics. -/
theorem product_rate {a g p w : ℕ → E} {Q : ℕ → E →ₗ[ℝ] E} {m L δ : ℕ → ℝ}
    (hs : ∀ t < T, Step f u (a t) (a (t+1)) (g t) (p t) (w t) (Q t) (m t) (L t) (δ t)) :
    f (a T) - f u ≤ (f (a 0) - f u) * ∏ t ∈ range T, (1-(1-δ t)*m t/L t) := by
  induction T with
  | zero => simp
  | succ t ih =>
    have h := hs t (Nat.lt_succ_self _)
    have hn : 0 ≤ 1 - (1-δ t)*m t/L t := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (h.strong.trans_le h.order), one_mul]
      exact (mul_le_of_le_one_left h.strong.le (sub_le_self _ h.tolerance.1)).trans h.order
    rw [prod_range_succ, ← mul_assoc, mul_comm _ (1 - _)]
    exact h.contraction.trans (mul_le_mul_of_nonneg_left
      (ih fun j hj => hs j (Nat.lt_succ_of_lt hj)) hn)

/-- Exponential form, useful when the relative tolerances vary along the run. -/
theorem exp_rate {a g p w : ℕ → E} {Q : ℕ → E →ₗ[ℝ] E} {m L δ : ℕ → ℝ}
    (h0 : f u ≤ f (a 0))
    (hs : ∀ t < T, Step f u (a t) (a (t+1)) (g t) (p t) (w t) (Q t) (m t) (L t) (δ t)) :
    f (a T) - f u ≤ (f (a 0) - f u) * exp (-(∑ t ∈ range T, (1-δ t)*m t/L t)) := by
  refine (product_rate hs).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h0))
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · intro t ht
    have h := hs t (mem_range.mp ht)
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (h.strong.trans_le h.order), one_mul]
    exact (mul_le_of_le_one_left h.strong.le (sub_le_self _ h.tolerance.1)).trans h.order
  · intro t _
    rw [sub_eq_neg_add]
    exact Real.add_one_le_exp _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Direct geometric estimate for the exact half step. -/
theorem exact_rate {a : ℕ → E}
    (hs : ∀ t < T, f (a (t+1)) - f u ≤ (3/4) * (f (a t) - f u)) :
    f (a T) - f u ≤ (f (a 0) - f u) * (3/4)^T := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ (3/4:ℝ)]
    exact (hs t (by omega)).trans (mul_le_mul_of_nonneg_left
      (ih fun j hj => hs j (Nat.lt_succ_of_lt hj)) (by norm_num))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A consequence of the product bound that retains the exact exponent 1/4. -/
theorem exact_exp_rate {a : ℕ → E} (h0 : f u ≤ f (a 0))
    (hs : ∀ t < T, f (a (t+1)) - f u ≤ (3/4) * (f (a t) - f u)) :
    f (a T) - f u ≤ (f (a 0) - f u) * exp (-(T:ℝ)/4) := by
  refine (exact_rate hs).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h0))
  rw [show -(T:ℝ)/4 = T*(-1/4:ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (-1/4)]) _

/- The segment argument follows the directional formulation in OptML Chapter 10. -/
theorem chord_monotone {F : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c, HasDerivAt F c t ∧ 0 ≤ c) :
    MonotoneOn F (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro s hs
    obtain ⟨v, hv, hb⟩ := hd s (interior_subset hs)
    rw [hv.deriv]
    exact hb

/-- A lower bound on the second derivative along a unit time interval
gives the quadratic lower bound at its right endpoint. -/
theorem chord_lower {F G : ℝ → ℝ} {r : ℝ}
    (hF : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ c, HasDerivAt G c t ∧ r ≤ c) :
    F 0 + G 0 + r/2 ≤ F 1 := by
  let A (t : ℝ) := G t - t * r
  have ha : MonotoneOn A (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    obtain ⟨c, hc, hb⟩ := hG t ht
    refine ⟨_, hc.sub ((hasDerivAt_id' t).mul_const r), ?_⟩
    rw [one_mul]
    exact sub_nonneg.mpr hb
  let B (t : ℝ) := F t - t * G 0 - t^2 * (r/2)
  have hb : MonotoneOn B (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    refine ⟨_, ((hF t ht).sub ((hasDerivAt_id' t).mul_const (G 0))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (r/2)), ?_⟩
    have h := ha (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [A, zero_mul, sub_zero] at h
    norm_num
    linarith only [h]
  have h := hb (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [B] at h
  linarith only [h]


/-- Integrate Hessian bounds on a single chord, allowing distinct curvature
constants and a metric chosen for this pair of endpoints only. -/
theorem models {grad : E → E} {K : Set E} (hK : Convex ℝ K)
    (hx : x ∈ K) (hy : y ∈ K)
    (hf : ∀ t : ℝ, x + t • (y-x) ∈ K →
      HasDerivAt (fun s : ℝ => f (x + s • (y-x))) (inner ℝ (grad (x + t • (y-x))) (y-x)) t)
    (hg : ∀ t : ℝ, x + t • (y-x) ∈ K →
      ∃ c, HasDerivAt (fun s : ℝ => inner ℝ (grad (x + s • (y-x))) (y-x)) c t ∧
        μ * inner ℝ (P (y-x)) (y-x) ≤ c ∧ c ≤ L * inner ℝ (P (y-x)) (y-x)) :
    f x + inner ℝ (grad x) (y-x) + μ/2 * inner ℝ (P (y-x)) (y-x) ≤ f y ∧
    f y ≤ f x + inner ℝ (grad x) (y-x) + L/2 * inner ℝ (P (y-x)) (y-x) := by
  let w := y-x
  let F (t : ℝ) := f (x + t • w)
  let G (t : ℝ) := inner ℝ (grad (x + t • w)) w
  let q := inner ℝ (P w) w
  have hy' : x + w = y := by unfold w; abel
  have mem (t : ℝ) (ht : t ∈ Set.Icc 0 1) : x + t • w ∈ K := by
    have hxy := hK hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [← hy', sub_smul, one_smul, smul_add] at hxy
    rw [show x + t • w = x - t • x + (t • x + t • w) by abel]
    exact hxy
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt F (G t) t := hf t (mem t ht)
  have hl : F 0 + G 0 + μ*q/2 ≤ F 1 := by
    apply chord_lower hd
    intro t ht
    obtain ⟨c, hc, hb, _⟩ := hg t (mem t ht)
    exact ⟨c, hc, hb⟩
  have hu : -F 0 + -G 0 + (-(L*q))/2 ≤ -F 1 := by
    apply chord_lower (F := fun t => -F t) (G := fun t => -G t) (r := -(L*q))
      (fun t ht => (hd t ht).neg)
    intro t ht
    obtain ⟨c, hc, _, hb⟩ := hg t (mem t ht)
    exact ⟨-c, hc.neg, neg_le_neg hb⟩
  simp only [F, G, q, zero_smul, add_zero, one_smul, hy'] at hl hu
  unfold w at hl hu
  constructor <;> linarith only [hl, hu]

end LeanOptimization.Preconditioned
