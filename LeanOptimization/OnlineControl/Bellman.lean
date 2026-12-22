module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Linarith

/-!
# Finite Markov chains and discounted Markov decision processes

Hazan and Singh, *Introduction to Online Control*, Theorems 3.2 and 3.8–3.10.
The chain convergence proof uses recurrence and a common positive column.
We use the expected one-step rewards. A policy can randomize separately
at every finite history. Its value is the limit of the expected truncated
returns, evaluated by finite sums.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Bellman
open Finset Filter
open scoped Topology NNReal

noncomputable section

/-- The reward is the conditional expectation given the state and action.
The contraction and LP arguments allow signed rewards. -/
structure Model (S A : Type*) [Fintype S] where
  p : S → A → S → ℝ
  reward : S → A → ℝ
  discount : ℝ
  nonneg : ∀ s a t, 0 ≤ p s a t
  stochastic : ∀ s a, ∑ t, p s a t = 1
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1

variable {S A : Type*} [Fintype S] (M : Model S A)

namespace Model

/-- Expected return from taking a and then using the continuation vector v. -/
def q (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + M.discount * ∑ t, M.p s a t * v t

theorem q_mono {v w : S → ℝ} (h : v ≤ w) (s : S) (a : A) :
    M.q v s a ≤ M.q w s a :=
  add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (h t) (M.nonneg s a t)))
    M.discount_nonneg

variable [Fintype A] [Nonempty A]

/-- Select one maximizing action at each state. -/
def greedy (v : S → ℝ) (s : S) : A :=
  (univ.exists_max_image (M.q v s) univ_nonempty).choose

/-- The Bellman optimality operator. -/
def step (v : S → ℝ) (s : S) : ℝ := M.q v s (M.greedy v s)

theorem q_le_step (v : S → ℝ) (s : S) (a : A) : M.q v s a ≤ M.step v s :=
  (univ.exists_max_image (M.q v s) univ_nonempty).choose_spec.2 a (mem_univ a)

theorem step_mono : Monotone M.step := by
  intro v w hv s
  exact (M.q_mono hv s (M.greedy v s)).trans (M.q_le_step w s _)

private theorem step_diff (v w : S → ℝ) (s : S) :
    M.step v s - M.step w s ≤ M.discount * ‖v - w‖ := by
  let a := M.greedy v s
  have h : (∑ t, M.p s a t * v t) - (∑ t, M.p s a t * w t) ≤ ‖v - w‖ := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ t, M.p s a t * ‖v - w‖ := by
        apply sum_le_sum
        intro t _
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (M.nonneg s a t)
        have b := norm_le_pi_norm (v - w) t
        rw [Pi.sub_apply, Real.norm_eq_abs] at b
        exact (le_abs_self _).trans b
      _ = _ := by rw [← sum_mul, M.stochastic, one_mul]
  calc
    _ ≤ M.q v s a - M.q w s a := sub_le_sub_left (M.q_le_step w s a) _
    _ ≤ _ := by
      rw [q, q, add_sub_add_left_eq_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left h M.discount_nonneg

theorem step_contraction (v w : S → ℝ) :
    ‖M.step v - M.step w‖ ≤ M.discount * ‖v - w‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg _))).mpr
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h := M.step_diff w v s
  rw [norm_sub_rev] at h
  exact ⟨by linarith only [h], M.step_diff v w s⟩

theorem contracting :
    ContractingWith (⟨M.discount, M.discount_nonneg⟩ : ℝ≥0) M.step := by
  refine ⟨NNReal.coe_lt_coe.mp M.discount_lt_one, LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  rw [dist_eq_norm, dist_eq_norm]
  exact M.step_contraction v w

/-- Optimality of this vector against all history-based policies is proved below. -/
def star : S → ℝ := ContractingWith.fixedPoint M.step M.contracting

theorem fixed : M.step M.star = M.star := M.contracting.fixedPoint_isFixedPt

theorem iterate_tendsto (v : S → ℝ) :
    Tendsto (fun n => M.step^[n] v) atTop (𝓝 M.star) :=
  M.contracting.tendsto_iterate_fixedPoint v

theorem iterate_bound (v : S → ℝ) (n : ℕ) :
    ‖M.star - M.step^[n] v‖ ≤ ‖M.step v - v‖ * M.discount ^ n / (1 - M.discount) := by
  have h := M.contracting.apriori_dist_iterate_fixedPoint_le v n
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at h
  exact h

/-- The LP inequalities in Theorem 3.9. -/
def Feasible (v : S → ℝ) : Prop := ∀ s a, M.q v s a ≤ v s

theorem star_feasible : M.Feasible M.star := by
  intro s a
  exact (M.q_le_step M.star s a).trans (congrFun M.fixed s).le

theorem least_feasible {v : S → ℝ} (hv : M.Feasible v) : M.star ≤ v := by
  have h (n : ℕ) : M.step^[n] v ≤ v := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (M.step_mono ih).trans (fun s => hv s (M.greedy v s))
  intro s
  exact le_of_tendsto (tendsto_pi_nhds.mp (M.iterate_tendsto v) s)
    (Eventually.of_forall (fun n => h n s))

/-- Theorem 3.9. Every different feasible vector has a strictly larger sum. -/
theorem lp_unique : M.Feasible M.star ∧
    ∀ v, M.Feasible v → v ≠ M.star → (∑ s, M.star s) < ∑ s, v s := by
  refine ⟨M.star_feasible, ?_⟩
  intro v hv hne
  have h := M.least_feasible hv
  have ane : ∃ s, M.star s < v s := by
    by_contra! hbad
    exact hne (le_antisymm hbad h)
  obtain ⟨s, hs⟩ := ane
  exact sum_lt_sum (fun i _ => h i) ⟨s, mem_univ _, hs⟩

/-- Subsolutions give increasing iterates, bounded above by the fixed point. -/
theorem increasing {v : S → ℝ} (h : v ≤ M.step v) (n : ℕ) :
    v ≤ M.step^[n] v ∧ M.step^[n] v ≤ M.step^[n+1] v ∧ M.step^[n+1] v ≤ M.star := by
  have mon : Monotone (fun t : ℕ => M.step^[t] v) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [Function.iterate_succ_apply]
    exact M.step_mono.iterate t h
  refine ⟨mon (Nat.zero_le n), mon (Nat.le_succ n), ?_⟩
  intro s
  exact ge_of_tendsto (tendsto_pi_nhds.mp (M.iterate_tendsto v) s)
    ((eventually_ge_atTop (n+1)).mono fun _ ht => mon ht s)

theorem zero_le_step (h : ∀ s a, 0 ≤ M.reward s a) : 0 ≤ M.step 0 := by
  intro s
  simpa [step, q] using h s (M.greedy 0 s)

/-- Theorem 3.10. The norm on a finite function space is the sup norm. -/
theorem value_iteration (lo : ∀ s a, 0 ≤ M.reward s a) (hi : ∀ s a, M.reward s a ≤ 1)
    (n : ℕ) :
    0 ≤ M.step^[n] 0 ∧ M.step^[n] 0 ≤ M.step^[n+1] 0 ∧ M.step^[n+1] 0 ≤ M.star ∧
    ‖M.star - M.step^[n+1] 0‖ ≤ M.discount * ‖M.star - M.step^[n] 0‖ ∧
    ‖M.star - M.step^[n] 0‖ ≤ M.discount ^ n / (1 - M.discount) := by
  have h := M.increasing (M.zero_le_step lo) n
  refine ⟨h.1, h.2.1, h.2.2, ?_, ?_⟩
  · have c := M.step_contraction M.star (M.step^[n] 0)
    rw [M.fixed, ← Function.iterate_succ_apply' M.step n 0] at c
    exact c
  · have one : ‖M.step 0‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro s
      rw [Real.norm_eq_abs, abs_of_nonneg (M.zero_le_step lo s)]
      simpa [step, q] using hi s (M.greedy 0 s)
    have b := M.iterate_bound 0 n
    rw [sub_zero] at b
    refine b.trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr M.discount_lt_one.le))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one (pow_nonneg M.discount_nonneg n)

end Model

/-- Each decision sees the current state and the complete list of past
state-action pairs, most recent first. -/
structure Policy (S A : Type*) [Fintype A] where
  law : List (S × A) → S → A → ℝ
  nonneg : ∀ h s a, 0 ≤ law h s a
  total : ∀ h s, ∑ a, law h s a = 1

variable [Fintype A]

/-- A deterministic stationary rule as a special case of a randomized policy. -/
def stationary (d : S → A) : Policy S A := by
  classical
  exact ⟨fun _ s a => if a = d s then 1 else 0,
    fun _ _ _ => by split <;> simp, fun _ _ => by simp⟩

namespace Model

/-- The expected truncated discounted return, evaluated by conditioning
on the first action and next state. -/
def truncated (π : Policy S A) : ℕ → List (S × A) → S → ℝ
  | 0, _, _ => 0
  | n+1, h, s => ∑ a, π.law h s a * M.q (truncated π n ((s,a)::h)) s a

theorem truncated_stationary (d : S → A) (n : ℕ) (h : List (S × A)) (s : S) :
    M.truncated (stationary d) (n+1) h s =
      M.q (M.truncated (stationary d) n ((s,d s)::h)) s (d s) := by
  classical
  rw [truncated, sum_eq_single (d s)]
  · simp [stationary]
  · intro a _ ha
    simp [stationary, ha]
  · simp

theorem truncated_mono (lo : ∀ s a, 0 ≤ M.reward s a)
    (π : Policy S A) (h : List (S × A)) (s : S) :
    Monotone (fun n => M.truncated π n h s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing h s with
  | zero =>
    simp only [truncated]
    apply sum_nonneg
    intro a _
    apply mul_nonneg (π.nonneg h s a)
    simpa [q] using lo s a
  | succ n ih =>
    rw [truncated, truncated]
    apply sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left
      (M.q_mono (fun t => ih ((s,a)::h) t) s a) (π.nonneg h s a)

variable [Nonempty A]

/-- Every policy, including a nonstationary one, is bounded by the fixed
point. The induction uses the actual history extended by the sampled action. -/
theorem truncated_le (lo : ∀ s a, 0 ≤ M.reward s a) (π : Policy S A) (n : ℕ)
    (h : List (S × A)) (s : S) : M.truncated π n h s ≤ M.star s := by
  induction n generalizing h s with
  | zero =>
    have b := M.increasing (M.zero_le_step lo) 0
    exact ((b.1.trans b.2.1).trans b.2.2) s
  | succ n ih =>
    rw [truncated]
    calc
      _ ≤ ∑ a, π.law h s a * M.star s := by
        apply sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left
          ((M.q_mono (fun t => ih ((s,a)::h) t) s a).trans (M.star_feasible s a))
          (π.nonneg h s a)
      _ = _ := by rw [← sum_mul, π.total, one_mul]

omit [Nonempty A] in
/-- For nonnegative rewards the increasing limit equals this supremum. -/
def value (π : Policy S A) (s : S) : ℝ := ⨆ n, M.truncated π n [] s

theorem truncated_tendsto (lo : ∀ s a, 0 ≤ M.reward s a) (π : Policy S A) (s : S) :
    Tendsto (fun n => M.truncated π n [] s) atTop (𝓝 (M.value π s)) := by
  refine tendsto_atTop_ciSup (M.truncated_mono lo π [] s) ⟨M.star s, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact M.truncated_le lo π n [] s

theorem value_le (lo : ∀ s a, 0 ≤ M.reward s a) (π : Policy S A) :
    M.value π ≤ M.star :=
  fun s => ciSup_le (fun n => M.truncated_le lo π n [] s)

/-- A greedy stationary policy incurs at most a discounted terminal tail.
This avoids any assumption that an optimal continuation already exists. -/
theorem greedy_tail (d : S → A) (hd : ∀ s, M.q M.star s (d s) = M.star s)
    (n : ℕ) (h : List (S × A)) (s : S) :
    M.star s - M.truncated (stationary d) n h s ≤ M.discount ^ n * ‖M.star‖ := by
  induction n generalizing h s with
  | zero =>
    rw [truncated, sub_zero, pow_zero, one_mul]
    have b := norm_le_pi_norm M.star s
    rw [Real.norm_eq_abs] at b
    exact (le_abs_self _).trans b
  | succ n ih =>
    rw [truncated_stationary, ← hd s, q, q, add_sub_add_left_eq_sub, ← mul_sub,
      pow_succ', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ M.discount_nonneg
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ t, M.p s (d s) t * (M.discount ^ n * ‖M.star‖) := by
        apply sum_le_sum
        intro t _
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (ih ((s,d s)::h) t) (M.nonneg s _ t)
      _ = _ := by rw [← sum_mul, M.stochastic, one_mul]

/-- Any maximizing selector attains the fixed point simultaneously at all states. -/
theorem greedy_value (lo : ∀ s a, 0 ≤ M.reward s a) (d : S → A)
    (hd : ∀ s, M.q M.star s (d s) = M.star s) : M.value (stationary d) = M.star := by
  refine le_antisymm (M.value_le lo _) ?_
  intro s
  have left := (tendsto_const_nhds (x := M.star s)).sub
    (M.truncated_tendsto lo (stationary d) s)
  have right := (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
    M.discount_lt_one).mul_const ‖M.star‖
  have h := le_of_tendsto_of_tendsto left right
    (Eventually.of_forall (fun n => M.greedy_tail d hd n [] s))
  rw [zero_mul] at h
  exact sub_nonpos.mp h

/-- Optimality means weakly dominating every policy at every initial state. -/
def Optimal (π : Policy S A) : Prop := ∀ τ : Policy S A, M.value τ ≤ M.value π

/-- Theorem 3.8. There is a deterministic stationary optimal policy.
Every optimal policy has the same value, the Bellman fixed point. -/
theorem stationary_optimal (lo : ∀ s a, 0 ≤ M.reward s a) :
    (∃ d : S → A, M.Optimal (stationary d)) ∧
      ∀ π : Policy S A, M.Optimal π ↔ M.value π = M.star := by
  have greedy := M.greedy_value lo (M.greedy M.star) (congrFun M.fixed)
  have criterion (π : Policy S A) : M.Optimal π ↔ M.value π = M.star := by
    constructor
    · intro h
      exact le_antisymm (M.value_le lo π) (greedy ▸ h (stationary (M.greedy M.star)))
    · intro e τ
      rw [e]
      exact M.value_le lo τ
  exact ⟨⟨M.greedy M.star, (criterion _).mpr greedy⟩, criterion⟩

/-- The pointwise supremum over policies coincides with the fixed point. -/
theorem optimal_value (lo : ∀ s a, 0 ≤ M.reward s a) (s : S) :
    (⨆ π : Policy S A, M.value π s) = M.star s := by
  let π := stationary (M.greedy M.star)
  have : Nonempty (Policy S A) := ⟨π⟩
  have b : BddAbove (Set.range (fun τ : Policy S A => M.value τ s)) := by
    refine ⟨M.star s, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact M.value_le lo τ s
  refine le_antisymm (ciSup_le (fun τ => M.value_le lo τ s)) ?_
  exact le_ciSup_of_le b π (congrFun
    (M.greedy_value lo (M.greedy M.star) (congrFun M.fixed)) s).ge

end Model

namespace Markov
open Matrix

variable {S : Type*} [Fintype S] {P : Matrix S S ℝ}

/-- Row-stochastic matrix of a finite chain. -/
structure Stochastic (P : Matrix S S ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  total : ∀ i, ∑ j, P i j = 1

def absolute (x : S → ℝ) (i : S) : ℝ := |x i|

private theorem row_sum (x : S → ℝ) (c : ℝ) (h : ∀ i, ∑ j, P i j = c) :
    ∑ j, (x ᵥ* P) j = (∑ i, x i) * c := by
  simp only [vecMul, dotProduct]
  rw [sum_comm, sum_mul]
  exact sum_congr rfl (fun i _ => by rw [← mul_sum, h])

private theorem abs_row (x : S → ℝ) (hp : ∀ i j, 0 ≤ P i j) (j : S) :
    |(x ᵥ* P) j| ≤ (absolute x ᵥ* P) j := by
  simp only [vecMul, dotProduct, absolute]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_nonneg (hp i j)])

theorem absolute_stationary (hp : Stochastic P) {x : S → ℝ} (hx : x ᵥ* P = x) :
    absolute x ᵥ* P = absolute x := by
  have h (j : S) (_ : j ∈ univ) : absolute x j ≤ (absolute x ᵥ* P) j := by
    have b := abs_row x hp.nonneg j
    rw [hx] at b
    exact b
  have e := row_sum (absolute x) 1 hp.total
  rw [mul_one] at e
  exact funext fun j => ((sum_eq_sum_iff_of_le h).mp e.symm j (mem_univ j)).symm

/-- Detailed balance implies stationarity. -/
theorem reversible_stationary (hp : Stochastic P) (π : S → ℝ)
    (h : ∀ i j, π i * P i j = π j * P j i) : π ᵥ* P = π := by
  ext j
  change ∑ i, π i * P i j = π j
  rw [sum_congr rfl (fun i _ => h i j), ← mul_sum, hp.total, mul_one]

variable [DecidableEq S]

/-- Theorem 3.2(i). The absolute value of a left eigenvector with
eigenvalue one is stationary, so it suffices to normalize it. -/
theorem exists_stationary [Nonempty S] (hp : Stochastic P) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧ π ᵥ* P = π := by
  have h : (P - 1).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, ?_, ?_⟩
    · intro e
      have z := congrFun e (Classical.arbitrary S)
      exact one_ne_zero (α := ℝ) z
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    ext i
    simpa only [mulVec, dotProduct, mul_one] using hp.total i
  obtain ⟨x, hx, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at he
  have hpos : 0 < ∑ i, absolute x i := by
    refine sum_pos' (fun i _ => abs_nonneg _) ?_
    have : ∃ i, x i ≠ 0 := by
      by_contra! h'
      exact hx (funext h')
    obtain ⟨i, hi⟩ := this
    exact ⟨i, mem_univ _, abs_pos.mpr hi⟩
  refine ⟨(∑ i, absolute x i)⁻¹ • absolute x, fun i => ?_, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg _)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hpos.ne']
  · rw [smul_vecMul, absolute_stationary hp he]

theorem power (hp : Stochastic P) (n : ℕ) : Stochastic (P ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> simp
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro i j
      rw [Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih.nonneg i k) (hp.nonneg k j)
    · intro i
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum, hp.total, mul_one, ih.total]

private theorem invariant_power {x : S → ℝ} (hx : x ᵥ* P = x) (n : ℕ) :
    x ᵥ* (P ^ n) = x := by
  induction n with
  | zero => rw [pow_zero, vecMul_one]
  | succ _ ih => rw [pow_succ, ← vecMul_vecMul, ih, hx]

/-- Theorem 3.2(ii). A signed stationary vector of zero mass vanishes.
For irreducible chains a nonnegative stationary vector that vanishes
anywhere vanishes everywhere. Apply this to the positive and negative parts. -/
theorem unique_stationary (hp : Stochastic P)
    (irred : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    {π τ : S → ℝ} (hπ : π ᵥ* P = π) (hτ : τ ᵥ* P = τ)
    (ht : ∑ i, π i = ∑ i, τ i) : π = τ := by
  let x := π - τ
  have hx : x ᵥ* P = x := by rw [show x = π - τ from rfl, sub_vecMul, hπ, hτ]
  have mass : (∑ i, x i) = 0 := by
    simp only [x, Pi.sub_apply, sum_sub_distrib, ht, sub_self]
  have nonneg (i : S) : 0 ≤ x i := by
    by_contra! hi
    have pos : ∃ j, 0 ≤ x j := by
      by_contra! h
      have e := sum_lt_sum (s := (univ : Finset S)) (fun j _ => (h j).le)
        ⟨i, mem_univ _, hi⟩
      simp [mass] at e
    obtain ⟨j,hj⟩ := pos
    obtain ⟨n,hn⟩ := irred i j
    let y := absolute x - x
    have hy : y ᵥ* P = y := by
      unfold y
      rw [sub_vecMul, hx, absolute_stationary hp hx]
    have hpositive : 0 < (y ᵥ* (P^n)) j := by
      refine sum_pos' (fun k _ =>
        mul_nonneg (sub_nonneg.mpr (le_abs_self (x k))) ((power hp n).nonneg k j))
          ⟨i, mem_univ _, mul_pos ?_ hn⟩
      change 0 < |x i| - x i
      exact sub_pos.mpr (hi.trans_le (abs_nonneg _))
    rw [invariant_power hy] at hpositive
    change 0 < |x j| - x j at hpositive
    rw [abs_of_nonneg hj, sub_self] at hpositive
    exact lt_irrefl _ hpositive
  exact sub_eq_zero.mp (show π - τ = 0 from
    funext fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp mass i (mem_univ _))


private theorem positive_sum (hp : Stochastic P) {n m : ℕ} {i j k : S}
    (h : 0 < (P^n) i j) (g : 0 < (P^m) j k) : 0 < (P^(n + m)) i k := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_pos' (fun t _ =>
    mul_nonneg ((power hp n).nonneg i t) ((power hp m).nonneg t k))
    ⟨j, mem_univ _, mul_pos h g⟩

/-- Aperiodicity means every common divisor of positive return times is one. -/
def AperiodicAt (P : Matrix S S ℝ) (r : S) : Prop :=
  ∀ d : ℕ, (∀ n : ℕ, 0 < n → 0 < (P^n) r r → d ∣ n) → d = 1

/-- A minimal gap between return times divides every return time. Thus
aperiodicity supplies two consecutive returns, giving every large length. -/
theorem eventual_returns (hp : Stochastic P) {r : S} (ap : AperiodicAt P r) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (P^n) r r := by
  classical
  let R := fun n : ℕ => 0 < (P^n) r r
  have zero : R 0 := by simp [R]
  have add {a b : ℕ} (h : R a) (k : R b) : R (a + b) := positive_sum hp h k
  have mul {a : ℕ} (h : R a) (k : ℕ) : R (k*a) := by
    induction k with
    | zero => simpa using zero
    | succ k ih => rw [Nat.succ_mul]; exact add ih h
  let gap := fun d : ℕ => 0 < d ∧ ∃ a, R a ∧ R (a+d)
  have ex : ∃ d, gap d := by
    by_contra h
    have e := ap 2 fun n hn hr =>
      False.elim (h ⟨n, hn, 0, zero, by simpa only [zero_add] using hr⟩)
    omega
  let d := Nat.find ex
  have hd : gap d := Nat.find_spec ex
  obtain ⟨a, ha, hb⟩ := hd.2
  have one : d = 1 := by
    apply ap
    intro n _ hn
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra h
    let k := n / d
    have z : k * (a+d) + n % d = k * a + n := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm k d, Nat.add_comm (d*k)]
      rw [show n%d + d*k = n from Nat.mod_add_div n d]
    have g : gap (n%d) :=
      ⟨Nat.pos_of_ne_zero h, k * (a+d), mul hb k, by rw [z]; exact add (mul ha k) hn⟩
    exact (Nat.not_le_of_lt (Nat.mod_lt n hd.1)) (Nat.find_min' ex g)
  rw [one] at hb
  refine ⟨a*a, fun n hn => ?_⟩
  by_cases az : a = 0
  · rw [az, zero_add] at hb
    simpa using mul hb n
  have hdiv : a ≤ n/a := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero az)).mpr hn
  have hmod : n%a ≤ n/a := (Nat.mod_lt n (Nat.pos_of_ne_zero az)).le.trans hdiv
  have z : (n/a - n%a)*a + n%a*(a+1) = n := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel hmod, Nat.mul_comm (n/a) a, Nat.add_comm]
    exact Nat.mod_add_div n a
  exact z ▸ add (mul ha (n/a-n%a)) (mul hb (n%a))

theorem common_column (hp : Stochastic P) (irred : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    {r : S} (ap : AperiodicAt P r) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, ε ≤ (P^k) i r := by
  obtain ⟨N,hN⟩ := eventual_returns hp ap
  choose b hb using fun i => irred i r
  let k := univ.sup b + N
  have hpos (i : S) : 0 < (P^k) i r := by
    have h : b i + N ≤ k := Nat.add_le_add_right (le_sup (mem_univ i)) N
    have g := positive_sum hp (hb i) (hN (k - b i) (by omega))
    rwa [Nat.add_sub_of_le (show b i ≤ k by omega)] at g
  have : Nonempty S := ⟨r⟩
  obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun j => (P^k) j r) univ_nonempty
  refine ⟨k, (P^k) i r, hpos i, ?_, fun j => hi j (mem_univ j)⟩
  exact (single_le_sum (fun j _ => (power hp k).nonneg i j) (mem_univ r)).trans
    ((power hp k).total i).le

/-- The one-norm of a signed vector. -/
def mass (x : S → ℝ) : ℝ := ∑ i, |x i|

omit [DecidableEq S] in
private theorem mass_bound {Q : Matrix S S ℝ} (x : S → ℝ) {c : ℝ}
    (hp : ∀ i j, 0 ≤ Q i j) (hs : ∀ i, ∑ j, Q i j = c) :
    mass (x ᵥ* Q) ≤ mass x * c := by
  exact (sum_le_sum (s := univ) (fun j _ => abs_row x hp j)).trans_eq (row_sum _ c hs)

/-- Subtract the common mass in column r. Its contribution cancels on
every vector of total mass zero. -/
theorem common_mass_bound (hp : Stochastic P) (r : S) {ε : ℝ} (he : ∀ i, ε ≤ P i r)
    {x : S → ℝ} (hx : ∑ i, x i = 0) : mass (x ᵥ* P) ≤ mass x * (1-ε) := by
  let Q : Matrix S S ℝ := Matrix.of fun _ j => if j = r then ε else 0
  have pos (i j : S) : 0 ≤ (P-Q) i j := by
    rw [Matrix.sub_apply, sub_nonneg]
    by_cases h : j = r
    · subst j
      simpa [Q] using he i
    · simpa [Q, h] using hp.nonneg i j
  have hs (i : S) : ∑ j, (P-Q) i j = 1-ε := by
    simp [Matrix.sub_apply, sum_sub_distrib, hp.total, Q]
  have hz : x ᵥ* Q = 0 := by
    ext j
    change (∑ i, x i * (if j = r then ε else 0)) = 0
    rw [← sum_mul, hx, zero_mul]
  have b := mass_bound x pos hs
  rwa [vecMul_sub, hz, sub_zero] at b

private theorem block_bound (hp : Stochastic P) (r : S)
    (k : ℕ) (q : ℝ) (hq : 0 ≤ q) (he : ∀ i, 1-q ≤ (P^k) i r)
    {x : S → ℝ} (hx : ∑ i, x i = 0) (m : ℕ) :
    mass (x ᵥ* (P^(k*m))) ≤ mass x * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := power hp (k*m)
    have hz := row_sum x 1 hr.total
    rw [hx, zero_mul] at hz
    have b := common_mass_bound (power hp k) r he hz
    rw [sub_sub_cancel] at b
    rw [Nat.mul_succ, pow_add, ← vecMul_vecMul, pow_succ, ← mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_right ih hq)

/-- Theorem 3.2(iii). In fact, aperiodicity at one state suffices.
Convergence holds for every initial vector with matching total mass. -/
theorem convergence (hp : Stochastic P) (irred : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    {r : S} (ap : AperiodicAt P r) {π x : S → ℝ}
    (hπ : π ᵥ* P = π) (ht : ∑ i, x i = ∑ i, π i) :
    Tendsto (fun n : ℕ => x ᵥ* (P^n)) atTop (𝓝 π) := by
  obtain ⟨k, ε, hε, he, h⟩ := common_column hp irred ap
  have eq : ∀ i, 1-(1-ε) ≤ (P^k) i r := by simpa only [sub_sub_cancel] using h
  have hz : ∑ i, (x-π) i = 0 := by simp only [Pi.sub_apply, sum_sub_distrib, ht, sub_self]
  have hq := sub_nonneg.mpr he
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq (sub_lt_self 1 hε)).const_mul
    (mass (x-π))
  rw [mul_zero] at hlim
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k*m, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have bound : |(x ᵥ* P^n) i - π i| ≤ mass ((x-π) ᵥ* (P^n)) := by
    rw [sub_vecMul, invariant_power hπ]
    exact single_le_sum (fun j _ => abs_nonneg ((x ᵥ* P^n - π) j)) (mem_univ i)
  apply lt_of_le_of_lt bound
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, ← vecMul_vecMul]
  have tail := mass_bound ((x-π) ᵥ* (P^(k*m))) (power hp d).nonneg (power hp d).total
  rw [mul_one] at tail
  exact (tail.trans (block_bound hp r k (1-ε) hq eq hz m)).trans_lt hm

end Markov

end

end LeanOptimization.OnlineControl.Bellman
