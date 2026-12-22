module

public import LeanControl.Bellman
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! Exercises 3.1–3.5 of Hazan and Singh, *Introduction to Online Control*. -/

@[expose] public section

namespace ControlSolutions.MDP

open LeanOptimization.OnlineControl.Bellman Finset Filter Matrix
open scoped Topology

variable {S A : Type*} [Fintype S] {P : Matrix S S ℝ}

/-- 3.1(a). The stationary left eigenvector can be chosen to be a distribution. -/
theorem eigenvectors [Nonempty S] (hp : Markov.Stochastic P) :
    P *ᵥ (fun _ => 1) = (fun _ => 1) ∧
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧ π ᵥ* P = π := by
  classical
  refine ⟨funext fun i => ?_, Markov.exists_stationary hp⟩
  simpa only [mulVec, dotProduct, mul_one] using hp.total i

/-- 3.1(b). Work over the complex numbers to include non-real eigenvalues. -/
theorem eigenvalue_bound (hp : Markov.Stochastic P) {z : S → ℂ} (hz : z ≠ 0)
    {μ : ℂ} (he : ∀ i, (∑ j, (P i j : ℂ) * z j) = μ * z i) : ‖μ‖ ≤ 1 := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun k => ‖z k‖) ⟨j, mem_univ j⟩
  apply le_of_mul_le_mul_right _ ((norm_pos_iff.mpr hj).trans_le (hi j (mem_univ j)))
  calc
    ‖μ‖ * ‖z i‖ = ‖∑ k, (P i k : ℂ) * z k‖ := by rw [he, norm_mul]
    _ ≤ ∑ k, ‖(P i k : ℂ) * z k‖ := norm_sum_le _ _
    _ ≤ ∑ k, P i k * ‖z i‖ := by
      apply sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp.nonneg i k)]
      exact mul_le_mul_of_nonneg_left (hi k hk) (hp.nonneg i k)
    _ = _ := by rw [← sum_mul, hp.total]

/-- 3.1(c). The library's common-column argument does not require diagonalizability. -/
theorem mixing [DecidableEq S] [Nonempty S] (hp : Markov.Stochastic P)
    (irred : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j) (ap : ∀ i, Markov.AperiodicAt P i)
    {π x : S → ℝ} (inv : π ᵥ* P = π) (hπ : ∑ i, π i = 1) (hx : ∑ i, x i = 1) :
    Tendsto (fun n : ℕ => x ᵥ* (P^n)) atTop (𝓝 π) :=
  Markov.convergence hp irred (ap (Classical.arbitrary S)) inv (hx.trans hπ.symm)

/-- 3.4. Only row sums and the balance equations are needed. -/
theorem balance (hp : Markov.Stochastic P) (π : S → ℝ)
    (h : ∀ i j, π i * P i j = π j * P j i) : π ᵥ* P = π :=
  Markov.reversible_stationary hp π h

variable [Fintype A] [Nonempty A] (M : Model S A)

/-- Adding B to each reward lets us use the library's nonnegative return
theorems. For signed rewards the supremum of finite truncations could give
the wrong answer, so we use their limit instead. -/
private def raised (B : ℝ) : Model S A :=
  { M with reward := fun s a => M.reward s a + B }

omit [Fintype A] [Nonempty A] in
private theorem raised_q (B c : ℝ) (v : S → ℝ) (s : S) (a : A) :
    (raised M B).q (fun t => v t + c) s a = M.q v s a + (B + M.discount * c) := by
  simp only [Model.q, raised, mul_add, sum_add_distrib, ← sum_mul, M.stochastic, one_mul]
  ring

omit [Nonempty A] in
private theorem raised_truncated {B c : ℝ} (hc : B + M.discount * c = c)
    (π : Policy S A) (n : ℕ) (h : List (S × A)) (s : S) :
    (raised M B).truncated π n h s = M.truncated π n h s + (c - M.discount ^ n * c) := by
  induction n generalizing h s with
  | zero => simp [Model.truncated]
  | succ n ih =>
    rw [Model.truncated, Model.truncated]
    have ha (a : A) :
        (raised M B).q ((raised M B).truncated π n ((s,a)::h)) s a =
          M.q (M.truncated π n ((s,a)::h)) s a + (c - M.discount ^ (n+1) * c) := by
      rw [funext (ih ((s,a)::h)), raised_q, pow_succ']
      linarith only [hc]
    simp only [ha, mul_add, sum_add_distrib, ← sum_mul, π.total, one_mul]

/-- 3.2. With signed rewards the Bellman fixed point is still the pointwise
supremum of the limits of expected discounted returns. -/
theorem signed_optimum {B : ℝ} (hr : ∀ s a, |M.reward s a| ≤ B) :
    ∃ V : Policy S A → S → ℝ,
      (∀ π s, Tendsto (fun n => M.truncated π n [] s) atTop (𝓝 (V π s))) ∧
      ∀ s, (⨆ π, V π s) = M.star s := by
  let c := B / (1 - M.discount)
  have hc : B + M.discount * c = c := by
    have he : c * (1 - M.discount) = B :=
      div_mul_cancel₀ B (sub_pos.mpr M.discount_lt_one).ne'
    linarith only [he]
  let N := raised M B
  have lo : ∀ s a, 0 ≤ N.reward s a := by
    intro s a
    change 0 ≤ M.reward s a + B
    linarith only [(abs_le.mp (hr s a)).1]
  let f := fun t => M.star t + c
  have hf : f = N.star := by
    apply N.contracting.fixedPoint_unique
    funext s
    have he (a : A) : N.q f s a = M.q M.star s a + c :=
      (raised_q M B c M.star s a).trans (by rw [hc])
    apply le_antisymm
    · change N.q f s (N.greedy f s) ≤ M.star s + c
      rw [he]
      exact add_le_add_left (M.star_feasible s _) _
    · refine le_trans ?_ (N.q_le_step f s (M.greedy M.star s))
      rw [he]
      exact (congrArg (· + c) (congrFun M.fixed s)).ge
  refine ⟨fun π s => N.value π s - c, ?_, ?_⟩
  · intro π s
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
      M.discount_lt_one).mul_const c
    rw [zero_mul] at ht
    have hh := (N.truncated_tendsto lo π s).sub ((tendsto_const_nhds (x := c)).sub ht)
    rw [sub_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    exact sub_eq_of_eq_add (raised_truncated M hc π n [] s)
  · intro s
    let π := stationary (N.greedy N.star)
    have : Nonempty (Policy S A) := ⟨π⟩
    have ub (τ : Policy S A) : N.value τ s - c ≤ M.star s := by
      rw [sub_le_iff_le_add]
      exact (N.value_le lo τ s).trans_eq (congrFun hf.symm s)
    refine le_antisymm (ciSup_le ub) (le_ciSup_of_le ?_ π ?_)
    ·
      refine ⟨M.star s, ?_⟩
      rintro _ ⟨τ,rfl⟩
      exact ub τ
    · have he : N.value π = N.star :=
        N.greedy_value lo (N.greedy N.star) (congrFun N.fixed)
      change M.star s ≤ N.value π s - c
      rw [he, ← hf]
      exact (add_sub_cancel_right (M.star s) c).ge

/-- 3.2. The bound from zero uses the absolute size of the one-step reward. -/
theorem signed_iteration {B : ℝ} (hB : 0 ≤ B) (hr : ∀ s a, |M.reward s a| ≤ B)
    (n : ℕ) :
    ‖M.star - M.step^[n+1] 0‖ ≤ M.discount * ‖M.star - M.step^[n] 0‖ ∧
    ‖M.star - M.step^[n] 0‖ ≤ B * M.discount ^ n / (1 - M.discount) := by
  constructor
  · have h := M.step_contraction M.star (M.step^[n] 0)
    rwa [M.fixed, ← Function.iterate_succ_apply' M.step n 0] at h
  · have hb : ‖M.step 0‖ ≤ B := by
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro s
      simpa [Real.norm_eq_abs, Model.step, Model.q] using hr s (M.greedy 0 s)
    have h := M.iterate_bound 0 n
    rw [sub_zero] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (pow_nonneg M.discount_nonneg n))
      (sub_nonneg.mpr M.discount_lt_one.le))

/-- 3.3. Any choice in the argmax is optimal, even against history-dependent
randomized policies. As in the chapter, rewards are nonnegative. -/
theorem greedy (lo : ∀ s a, 0 ≤ M.reward s a) (d : S → A)
    (hd : ∀ s a, M.q M.star s a ≤ M.q M.star s (d s)) : M.Optimal (stationary d) := by
  apply (M.stationary_optimal lo).2 _ |>.mpr
  apply M.greedy_value lo
  intro s
  exact le_antisymm (M.star_feasible s _) ((congrFun M.fixed s).ge.trans (hd s _))

/-- 3.5. The initial vector need only be a subsolution. -/
theorem increasing {v : S → ℝ} (h : v ≤ M.step v) (n : ℕ) :
    M.step^[n] v ≤ M.step^[n+1] v ∧ M.step^[n] v ≤ M.star := by
  obtain ⟨_, h₁, h₂⟩ := M.increasing h n
  exact ⟨h₁, h₁.trans h₂⟩

end ControlSolutions.MDP
