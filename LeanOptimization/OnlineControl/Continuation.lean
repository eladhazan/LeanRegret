module

public import LeanOptimization.OnlineControl.Bellman

/-!
# Choosing a continuation at the first successor state

Hazan and Singh, *Introduction to Online Control*, Theorem 3.8.
A different history-dependent policy can be selected for each successor.
The one-step loss in value is at most the discount times the approximation
error, before taking a supremum over policies.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Bellman

open Finset Filter
open scoped Topology

noncomputable section

variable {S A : Type*} [Fintype A]

/-- The starting state of a history, stored most recent pair first. -/
def startState : List (S × A) → S → S
  | [], s => s
  | (t,_) :: h, _ => startState h t

/-- Play a, then run the selected policy on the history *after* that action.
The selection is made once, at the first successor state. -/
def prepend (a : A) (π : S → Policy S A) : Policy S A := by
  classical
  let rule (h : List (S × A)) (s : S) :=
    if h = [] then stationary (fun _ => a) else π (startState h.dropLast s)
  exact ⟨fun h s => (rule h s).law h.dropLast s,
    fun h s => (rule h s).nonneg h.dropLast s, fun h s => (rule h s).total h.dropLast s⟩

/-- Resume a policy after observing the first state and action. -/
private def after (π : Policy S A) (s : S) (a : A) : Policy S A :=
  ⟨fun h => π.law (h ++ [(s,a)]), fun h => π.nonneg (h ++ [(s,a)]),
    fun h => π.total (h ++ [(s,a)])⟩

namespace Model

variable [Fintype S] (M : Model S A)

private theorem truncated_after (a : A) (π : S → Policy S A) (s : S) (n : ℕ)
    (h : List (S × A)) (t : S) :
    M.truncated (prepend a π) n (h ++ [(s,a)]) t =
      M.truncated (π (startState h t)) n h t := by
  induction n generalizing h t with
  | zero => rfl
  | succ n ih =>
    rw [truncated, truncated]
    apply sum_congr rfl
    intro b _
    have same : M.truncated (prepend a π) n ((t,b) :: (h ++ [(s,a)])) =
        M.truncated (π (startState h t)) n ((t,b) :: h) :=
      funext fun u => ih ((t,b) :: h) u
    rw [same]
    simp [prepend]

theorem truncated_prepend (a : A) (π : S → Policy S A) (s : S) (n : ℕ) :
    M.truncated (prepend a π) (n+1) [] s =
      M.q (fun t => M.truncated (π t) n [] t) s a := by
  classical
  rw [truncated, sum_eq_single a]
  · have same : M.truncated (prepend a π) n [(s,a)] =
        fun t => M.truncated (π t) n [] t :=
      funext fun t => M.truncated_after a π s n [] t
    rw [same]
    simp [prepend, stationary]
  · intro b _ hb
    simp [prepend, stationary, hb]
  · simp

private theorem truncated_resume (π : Policy S A) (s : S) (a : A) (n : ℕ)
    (h : List (S × A)) :
    M.truncated π n (h ++ [(s,a)]) = M.truncated (after π s a) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [truncated]
    apply sum_congr rfl
    intro b _
    rw [← ih]
    rfl

variable [Nonempty A]

theorem value_prepend (lo : ∀ s a, 0 ≤ M.reward s a)
    (a : A) (π : S → Policy S A) (s : S) :
    M.value (prepend a π) s = M.q (fun t => M.value (π t) t) s a := by
  have lim := (M.truncated_tendsto lo (prepend a π) s).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, truncated_prepend] at lim
  exact tendsto_nhds_unique lim (tendsto_const_nhds.add
    ((tendsto_finsetSum univ fun t _ => (M.truncated_tendsto lo (π t) t).const_mul
      (M.p s a t)).const_mul M.discount))

/-- Following ε-optimal continuation policies costs at most γε. -/
theorem continuation_gap (lo : ∀ s a, 0 ≤ M.reward s a)
    (a : A) (π : S → Policy S A) (s : S) {v : S → ℝ} {ε : ℝ}
    (near : ∀ t, v t - ε ≤ M.value (π t) t) :
    M.q v s a - M.discount * ε ≤ M.value (prepend a π) s := by
  rw [M.value_prepend lo]
  refine le_trans ?_ (M.q_mono (v := fun t => v t - ε) near s a)
  simp only [q, mul_sub, sum_sub_distrib, ← sum_mul, M.stochastic, one_mul,
    add_sub_assoc, le_refl]

private theorem value_le_sup (lo : ∀ s a, 0 ≤ M.reward s a) (π : Policy S A) (s : S) :
    M.value π s ≤ ⨆ τ : Policy S A, M.value τ s := by
  apply le_ciSup _ π
  refine ⟨M.star s, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact M.value_le lo τ s

/-- The reverse Bellman inequality uses the supremum itself. No maximizing
continuation is assumed to exist. -/
theorem bellman_reverse (lo : ∀ s a, 0 ≤ M.reward s a) (s : S) :
    M.step (fun t => ⨆ π : Policy S A, M.value π t) s ≤ ⨆ π : Policy S A, M.value π s := by
  let v := fun t => ⨆ π : Policy S A, M.value π t
  let a := M.greedy v s
  have : Nonempty (Policy S A) := ⟨stationary fun _ => a⟩
  change M.q v s a ≤ v s
  by_contra! bad
  let ε := M.q v s a - v s
  have pos : 0 < ε := sub_pos.mpr bad
  have ex (t : S) : ∃ π : Policy S A, v t - ε < M.value π t :=
    exists_lt_of_lt_ciSup (sub_lt_self (v t) pos)
  choose π near using ex
  have gap := M.continuation_gap lo a π s (v := v) (ε := ε) fun t => (near t).le
  have upper : M.value (prepend a π) s ≤ v s := M.value_le_sup lo _ s
  have strict : M.discount * ε < ε := mul_lt_of_lt_one_left pos M.discount_lt_one
  change M.discount * ε < M.q v s a - v s at strict
  linarith only [gap, upper, strict]

/-- The Bellman equation for the pointwise supremum. For the upper bound,
condition any history-dependent policy on its first state and action. -/
theorem bellman_equation (lo : ∀ s a, 0 ≤ M.reward s a) (s : S) :
    (⨆ π : Policy S A, M.value π s) = M.step (fun t => ⨆ π : Policy S A, M.value π t) s := by
  let v := fun t => ⨆ π : Policy S A, M.value π t
  have : Nonempty (Policy S A) := ⟨stationary (M.greedy v)⟩
  refine le_antisymm (ciSup_le fun π => ?_) (M.bellman_reverse lo s)
  apply le_of_tendsto ((M.truncated_tendsto lo π s).comp (tendsto_add_atTop_nat 1))
  apply Eventually.of_forall
  intro n
  change M.truncated π (n+1) [] s ≤ M.step v s
  rw [truncated]
  calc
    _ ≤ ∑ a, π.law [] s a * M.step v s := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (π.nonneg [] s a)
      refine le_trans (M.q_mono ?_ s a) (M.q_le_step v s a)
      intro t
      refine le_trans ?_ (M.value_le_sup lo (after π s a) t)
      rw [show M.truncated π n [(s,a)] = _ from M.truncated_resume π s a n []]
      exact (M.truncated_mono lo (after π s a) [] t).ge_of_tendsto
        (M.truncated_tendsto lo _ t) n
    _ = _ := by rw [← sum_mul, π.total, one_mul]

end Model

end

end LeanOptimization.OnlineControl.Bellman
