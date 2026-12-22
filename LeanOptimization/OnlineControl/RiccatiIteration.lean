module

public import LeanOptimization.OnlineControl.Quadratic

/-!
# Comparing deterministic finite-horizon regulators

One completion of the square proves monotonicity, the finite-horizon
lower bound for every trajectory and the block inequality used in the SDP.
All sequences of forms here are indexed by the number of stages remaining.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Quadratic

open Finset Filter Topology

variable {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {Q S : Form X} {R : Form U}
  {P V : ℕ → Form X} {G J : ℕ → X →ₗ[ℝ] U} {K : X →ₗ[ℝ] U}

/-- The Riccati recursion, including a possibly nonzero terminal cost. -/
def Iterates (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : Form X) (R : Form U)
    (P : ℕ → Form X) (G : ℕ → X →ₗ[ℝ] U) : Prop :=
  ∀ n, PSD (P n) ∧ Stationary A B (P n) R (G n) ∧ P (n+1) = step A B Q (P n) R (G n)

theorem step_minimum (Q : Form X) (hs : PSD S) (hr : PSD R) (hk : Stationary A B S R K)
    (x : X) (u : U) :
    step A B Q S R K x x ≤ Q x x + R u u + S (A x + B u) (A x + B u) := by
  rw [complete Q hs hr hk]
  exact le_trans (le_add_of_nonneg_right (hr.2 _)) (le_add_of_nonneg_right (hs.2 _))

/-- The block matrix of the semidefinite program tested on the pair (x,u). -/
def BlockFeasible (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : Form X) (R : Form U)
    (S : Form X) : Prop :=
  ∀ x u, S x x ≤ Q x x + R u u + S (A x + B u) (A x + B u)

theorem block_iff_riccati (Q : Form X) (hs : PSD S) (hr : PSD R)
    (hk : Stationary A B S R K) :
    BlockFeasible A B Q R S ↔ ∀ x, S x x ≤ step A B Q S R K x x :=
  ⟨fun h x => h x (K x), fun h x u => (h x).trans (step_minimum Q hs hr hk x u)⟩

theorem Iterates.compare (p : Iterates A B Q R P G) (v : Iterates A B Q R V J)
    (hr : PSD R) (init : ∀ x, P 0 x x ≤ V 0 x x) (n : ℕ) (x : X) :
    P n x x ≤ V n x x := by
  induction n generalizing x with
  | zero => exact init x
  | succ n ih =>
    rw [(p n).2.2, (v n).2.2]
    exact (step_minimum Q (p n).1 hr (p n).2.1 x (J n x)).trans
      (add_le_add le_rfl (ih (A x + B (J n x))))

theorem Iterates.monotone (p : Iterates A B Q R P G) (hr : PSD R) (init : P 0 = 0)
    (x : X) : Monotone (fun n => P n x x) := by
  have tail : Iterates A B Q R (fun n => P (n+1)) (fun n => G (n+1)) := fun n => p (n+1)
  apply monotone_nat_of_le_succ
  exact fun n => p.compare tail hr (fun y => by rw [init]; exact (p 1).1.2 y) n x

/-- A policy need not be linear, stationary, or optimal for this inequality. -/
theorem Iterates.lower (p : Iterates A B Q R P G) (hr : PSD R) (x : ℕ → X)
    (u : ℕ → U) (dyn : ∀ t, x (t+1) = A (x t) + B (u t)) (n : ℕ) :
    P n (x 0) (x 0) ≤ (∑ t ∈ range n, (Q (x t) (x t) + R (u t) (u t))) +
      P 0 (x n) (x n) := by
  induction n generalizing x u with
  | zero => simp
  | succ n ih =>
    have tail := ih (fun t => x (t+1)) (fun t => u (t+1)) (fun t => dyn (t+1))
    rw [(p n).2.2, sum_range_succ']
    refine (step_minimum Q (p n).1 hr (p n).2.1 (x 0) (u 0)).trans ?_
    rw [← dyn 0]
    exact (add_le_add le_rfl tail).trans_eq (by simp only [add_assoc, add_comm, add_left_comm])

theorem Iterates.zero_lower (p : Iterates A B Q R P G) (hr : PSD R) (init : P 0 = 0)
    (x : ℕ → X) (u : ℕ → U) (dyn : ∀ t, x (t+1) = A (x t) + B (u t)) (n : ℕ) :
    P n (x 0) (x 0) ≤ ∑ t ∈ range n, (Q (x t) (x t) + R (u t) (u t)) := by
  simpa [init] using p.lower hr x u dyn n

/-- The finite-horizon lower bound applies to every trajectory of finite total cost. -/
theorem Iterates.total_lower (p : Iterates A B Q R P G) (hq : PSD Q) (hr : PSD R)
    (init : P 0 = 0) (x : ℕ → X) (u : ℕ → U)
    (dyn : ∀ t, x (t+1) = A (x t) + B (u t))
    (h : Summable (fun t => Q (x t) (x t) + R (u t) (u t))) (n : ℕ) :
    P n (x 0) (x 0) ≤ ∑' t, (Q (x t) (x t) + R (u t) (u t)) :=
  (p.zero_lower hr init x u dyn n).trans
    (h.sum_le_tsum _ fun t _ => add_nonneg (hq.2 (x t)) (hr.2 (u t)))

theorem BlockFeasible.telescope (f : BlockFeasible A B Q R S)
    (x : ℕ → X) (u : ℕ → U) (dyn : ∀ t, x (t+1) = A (x t) + B (u t)) (n : ℕ) :
    S (x 0) (x 0) ≤ (∑ t ∈ range n, (Q (x t) (x t) + R (u t) (u t))) + S (x n) (x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, dyn n]
    exact ih.trans (add_le_add le_rfl (f _ _))

/-- Equality for the closed-loop path of any fixed point. -/
theorem closed_cost (fix : S = step A B Q S R K) (x : ℕ → X)
    (dyn : ∀ t, x (t+1) = A (x t) + B (K (x t))) (n : ℕ) :
    (∑ t ∈ range n, (Q (x t) (x t) + R (K (x t)) (K (x t)))) + S (x n) (x n) =
      S (x 0) (x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, dyn n]
    exact (congrArg (_ + ·) (show step A B Q S R K (x n) (x n) = S (x n) (x n)
      from congrArg (fun W : Form X => W (x n) (x n)) fix.symm)).trans ih

end LeanOptimization.OnlineControl.Quadratic
