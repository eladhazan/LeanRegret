module

public import LeanOptimization.OnlineControl.RiccatiIteration
public import LeanOptimization.OnlineControl.RiccatiLimit
public import LeanOptimization.OnlineControl.StableCost

/-!
# The deterministic infinite-horizon regulator

The zero-terminal-cost values approach a quadratic fixed point from below.
The stationary policy attains it. The comparison includes arbitrary input
sequences, and is formulated in terms of partial sums so even a trajectory
with infinite cost is covered.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Quadratic
open Finset Filter Topology

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ X]
  {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {Q S : Form X} {R : Form U}
  {K : X →ₗ[ℝ] U}

/-- Zero terminal conditions, the passage to the limit, and the resulting feedback. -/
structure Regulator (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : Form X) (R : Form U)
    (S : Form X) (K : X →ₗ[ℝ] U) : Prop where
  state : PD Q
  control : PD R
  psd : PSD S
  gain : Stationary A B S R K
  fixed : S = step A B Q S R K
  limit : ∃ P G, Iterates A B Q R P G ∧ P 0 = 0 ∧
    ∀ x, Tendsto (fun n => P n x x) atTop (𝓝 (S x x))

theorem regulator_exists [FiniteDimensional ℝ U]
    (st : Stabilization.Stabilizable A B) (hq : PD Q) (hr : PD R) :
    ∃ S K, Regulator A B Q R S K := by
  obtain ⟨P,G,h0,seq⟩ := riccati A B hq.psd hr
  have p : Iterates A B Q R P G := seq
  have bound (s : X) : BddAbove (Set.range fun n => P n s s) := by
    obtain ⟨x,u,hx,dyn,h⟩ := stabilizable_cost st Q R s
    subst s
    refine ⟨∑' t, (Q (x t) (x t) + R (u t) (u t)), ?_⟩
    rintro _ ⟨n,rfl⟩
    exact p.total_lower hq.psd hr.psd h0 x u dyn h n
  obtain ⟨S,hS,conv⟩ := form_limit (fun n => (seq n).1) (p.monotone hr.psd h0) bound
  obtain ⟨K,hK,fix⟩ := riccati_limit hS hr seq conv
  exact ⟨S,K,hq,hr,hS,hK,fix,P,G,p,h0,fun x => conv x x⟩

namespace Regulator

variable (h : Regulator A B Q R S K)
include h

omit [FiniteDimensional ℝ X] in
theorem bellman_value (x : X) :
    IsLeast (Set.range (fun u => Q x x + R u u + S (A x + B u) (A x + B u))) (S x x) := by
  refine ⟨⟨K x, ?_⟩, ?_⟩
  · exact congrArg (fun D : Form X => D x x) h.fixed.symm
  · rintro _ ⟨u,rfl⟩
    exact (congrArg (fun D : Form X => D x x) h.fixed).le.trans
      (step_minimum Q h.psd h.control.psd h.gain x u)

omit [FiniteDimensional ℝ X] in
/-- The value is below every common upper bound on the competitor's partial sums. -/
theorem lower_bound (x : ℕ → X) (u : ℕ → U)
    (dyn : ∀ t, x (t+1) = A (x t) + B (u t)) {c : ℝ}
    (bound : ∀ n, (∑ t ∈ range n, (Q (x t) (x t) + R (u t) (u t))) ≤ c) :
    S (x 0) (x 0) ≤ c := by
  obtain ⟨P,G,p,init,conv⟩ := h.limit
  exact le_of_tendsto (conv (x 0)) (Eventually.of_forall fun n =>
    (p.zero_lower h.control.psd init x u dyn n).trans (bound n))

omit [FiniteDimensional ℝ X] in
theorem attains (x : ℕ → X) (dyn : ∀ t, x (t+1) = A (x t) + B (K (x t))) :
    HasSum (fun t => Q (x t) (x t) + R (K (x t)) (K (x t))) (S (x 0) (x 0)) := by
  obtain ⟨P,G,p,init,conv⟩ := h.limit
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun t => add_nonneg (h.state.psd.2 (x t)) (h.control.psd.2 (K (x t)))) _).mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (conv (x 0)) tendsto_const_nhds
    (p.zero_lower h.control.psd init x (fun t => K (x t)) dyn) ?_
  intro n
  exact (le_add_of_nonneg_right (h.psd.2 (x n))).trans_eq (closed_cost h.fixed x dyn n)

theorem stable : Stabilization.PowerStable (A + B.comp K) := by
  intro s
  let x := fun n : ℕ => ((A + B.comp K) ^ n) s
  have dyn (t : ℕ) : x (t+1) = A (x t) + B (K (x t)) := by
    simp only [x, pow_succ', Module.End.mul_apply]
    rfl
  exact tendsto_zero_of_cost h.state h.control.psd (h.attains x dyn).summable

/-- The cost of a stationary run including any fixed terminal quadratic converges
to the same value. This gives the upper bound for both the SDP and the iteration. -/
theorem terminal_limit (s : X) (D : Form X) :
    ∃ x : ℕ → X, x 0 = s ∧ (∀ t, x (t+1) = A (x t) + B (K (x t))) ∧
      Tendsto (fun n => (∑ t ∈ range n, (Q (x t) (x t) + R (K (x t)) (K (x t)))) +
        D (x n) (x n)) atTop (𝓝 (S s s)) := by
  let x := fun n : ℕ => ((A + B.comp K) ^ n) s
  have hx : x 0 = s := by simp [x]
  have dyn (t : ℕ) : x (t+1) = A (x t) + B (K (x t)) := by
    simp only [x, pow_succ', Module.End.mul_apply]
    rfl
  refine ⟨x,hx,dyn,?_⟩
  have last : Tendsto (fun n => D (x n) (x n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, x] using (form_continuous D).continuousAt.tendsto.comp (h.stable s)
  have run := (h.attains x dyn).tendsto_sum_nat
  rw [hx] at run
  simpa only [add_zero] using run.add last

omit [FiniteDimensional ℝ X] in
theorem feasible : BlockFeasible A B Q R S :=
  fun x u => (h.bellman_value x).2 ⟨u,rfl⟩

theorem greatest {D : Form X} (d : BlockFeasible A B Q R D) (s : X) :
    D s s ≤ S s s := by
  obtain ⟨x,hx,dyn,lim⟩ := h.terminal_limit s D
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n => by
    simpa only [hx] using d.telescope x (fun t => K (x t)) dyn n

theorem trace_maximum {ι : Type*} [Fintype ι] (e : ι → X)
    {D : Form X} (d : BlockFeasible A B Q R D) :
    (∑ i, D (e i) (e i)) ≤ ∑ i, S (e i) (e i) :=
  sum_le_sum fun i _ => h.greatest d (e i)

/-- Riccati iteration from any positive semidefinite initial form. -/
theorem iterate {V : ℕ → Form X} {J : ℕ → X →ₗ[ℝ] U} (v : Iterates A B Q R V J) (s : X) :
    Tendsto (fun n => V n s s) atTop (𝓝 (S s s)) := by
  obtain ⟨P,G,p,init,conv⟩ := h.limit
  obtain ⟨x,hx,dyn,lim⟩ := h.terminal_limit s (V 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (conv s) lim
  · exact fun n => p.compare v h.control.psd (fun y => by rw [init]; exact (v 0).1.2 y) n s
  · intro n
    simpa only [hx] using v.lower h.control.psd x (fun t => K (x t)) dyn n

end Regulator

/-- One stationary linear policy minimizes the total cost simultaneously
from every initial state. Power stability follows from strict state costs. -/
theorem infinite_lqr [FiniteDimensional ℝ U] (st : Stabilization.Stabilizable A B)
    (hq : PD Q) (hr : PD R) :
    ∃ (S : Form X) (K : X →ₗ[ℝ] U), Regulator A B Q R S K ∧
      Stabilization.PowerStable (A + B.comp K) ∧
      (∀ x : ℕ → X, (∀ t, x (t+1) = A (x t) + B (K (x t))) →
        HasSum (fun t => Q (x t) (x t) + R (K (x t)) (K (x t))) (S (x 0) (x 0))) ∧
      (∀ (x : ℕ → X) (u : ℕ → U), (∀ t, x (t+1) = A (x t) + B (u t)) →
        ∀ c, (∀ n, (∑ t ∈ range n, (Q (x t) (x t) + R (u t) (u t))) ≤ c) → S (x 0) (x 0) ≤ c) := by
  obtain ⟨S,K,h⟩ := regulator_exists st hq hr
  exact ⟨S,K,h,h.stable,h.attains,fun x u dyn _ bound => h.lower_bound x u dyn bound⟩

end LeanOptimization.OnlineControl.Quadratic
