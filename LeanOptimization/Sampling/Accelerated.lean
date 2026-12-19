module

public import LeanOptimization.Sampling.Transfer
public import LeanOptimization.Acceleration.Fast

/-!
# Accelerated finite sums

A fresh uniform component is shared by both evaluations in the control
variate. The recurrence determines predictability of the query and dual
point. The only external timing assumption concerns the choice of anchor.
-/

@[expose] public section

namespace LeanOptimization.Sampling

open Finset VarianceReduction Acceleration

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℕ} {g : ι → E → E} {grad : E → E}
    {x y z c d : (Fin T → ι) → ℕ → E} {L : ℝ} {u y₀ z₀ : E} {f : E → ℝ}

/-- An accelerated run with fixed initialization and predictable anchors. -/
structure ControlRun (g : ι → E → E) (grad : E → E) (L : ℝ) (y₀ z₀ : E)
    (x y z c d : (Fin T → ι) → ℕ → E) : Prop where
  trajectory : ∀ w, IsFastRun L T (x w) (y w) (z w) (d w)
  init : ∀ w, y w 0 = y₀ ∧ z w 0 = z₀
  anchor : Predictable c
  direction : ∀ w, ∀ j : Fin T, d w j = estimate g grad (c w j) (x w j) (w j)

omit [Fintype ι] [Nonempty ι] in
theorem ControlRun.predictable (r : ControlRun g grad L y₀ z₀ x y z c d) :
    Predictable x ∧ Predictable z := by
  have same (t : ℕ) (ht : t ≤ T) (w v : Fin T → ι)
      (h : ∀ j : Fin T, j.val < t → w j = v j) : y w t = y v t ∧ z w t = z v t := by
    induction t with
    | zero => exact ⟨(r.init w).1.trans (r.init v).1.symm, (r.init w).2.trans (r.init v).2.symm⟩
    | succ t ih =>
      have eq := fun j (hj : Fin.val j < t) => h j (Nat.lt_succ_of_lt hj)
      have e := ih (Nat.le_of_succ_le ht) eq
      have q : x w t = x v t := by
        rw [(r.trajectory w).query t ht, (r.trajectory v).query t ht, e.1, e.2]
      have a := r.anchor t ht w v eq
      have p : d w t = d v t := by
        rw [r.direction w ⟨t, ht⟩, r.direction v ⟨t, ht⟩]
        rw [h ⟨t, ht⟩ (Nat.lt_succ_self _)]
        simp only [a, q]
      rw [(r.trajectory w).primal t ht, (r.trajectory v).primal t ht,
        (r.trajectory w).dual t ht, (r.trajectory v).dual t ht, q, p, e.2]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, fun t ht w v h => (same t ht.le w v h).2⟩
  intro t ht w v h
  have e := same t ht.le w v h
  rw [(r.trajectory w).query t ht, (r.trajectory v).query t ht, e.1, e.2]

/-- Exact residual penalty for a last iterate. The bound becomes the
noiseless one when component differences coincide, even with large
individual component gradients at the optimum. -/
theorem ControlRun.gap (r : ControlRun g grad L y₀ z₀ x y z c d)
    (hg : IsMean Set.univ g grad) (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    (hc : ∀ a b, f a + inner ℝ (grad a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (grad a) (b - a) + L / 4 * ‖b - a‖ ^ 2) :
    ((T : ℝ) + 1) ^ 2 * (avg (fun w => f (y w T)) - f u) ≤
      2 * L * ‖z₀ - u‖ ^ 2 + ∑ t ∈ range T,
        ((t : ℝ) + 2) ^ 2 / L * avg (fun w => residual g grad (c w t) (x w t)) := by
  obtain ⟨hx, hz⟩ := r.predictable
  have bound := transfer hg hx r.anchor hz r.direction u
    (F := fun w => ((T : ℝ) + 1) ^ 2 * (f (y w T) - f u))
    (B := 2 * L * ‖z₀ - u‖ ^ 2)
    (a := fun t => 2 * ((t : ℝ) + 2)) (b := fun t => ((t : ℝ) + 2) ^ 2 / L)
    (fun w => by
      have hw := (r.trajectory w).inexact hL hT hm hc hs
      rw [(r.init w).2] at hw
      exact hw)
  rwa [avg_mul, avg_sub, avg_const] at bound

omit [Fintype ι] [Nonempty ι] in
/-- A predictable anchor rule defines a run on the entire sampling tree. -/
theorem exists_control (g : ι → E → E) (grad : E → E) (L : ℝ) (y₀ z₀ : E)
    (hc : Predictable c) :
    ∃ x y z d, ControlRun g grad L y₀ z₀ x y z c d := by
  let oracle := fun (w : Fin T → ι) (t : ℕ) (a : E) =>
    if ht : t < T then estimate g grad (c w t) a (w ⟨t, ht⟩) else 0
  choose x y z h using fun w => exists_fast L y₀ z₀ (oracle w)
  refine ⟨x, y, z, fun w t => oracle w t (x w t), fun w => (h w).2.2 T,
    fun w => ⟨(h w).1, (h w).2.1⟩, hc, ?_⟩
  exact fun w j => by simp [oracle, j.isLt]

/-- A bound on the cumulative weighted residual yields a final-point rate.
A uniform bound in T on this budget is a sufficient condition for acceleration. -/
theorem ControlRun.budget (r : ControlRun g grad L y₀ z₀ x y z c d)
    (hg : IsMean Set.univ g grad) (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    (hc : ∀ a b, f a + inner ℝ (grad a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (grad a) (b - a) + L / 4 * ‖b - a‖ ^ 2)
    {V : ℝ} (hv : ∑ t ∈ range T,
        ((t : ℝ) + 2) ^ 2 * avg (fun w => residual g grad (c w t) (x w t)) ≤ V) :
    avg (fun w => f (y w T)) - f u ≤ (2 * L * ‖z₀ - u‖ ^ 2 + V / L) / ((T : ℝ) + 1) ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (r.gap hg hL hT hm hc hs).trans (add_le_add le_rfl ?_)
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right hv hL.le

/-- Constant component offsets can have arbitrarily large norms. A single
anchor suffices for the accelerated deterministic rate in this case. -/
theorem ControlRun.offsets (r : ControlRun g grad L y₀ z₀ x y z c d)
    (hg : IsMean Set.univ g grad) (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    (hc : ∀ a b, f a + inner ℝ (grad a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (grad a) (b - a) + L / 4 * ‖b - a‖ ^ 2)
    (h : ∀ i a b, g i b - g i a = grad b - grad a) :
    avg (fun w => f (y w T)) - f u ≤ 2 * L * ‖z₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2 := by
  simpa using r.budget hg hL hT hm hc hs (V := 0) (by simp [residual_zero hg h])

end LeanOptimization.Sampling
