module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Exact prediction via Cayley–Hamilton

Hazan and Singh, *Introduction to Online Control*, Theorem 9.5 and Corollary 9.6.
For a window starting at t, predict at t+d using samples t through t+d−1.
The indices here are chronological, so index j is lag d−j in the book.

A monic annihilating polynomial of degree d suffices. Multiplying the
characteristic polynomial by a power of X allows any longer memory.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Cayley

open Finset Polynomial

variable {S U Y : Type*} [AddCommGroup S] [Module ℝ S]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]
  {A : Module.End ℝ S} {B : U →ₗ[ℝ] S} {x : ℕ → S} {u : ℕ → U}

/-- Contribution of the input at offset j to the state at offset k. -/
noncomputable def impulse (A : Module.End ℝ S) (B : U →ₗ[ℝ] S)
    (k j : ℕ) : U →ₗ[ℝ] S :=
  if j < k then (A ^ (k-1-j)).comp B else 0

/-- Expand over a fixed window, assigning zero to all future inputs. -/
theorem window (dyn : ∀ t, x (t+1) = A (x t) + B (u t))
    (t d k : ℕ) (hk : k ≤ d) :
    x (t+k) = (A ^ k) (x t) + ∑ j ∈ range d, impulse A B k j (u (t+j)) := by
  have expand (m : ℕ) : x (t+m) = (A ^ m) (x t) +
      ∑ j ∈ range m, (A ^ (m-1-j)) (B (u (t+j))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, dyn, ih, map_add, map_sum, sum_range_succ, pow_succ' A,
        Module.End.mul_apply, add_assoc]
      simp only [Nat.add_sub_cancel, tsub_self, pow_zero, Module.End.one_apply]
      congr 2
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [show m - j = m - 1 - j + 1 by omega, pow_succ' A, Module.End.mul_apply]
  rw [expand k]
  congr 1
  refine Eq.trans ?_ (sum_subset (range_mono hk) (f := fun j => impulse A B k j (u (t+j))) ?_)
  · apply sum_congr rfl
    intro j hj
    simp [impulse, mem_range.mp hj]
  · intro j _ hj
    simp [impulse, mt mem_range.mpr hj]

/-- Past-output coefficient at offset k is minus the k-th polynomial
coefficient times the identity. -/
noncomputable def outputWeight (Y : Type*) [AddCommGroup Y] [Module ℝ Y]
    (p : ℝ[X]) (k : ℕ) : Y →ₗ[ℝ] Y :=
  -(p.coeff k) • LinearMap.id

/-- Weight on the input at offset j, written as a sum of impulse responses.
The summands with k ≤ j vanish. -/
noncomputable def inputWeight (A : Module.End ℝ S) (B : U →ₗ[ℝ] S) (C : S →ₗ[ℝ] Y)
    (p : ℝ[X]) (d j : ℕ) : U →ₗ[ℝ] Y :=
  C.comp (impulse A B d j + ∑ k ∈ range d, p.coeff k • impulse A B k j)

/-- A monic annihilating polynomial eliminates the unknown initial state. -/
theorem predict (dyn : ∀ t, x (t+1) = A (x t) + B (u t))
    (C : S →ₗ[ℝ] Y) {p : ℝ[X]} (hm : p.Monic) (ha : aeval A p = 0)
    {d : ℕ} (hd : p.natDegree = d) (t : ℕ) :
    C (x (t+d)) =
      (∑ k ∈ range d, outputWeight Y p k (C (x (t+k)))) +
      ∑ j ∈ range d, inputWeight A B C p d j (u (t+j)) := by
  have top : p.coeff d = 1 := hd ▸ hm.coeff_natDegree
  rw [aeval_eq_sum_range, hd, sum_range_succ, top, one_smul] at ha
  have eq := congrArg (fun f : Module.End ℝ S => f (x t)) ha
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply] at eq
  have forced (k : ℕ) (hk : k ∈ range d) :
      p.coeff k • (A ^ k) (x t) =
        p.coeff k • x (t+k) - ∑ j ∈ range d, p.coeff k • impulse A B k j (u (t+j)) := by
    rw [window dyn t d k (mem_range.mp hk).le, smul_add, smul_sum, add_sub_cancel_right]
  rw [sum_congr rfl forced, sum_sub_distrib, sum_comm (s := range d) (t := range d)] at eq
  have lead := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)
  rw [window dyn t d d le_rfl, lead]
  simp only [outputWeight, inputWeight, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.id_apply, LinearMap.neg_apply,
    map_add, map_sum, map_sub,
    map_neg, map_smul, neg_smul, sum_neg_distrib, sum_add_distrib]
  abel

variable [FiniteDimensional ℝ S]

/-- Theorem 9.5 with d measured as the dimension of the hidden state. -/
theorem cayley_hamilton (dyn : ∀ t, x (t+1) = A (x t) + B (u t))
    (C : S →ₗ[ℝ] Y) (t : ℕ) :
    let d := Module.finrank ℝ S
    C (x (t+d)) =
      (∑ k ∈ range d, outputWeight Y A.charpoly k (C (x (t+k)))) +
      ∑ j ∈ range d, inputWeight A B C A.charpoly d j (u (t+j)) :=
  predict dyn C A.charpoly_monic A.aeval_self_charpoly A.charpoly_natDegree t

/-- Multiply by a suitable power of X when only an upper bound on the
hidden dimension is known. -/
theorem annihilator (A : Module.End ℝ S) {m : ℕ} (h : Module.finrank ℝ S ≤ m) :
    ∃ p : ℝ[X], p.Monic ∧ aeval A p = 0 ∧ p.natDegree = m := by
  let n := m - Module.finrank ℝ S
  refine ⟨A.charpoly * X ^ n, A.charpoly_monic.mul (monic_X_pow _), ?_, ?_⟩
  · rw [map_mul, A.aeval_self_charpoly, zero_mul]
  · rw [natDegree_mul A.charpoly_monic.ne_zero (monic_X_pow _).ne_zero,
      A.charpoly_natDegree, natDegree_X_pow]
    exact Nat.add_sub_of_le h

/-- Corollary 9.6. A single budget and a single pair of linear filters
work on every realizable trajectory of the given system. -/
theorem finite_predictor {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : Module.End ℝ S) (B : V →ₗ[ℝ] S) (C : S →ₗ[ℝ] W)
    {m : ℕ} (h : Module.finrank ℝ S ≤ m) :
    ∃ (κ : ℝ) (P : ℕ → W →L[ℝ] W) (Q : ℕ → V →L[ℝ] W),
      (∑ k ∈ range m, ‖P k‖) + (∑ j ∈ range m, ‖Q j‖) ≤ κ ∧
      ∀ (z : ℕ → S) (v : ℕ → V), (∀ t, z (t+1) = A (z t) + B (v t)) →
      ∀ t, C (z (t+m)) = (∑ k ∈ range m, P k (C (z (t+k)))) +
        ∑ j ∈ range m, Q j (v (t+j)) := by
  obtain ⟨p, hm, ha, hd⟩ := annihilator A h
  let P := fun k => LinearMap.toContinuousLinearMap (outputWeight W p k)
  let Q := fun j => LinearMap.toContinuousLinearMap (inputWeight A B C p m j)
  exact ⟨_, P, Q, le_rfl, fun _ _ dyn t => predict dyn C hm ha hd t⟩

end LeanOptimization.OnlineControl.Cayley
