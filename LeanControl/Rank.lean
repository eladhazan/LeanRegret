module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Rank tests for discrete-time linear systems

Hazan and Singh, *Introduction to Online Control*, Theorems 4.5 and 10.2.
Control coordinates are stacked in reverse order for the Kalman matrix.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.KalmanRank
open Matrix Finset Module
noncomputable section

variable {X U Y : Type*} [Fintype X] [DecidableEq X]
variable (A : Matrix X X ℝ) (B : Matrix X U ℝ) (C : Matrix Y X ℝ)

/-- The stacked observations from times zero through n-1 with zero input. -/
def observability (n : ℕ) : Matrix (Fin n × Y) X ℝ :=
  Matrix.of fun ij k => (C * A ^ ij.1.val) ij.2 k

/-- The horizontal concatenation of B, AB, ..., A^(n-1) B. -/
def controllability (n : ℕ) : Matrix X (Fin n × U) ℝ :=
  Matrix.of fun k ij => (A ^ ij.1.val * B) k ij.2

theorem duality (n : ℕ) :
    (controllability A B n)ᵀ = observability Aᵀ Bᵀ n := by
  ext ij x
  change (A ^ ij.1.val * B) x ij.2 = (Bᵀ * Aᵀ ^ ij.1.val) ij.2 x
  rw [← transpose_pow, ← transpose_mul, transpose_apply]

/-- States indistinguishable from zero for n observations. -/
def silent (n : ℕ) : Submodule ℝ (X → ℝ) :=
  LinearMap.ker (observability A C n).mulVecLin

theorem silent_iff (n : ℕ) (x : X → ℝ) :
    x ∈ silent A C n ↔ ∀ k < n, (C * A ^ k) *ᵥ x = 0 := by
  rw [silent, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h k hk
    exact funext fun j => congrFun h (⟨k,hk⟩, j)
  · intro h
    exact funext fun ij => congrFun (h ij.1.val ij.1.isLt) ij.2

theorem silent_anti : Antitone (silent A C) := by
  intro m n h x hx
  rw [silent_iff] at hx ⊢
  exact fun k hk => hx k (lt_of_lt_of_le hk h)

/-- At most dim X strict decreases of the observation kernel are possible. -/
private theorem plateau :
    ∃ n ≤ Fintype.card X, silent A C n = silent A C (n+1) := by
  by_contra! h
  have drop (m : ℕ) (hm : m ≤ Fintype.card X + 1) :
      finrank ℝ (silent A C m) + m ≤ Fintype.card X := by
    induction m with
    | zero => simpa only [finrank_pi, Nat.add_zero] using (silent A C 0).finrank_le
    | succ m ih =>
      have p := ih (by omega)
      have e := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (silent_anti A C (Nat.le_succ m)) (h m (by omega)).symm)
      change finrank ℝ (silent A C (m+1)) < finrank ℝ (silent A C m) at e
      change finrank ℝ (silent A C (m+1)) + (m+1) ≤ Fintype.card X
      omega
  have impossible := drop _ le_rfl
  omega

/-- If all first dim X outputs vanish, every later output vanishes too.
One plateau suffices because its kernel is invariant under A. -/
theorem silent_forever {x : X → ℝ} (hx : x ∈ silent A C (Fintype.card X)) :
    ∀ k : ℕ, (C * A ^ k) *ᵥ x = 0 := by
  obtain ⟨n,hn,he⟩ := plateau A C
  have shift {z : X → ℝ} (hz : z ∈ silent A C n) : A *ᵥ z ∈ silent A C n := by
    rw [he, silent_iff] at hz
    rw [silent_iff]
    intro j hj
    rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
    exact hz _ (Nat.succ_lt_succ hj)
  have orbit (k : ℕ) : (A^k) *ᵥ x ∈ silent A C n := by
    induction k with
    | zero =>
      rw [pow_zero, one_mulVec]
      exact silent_anti A C hn hx
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact shift ih
  intro k
  have h := orbit k
  rw [he, silent_iff] at h
  simpa only [pow_zero, Matrix.mul_one, mulVec_mulVec] using h 0 (Nat.zero_lt_succ _)

/-- Full column rank is equivalent to a zero observation kernel. -/
theorem rank_iff (n : ℕ) :
    (observability A C n).rank = Fintype.card X ↔
      ∀ x, x ∈ silent A C n → x = 0 := by
  let L := (observability A C n).mulVecLin
  have dim := L.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  change finrank ℝ (LinearMap.range L) = Fintype.card X ↔ ∀ x, x ∈ L.ker → x = 0
  constructor
  · intro h x hx
    have hz : L.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [hz] at hx
    exact hx
  · intro h
    have hz : L.ker = ⊥ := eq_bot_iff.mpr (fun x hx => h x hx)
    have d := Submodule.finrank_eq_zero.mpr hz
    omega

variable [Fintype U]

/-- The state under a chronological input sequence. -/
def state (u : ℕ → U → ℝ) (x : X → ℝ) : ℕ → X → ℝ
  | 0 => x
  | n+1 => A *ᵥ state u x n + B *ᵥ u n

theorem difference (u : ℕ → U → ℝ) (x y : X → ℝ) (n : ℕ) :
    state A B u x n - state A B u y n = (A^n) *ᵥ (x-y) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state, state, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, ih, mulVec_mulVec, pow_succ']

/-- Observation equality is tested on trajectories with identical inputs. -/
def Observable : Prop :=
  ∀ (u : ℕ → U → ℝ) (x y : X → ℝ),
    (∀ k, C *ᵥ state A B u x k = C *ᵥ state A B u y k) → x = y

theorem equal_output (u : ℕ → U → ℝ) (x y : X → ℝ) (k : ℕ) :
    C *ᵥ state A B u x k = C *ᵥ state A B u y k ↔
      (C * A^k) *ᵥ (x-y) = 0 := by
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, difference, mulVec_mulVec]

/-- Theorem 10.2. The first dim X outputs suffice, even when inputs are nonzero. -/
theorem observable_iff :
    Observable A B C ↔ (observability A C (Fintype.card X)).rank = Fintype.card X := by
  rw [rank_iff]
  constructor
  · intro h x hx
    apply h 0 x 0
    intro k
    rw [equal_output, sub_zero]
    exact silent_forever A C hx k
  · intro h u x y he
    apply sub_eq_zero.mp
    apply h
    rw [silent_iff]
    exact fun k _ => (equal_output A B C u x y k).mp (he k)

/-- At time n the most recent input is stacked first. -/
def pack (n : ℕ) (u : ℕ → U → ℝ) (ij : Fin n × U) : ℝ :=
  u (n - (ij.1.val+1)) ij.2

omit [Fintype U] in
theorem pack_surjective (n : ℕ) : Function.Surjective (pack (U := U) n) := by
  intro z
  refine ⟨fun t j => if ht : t < n then z (⟨n-(t+1), by omega⟩, j) else 0, ?_⟩
  funext ij
  rcases ij with ⟨i,j⟩
  simp only [pack, dite_eq_left (show n - (i.val+1) < n by omega)]
  congr 3
  omega

theorem stacked (n : ℕ) (u : ℕ → U → ℝ) :
    controllability A B n *ᵥ pack n u =
      ∑ i : Fin n, (A^i.val * B) *ᵥ u (n - (i.val+1)) := by
  funext j
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, controllability,
    Matrix.of_apply, pack]

theorem stacked_step (n : ℕ) (u : ℕ → U → ℝ) :
    controllability A B (n+1) *ᵥ pack (n+1) u =
      A *ᵥ (controllability A B n *ᵥ pack n u) + B *ᵥ u n := by
  rw [stacked, stacked, Fin.sum_univ_succ, Matrix.mulVec_sum, add_comm]
  simp only [Fin.val_zero, pow_zero, Matrix.one_mul, Nat.add_sub_cancel,
    Fin.val_succ, Nat.add_sub_add_right, mulVec_mulVec, pow_succ', Matrix.mul_assoc]

/-- The affine reachability formula at an arbitrary horizon. -/
theorem unroll (n : ℕ) (u : ℕ → U → ℝ) (x : X → ℝ) :
    state A B u x n = (A^n) *ᵥ x + controllability A B n *ᵥ pack n u := by
  induction n with
  | zero => simp [state, stacked]
  | succ n ih =>
    rw [state, ih, Matrix.mulVec_add, mulVec_mulVec, pow_succ', stacked_step, add_assoc]

/-- The time and inputs may both depend on the requested transfer. -/
def Controllable : Prop :=
  ∀ x y : X → ℝ, ∃ n, ∃ u, state A B u x n = y

theorem steer_at (n : ℕ)
    (h : (controllability A B n).rank = Fintype.card X) (x y : X → ℝ) :
    ∃ u, state A B u x n = y := by
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h (y - (A^n) *ᵥ x)
  obtain ⟨u,hu⟩ := pack_surjective n z
  refine ⟨u, ?_⟩
  rw [unroll, hu, hz, add_sub_cancel]

/-- Theorem 4.5. In the reverse implication the same horizon works for
every pair of states. For necessity, a silent vector in the dual system
annihilates every reachable state from zero, regardless of the horizon. -/
theorem controllable_iff :
    Controllable A B ↔ (controllability A B (Fintype.card X)).rank = Fintype.card X := by
  constructor
  · intro h
    rw [← Matrix.rank_transpose, duality, rank_iff]
    intro x hx
    apply dotProduct_eq_zero_iff.mp
    intro y
    obtain ⟨n,u,hu⟩ := h 0 y
    rw [unroll, Matrix.mulVec_zero, zero_add] at hu
    have hzero : x ᵥ* controllability A B n = 0 := by
      rw [← Matrix.mulVec_transpose, duality]
      exact (silent_iff Aᵀ Bᵀ n x).mpr (fun k _ => silent_forever Aᵀ Bᵀ hx k)
    rw [← hu, dotProduct_mulVec, hzero, zero_dotProduct]
  · intro h x y
    exact ⟨Fintype.card X, steer_at A B _ h x y⟩

/-- A direct connection between the two systems, independent of the
input matrix D used when testing observability. -/
theorem controllable_iff_observable [Fintype Y] (D : Matrix X Y ℝ) :
    Controllable A B ↔ Observable Aᵀ D Bᵀ := by
  rw [controllable_iff, observable_iff, ← duality, Matrix.rank_transpose]

end

end LeanOptimization.OnlineControl.KalmanRank
