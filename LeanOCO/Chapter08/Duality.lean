module

public import LeanOCO.Chapter08.Farkas

/-!
# Linear programming duality

Theorem 8.1 of Hazan, *Introduction to Online Convex Optimization*.
If both sides are feasible, optima exist and agree. If exactly one
side is feasible, it is unbounded. Both sides can also be infeasible.
-/

@[expose] public section

namespace LeanOCO.Chapter08.LP

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The nonnegative primal variables solve Ax ≥ b. -/
def Primal (A : I → J → ℝ) (b : I → ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, A i j * x j

/-- The dual uses a nonnegative vector of prices with yᵀA ≤ cᵀ. -/
def Dual (A : I → J → ℝ) (c : J → ℝ) (y : I → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ j, ∑ i, y i * A i j ≤ c j

variable {A : I → J → ℝ} {b : I → ℝ} {c : J → ℝ} {x : J → ℝ} {y : I → ℝ}

/-- The sum over rows and the sum over columns yield the same payoff. -/
theorem interchange (A : I → J → ℝ) (x : J → ℝ) (y : I → ℝ) :
    (∑ i, y i * ∑ j, A i j * x j) = ∑ j, (∑ i, y i * A i j) * x j := by
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem weak_duality (hx : Primal A b x) (hy : Dual A c y) :
    ∑ i, y i * b i ≤ ∑ j, c j * x j := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i))).trans ?_
  rw [interchange]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)

/-- Farkas certificates for the simultaneous feasibility system would
be scaled feasible solutions in the reverse order, with a strictly
wrong gap. At scale zero use the two original feasible witnesses. -/
private theorem impossible_gap (hx : Primal A b x) (hy : Dual A c y)
    (u : I → ℝ) (v : J → ℝ) (s : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 ≤ s)
    (ha : ∀ j, ∑ i, u i * A i j ≤ s * c j)
    (hb : ∀ i, s * b i ≤ ∑ j, A i j * v j) :
    ∑ i, u i * b i ≤ ∑ j, c j * v j := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp only [zero_mul] at ha hb
    have hu' := weak_duality hx (show Dual A (fun _ => 0) u from ⟨hu,ha⟩)
    have hv' := weak_duality (show Primal A (fun _ => 0) v from ⟨hv,hb⟩) hy
    simp only [zero_mul, mul_zero, sum_const_zero] at hu' hv'
    exact hu'.trans hv'
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ∑ i, u i * (s * b i) := by simp only [mul_sum, mul_left_comm s]
    _ ≤ ∑ i, u i * ∑ j, A i j * v j :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hu i)
    _ = ∑ j, (∑ i, u i * A i j) * v j := interchange _ _ _
    _ ≤ ∑ j, s * c j * v j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha j) (hv j)
    _ = _ := by simp only [mul_sum, mul_assoc]

/-- A single system enforces primal feasibility, dual feasibility and
a nonpositive primal-dual gap. -/
private def joint (A : I → J → ℝ) (b : I → ℝ) (c : J → ℝ) :
    (I ⊕ J ⊕ Unit) → (J ⊕ I) → ℝ
  | .inl i, .inl j => A i j
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl j), .inr i => -A i j
  | .inr (.inr _), .inl j => -c j
  | .inr (.inr _), .inr i => b i

private def target (b : I → ℝ) (c : J → ℝ) : (I ⊕ J ⊕ Unit) → ℝ
  | .inl i => b i
  | .inr (.inl j) => -c j
  | .inr (.inr _) => 0

/-- Theorem 8.1 when both programs are feasible. -/
theorem strong_duality (hx : Primal A b x) (hy : Dual A c y) :
    ∃ x' y', Primal A b x' ∧ Dual A c y' ∧
      (∑ j, c j * x' j) = ∑ i, y' i * b i := by
  rcases farkas (joint A b c) (target b c) with ⟨z,hz,h⟩ | ⟨z,hz,h,hgap⟩
  · let x' := fun j => z (.inl j)
    let y' := fun i => z (.inr i)
    have hp : Primal A b x' := by
      refine ⟨fun _ => hz _, fun i => ?_⟩
      simpa [Fintype.sum_sum_type, joint, target, x'] using h (.inl i)
    have hd : Dual A c y' := by
      refine ⟨fun _ => hz _, fun j => ?_⟩
      simpa [Fintype.sum_sum_type, joint, target, y', neg_mul, sum_neg_distrib,
        mul_comm (A _ j)] using h (.inr (.inl j))
    refine ⟨x', y', hp, hd, le_antisymm ?_ (weak_duality hp hd)⟩
    have hh := h (.inr (.inr ()))
    simp only [Fintype.sum_sum_type, joint, target, neg_mul, sum_neg_distrib,
      mul_comm (b _) (z _)] at hh
    unfold x' y'
    linarith only [hh]
  · let u := fun i => z (.inl i)
    let v := fun j => z (.inr (.inl j))
    let s := z (.inr (.inr ()))
    have ha (j : J) : ∑ i, u i * A i j ≤ s * c j := by
      have hh := h (.inl j)
      simp [Fintype.sum_sum_type, joint, ← sub_eq_add_neg] at hh
      exact hh
    have hb (i : I) : s * b i ≤ ∑ j, A i j * v j := by
      have hh := h (.inr i)
      simp [Fintype.sum_sum_type, joint, mul_comm (z (.inr (.inl _))) (A i _)] at hh
      unfold s v
      linarith only [hh]
    have hu := impossible_gap hx hy u v s (fun _ => hz _) (fun _ => hz _) (hz _) ha hb
    simp [Fintype.sum_sum_type, target, mul_comm (z (.inr (.inl _))) (c _),
      ← sub_eq_add_neg] at hgap
    exact (hu.not_gt hgap).elim

/-- Any two equal-value witnesses supplied by strong duality attain
both optima, with all quantifiers over the original feasible sets. -/
theorem attained (hx : Primal A b x) (hy : Dual A c y) :
    ∃ value : ℝ, IsLeast {r | ∃ z, Primal A b z ∧ (∑ j, c j * z j) = r} value ∧
      IsGreatest {r | ∃ w, Dual A c w ∧ (∑ i, w i * b i) = r} value := by
  obtain ⟨z,w,hz,hw,he⟩ := strong_duality hx hy
  refine ⟨_, ⟨⟨z,hz,rfl⟩, ?_⟩, ⟨⟨w, hw, he.symm⟩, ?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact he.trans_le (weak_duality hp hw)
  · rintro _ ⟨q,hq,rfl⟩
    exact weak_duality hz hq

/-- If the primal is infeasible, adding a multiple of the Farkas
certificate to any feasible dual point sends its value to infinity. -/
theorem dual_unbounded (hp : ¬ ∃ x, Primal A b x) (hy : Dual A c y) (B : ℝ) :
    ∃ w, Dual A c w ∧ B < ∑ i, w i * b i := by
  rcases farkas A b with h | ⟨v,hv,ha,hb⟩
  · exact (hp h).elim
  let L := ∑ i, y i * b i
  let t := max 0 ((B + 1 - L) / ∑ i, v i * b i)
  have ht : 0 ≤ t := le_max_left _ _
  refine ⟨fun i => y i + t * v i, ⟨fun i => add_nonneg (hy.1 i) (mul_nonneg ht (hv i)),
    fun j => ?_⟩, ?_⟩
  · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (ha j))).trans (hy.2 j)
  · have h : (B + 1 - L) / (∑ i, v i * b i) ≤ t := le_max_right _ _
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    change B < L + _
    linarith only [(div_le_iff₀ hb).mp h]

theorem primal_unbounded (hd : ¬ ∃ y, Dual A c y) (hx : Primal A b x) (B : ℝ) :
    ∃ z, Primal A b z ∧ (∑ j, c j * z j) < B := by
  let N := fun j i => -A i j
  have hn : ¬ ∃ y, Primal N (fun j => -c j) y := by
    rintro ⟨y,hy,h⟩
    refine hd ⟨y,hy,fun j => ?_⟩
    simpa [N, neg_mul, sum_neg_distrib, mul_comm (A _ j)] using h j
  have hx' : Dual N (fun i => -b i) x := by
    refine ⟨hx.1,fun i => ?_⟩
    simpa [N, mul_neg, sum_neg_distrib, mul_comm (x _)] using neg_le_neg (hx.2 i)
  obtain ⟨z,⟨hz,h⟩,h'⟩ := dual_unbounded hn hx' (-B)
  refine ⟨z,⟨hz,fun i => ?_⟩,?_⟩
  · simpa [N, mul_neg, sum_neg_distrib, mul_comm (z _)] using h i
  · simpa [mul_neg, sum_neg_distrib, mul_comm (z _)] using h'

/-- The missing fourth case in the "equal or unbounded" shorthand. -/
theorem both_infeasible :
    (¬ ∃ x, Primal (fun _ _ : Unit => (0 : ℝ)) (fun _ => 1) x) ∧
      (¬ ∃ y, Dual (fun _ _ : Unit => (0 : ℝ)) (fun _ => -1) y) := by
  constructor <;> rintro ⟨_,_,h⟩ <;> have hh := h () <;> norm_num at hh

end LeanOCO.Chapter08.LP
