module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.Linarith

/-!
# Reconstructing the dynamics from moment estimates

Deterministic part of Theorem 8.1. Comparing the least-squares residual
directly with the residual at the true A avoids perturbing the normal
equations. In particular, no exact fit of the noisy moments is assumed.
All matrix norms in this file are Frobenius norms. The lower bound σ
on the smallest singular value of the true block row and the upper bound
γ on the operator norm of A are stated on individual vectors.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {X U J : Type*} [Fintype X] [Fintype U] [Fintype J]
  {δ γ σ : ℝ} {k : ℕ}

theorem frob_sq (D : Matrix X J ℝ) : ‖D‖ ^ 2 = ∑ i, ∑ j, (D i j)^2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Horizontal concatenation starting at lag a. -/
def blocks (k a : ℕ) (H : ℕ → Matrix X U ℝ) : Matrix X (Fin k × U) ℝ :=
  Matrix.of fun x i => H (a + i.1.val) x i.2

theorem blocks_sub {a : ℕ} {H H' : ℕ → Matrix X U ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i : Fin k, ‖H' (a + i.val) - H (a + i.val)‖ ≤ δ) :
    ‖blocks k a H' - blocks k a H‖ ≤ Real.sqrt k * δ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), frob_sq]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  calc
    _ = ∑ i : Fin k, ‖H' (a+i.val) - H (a+i.val)‖^2 := by
      simp only [frob_sq, blocks, Matrix.of_apply, Matrix.sub_apply]
    _ ≤ ∑ _i : Fin k, δ^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = _ := by simp [nsmul_eq_mul]

/-- Conditioning certificate for the true controllability block row. -/
def Excited (C : Matrix X J ℝ) (σ : ℝ) : Prop :=
  ∀ v : X → ℝ, σ^2 * ∑ i, (v i)^2 ≤ ∑ j, (v ᵥ* C) j ^ 2

/-- Operator bound on the dynamics. -/
def Bounded (A : Matrix X X ℝ) (γ : ℝ) : Prop :=
  ∀ v : X → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ γ^2 * ∑ i, (v i)^2

theorem Excited.lower {C : Matrix X J ℝ} (h : Excited C σ) (D : Matrix X X ℝ) :
    σ * ‖D‖ ≤ ‖D * C‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, frob_sq, frob_sq, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  exact h (D i)

theorem Bounded.upper {A : Matrix X X ℝ} (h : Bounded A γ) (hg : 0 ≤ γ) (D : Matrix X J ℝ) :
    ‖A * D‖ ≤ γ * ‖D‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, frob_sq, frob_sq, sum_comm, sum_comm (s := univ (α := X)) (t := univ (α := J))
    (f := fun i j => D i j ^ 2), Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact h (fun i => D i j)

variable [DecidableEq X]
def moments (A : Matrix X X ℝ) (B : Matrix X U ℝ) (j : ℕ) := A ^ j * B

omit [Fintype U] in
theorem shifted (A : Matrix X X ℝ) (B : Matrix X U ℝ) (k : ℕ) :
    blocks k 1 (moments A B) = A * blocks k 0 (moments A B) := by
  ext x i
  simp only [blocks, Matrix.of_apply, moments, zero_add, Nat.one_add, pow_succ', Matrix.mul_assoc]
  rfl

/-- The estimator can be any minimizer. The bound also applies when
the chosen fit only does as well as the true A. -/
theorem reconstruct {A Â : Matrix X X ℝ} {B : Matrix X U ℝ} {H : ℕ → Matrix X U ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (bound : Bounded A γ)
    (cond : Excited (blocks k 0 (moments A B)) σ) (small : Real.sqrt k * δ < σ)
    (acc : ∀ j ≤ k, ‖H j - A^j * B‖ ≤ δ)
    (fit : ‖blocks k 1 H - Â * blocks k 0 H‖ ≤ ‖blocks k 1 H - A * blocks k 0 H‖) :
    ‖H 0 - B‖ ≤ δ ∧ ‖Â - A‖ ≤
      2 * (1 + γ) * (Real.sqrt k * δ) / (σ - Real.sqrt k * δ) := by
  refine ⟨by simpa using acc 0 (Nat.zero_le _), ?_⟩
  let C := blocks k 0 (moments A B)
  let V := blocks k 0 H
  let Y := blocks k 1 H
  let r := Real.sqrt k * δ
  have h₀ : ‖V - C‖ ≤ r :=
    blocks_sub hδ (fun i => acc (0 + i.val) (by omega))
  have h₁ : ‖Y - A * C‖ ≤ r := by
    unfold C
    rw [← shifted]
    exact blocks_sub hδ (fun i => acc (1 + i.val) (by omega))
  have res : ‖Y - A * V‖ ≤ (1 + γ) * r := by
    rw [show Y - A * V = (Y - A * C) - A * (V - C) by rw [Matrix.mul_sub]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add h₁ ((bound.upper hγ _).trans (mul_le_mul_of_nonneg_left h₀ hγ))
  have boundV : ‖(Â - A) * V‖ ≤ 2 * ((1 + γ) * r) := by
    rw [show (Â - A) * V = (Y - A * V) - (Y - Â * V) by rw [Matrix.sub_mul]; abel,
      two_mul]
    exact (norm_sub_le _ _).trans (add_le_add res (fit.trans res))
  have lower : σ * ‖Â - A‖ ≤ 2 * ((1 + γ) * r) + ‖Â - A‖ * r := by
    refine (cond.lower _).trans ?_
    rw [show (Â - A) * C = (Â - A) * V - (Â - A) * (V - C) by rw [Matrix.mul_sub]; abel]
    exact (norm_sub_le _ _).trans (add_le_add boundV
      ((frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))))
  rw [le_div_iff₀ (sub_pos.mpr small)]
  unfold r at lower
  linarith only [lower]

end
end LeanOptimization.OnlineControl.Identification
