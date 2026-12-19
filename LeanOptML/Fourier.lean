module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Boolean Fourier analysis for hyperparameter optimization

A point on the discrete cube is the set of its negative coordinates.
For the full dictionary, summing over monomials and summing over inputs
are the same transform. Its square is a scalar multiple of the identity.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset

abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Terms (n d : ℕ) := {S : Cube n // S.card ≤ d}

variable {n d : ℕ}

instance termsNonempty : Nonempty (Terms n d) := ⟨⟨∅, by simp⟩⟩

noncomputable def signAt (x : Cube n) (i : Fin n) : ℝ := if i ∈ x then -1 else 1

noncomputable def walsh (x S : Cube n) : ℝ := ∏ i ∈ S, signAt x i

theorem walsh_symm (x S : Cube n) : walsh x S = walsh S x := by
  have pair (x S : Cube n) : walsh x S = ∏ _i ∈ S ∩ x, (-1 : ℝ) := by
    have e : S ∩ x = S.filter (· ∈ x) := by ext i; simp
    rw [e, prod_filter]
    rfl
  rw [pair x S, pair S x, inter_comm]

theorem walsh_unit (x S : Cube n) : walsh x S * walsh x S = 1 := by
  unfold walsh
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  by_cases h : i ∈ x <;> simp [signAt, h]

theorem walsh_abs (x S : Cube n) : |walsh x S| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [walsh_unit x S]

theorem walsh_kernel (x y : Cube n) :
    (∑ S : Cube n, walsh x S * walsh y S) = if x = y then (2:ℝ)^n else 0 := by
  by_cases h : x = y
  · subst y
    simp [walsh_unit, Fintype.card_finset, Cube]
  rw [ite_eq_right h]
  let a := fun i => signAt x i * signAt y i
  have e := prod_one_add (f := a) univ
  rw [powerset_univ] at e
  have he : (∑ S : Cube n, walsh x S * walsh y S) = ∏ i, (1 + a i) := by
    rw [e]
    apply sum_congr rfl
    intro S _
    exact (prod_mul_distrib).symm
  rw [he]
  have hi : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
    by_contra! hh
    exact h (Finset.ext hh)
  obtain ⟨i, hi⟩ := hi
  apply prod_eq_zero (mem_univ i)
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp_all [a, signAt]

theorem walsh_orthogonal {S R : Cube n} (h : S ≠ R) :
    ∑ x, walsh x S * walsh x R = 0 := by
  calc
    _ = ∑ x, walsh S x * walsh R x := by
      apply sum_congr rfl
      intro x _
      rw [walsh_symm x S, walsh_symm x R]
    _ = 0 := by rw [walsh_kernel, ite_eq_right h]

noncomputable def series (a : Cube n → ℝ) (x : Cube n) := ∑ S, walsh x S * a S

theorem series_twice (a : Cube n → ℝ) (x : Cube n) :
    series (series a) x = 2^n * a x := by
  unfold series
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ R, (∑ S, walsh x S * walsh R S) * a R := by
      apply sum_congr rfl
      intro R _
      rw [sum_mul]
      apply sum_congr rfl
      intro S _
      rw [walsh_symm S R, mul_assoc]
    _ = _ := by simp [walsh_kernel, ite_mul]

/-- Fact 11.1. Existence and uniqueness, with no bound needed on the range. -/
theorem fourier_expansion (f : Cube n → ℝ) : ∃! a, ∀ x, series a x = f x := by
  refine ⟨fun S => series f S / 2^n, ?_, ?_⟩
  · intro x
    change (∑ S, walsh x S * (series f S / 2^n)) = f x
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    rw [← div_eq_mul_inv]
    change series (series f) x / 2^n = f x
    rw [series_twice, mul_div_cancel_left₀ _ (by positivity)]
  · intro a ha
    funext x
    rw [← funext ha, series_twice, mul_div_cancel_left₀ _ (by positivity)]

/-- Assumption 11.2 with an explicit mean squared tolerance. -/
def Approximate (f : Cube n → ℝ) (d : ℕ) (k tolerance : ℝ) : Prop :=
  ∃ a : Terms n d → ℝ, (∑ S, |a S|) ≤ k ∧
    (∑ x, (f x - ∑ S, walsh x S.val * a S)^2) ≤ 2^n * tolerance

end LeanOptML.Chapter11
