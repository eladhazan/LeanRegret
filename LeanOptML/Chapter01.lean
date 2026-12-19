module

public import LeanOCO.Chapter14.MaxCut

/-!
# Chapter 1. Minimizing a quadratic on a box

The exact MAX-CUT reduction underlying Lemma 1.1 uses one ordered pair per undirected
edge. This file minimizes the negative cut objective. The normalized
uncut fraction in Lemma 1.1 is treated in MaxCut.lean. We reuse the
adjacency expansion and deterministic rounding algorithm of LeanOCO.
We also check the expected value of independent rounding.

The final decision equivalence gives the reduction with integer data.
The NP-hardness of MAX-CUT and the bit-cost model are external inputs.
-/

@[expose] public section

namespace LeanOptML.Chapter01

open Finset LeanOCO.Chapter14.MaxCut

variable {V : Type*} [DecidableEq V] [Fintype V] (E : Finset (V × V))

/-- The negative cut objective used before normalizing the uncut fraction. -/
noncomputable def cost (x : V → ℝ) : ℝ :=
  -quadratic (2 * E.card) (adjacency E) x

theorem cost_vertex (s : V → Bool) : cost E (vertex s) = -(cutSize E s : ℝ) := by
  rw [cost, quadratic_eq, objective_vertex]

/-- At each coordinate the two branch probabilities are (1+xᵢ)/2 and
(1-xᵢ)/2. Running through the vertices once gives independent signs. -/
noncomputable def roundedMean : List V → (V → ℝ) → ℝ
  | [] => cost E
  | i :: l => fun x =>
      (1 + x i) / 2 * roundedMean l (Function.update x i 1) +
      (1 - x i) / 2 * roundedMean l (Function.update x i (-1))

/-- The independent rounding identity holds at every intermediate stage.
It only uses the absence of self-loops. -/
theorem roundedMean_eq (hl : ∀ e ∈ E, e.1 ≠ e.2) (l : List V) (x : V → ℝ) :
    roundedMean E l x = cost E x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [roundedMean, ih]
    simp only [cost, quadratic_eq, objective, mul_neg, ← neg_add, mul_sum, ← sum_add_distrib]
    apply congrArg Neg.neg
    refine sum_congr rfl ?_
    intro e he
    by_cases h : e.1 = i
    · have h' : e.2 ≠ i := fun hj => hl e he (h.trans hj.symm)
      simp [h, h']; ring
    · by_cases h' : e.2 = i <;> simp [h, h'] <;> ring

/-- Deterministic extraction by one endpoint comparison per coordinate. -/
theorem round_le (hl : ∀ e ∈ E, e.1 ≠ e.2) {x : V → ℝ} (hx : InBox x) :
    EndpointSteps E x (Fintype.card V) (vertex (roundedCut E x)) ∧
      cost E (vertex (roundedCut E x)) ≤ cost E x := by
  obtain ⟨steps, h⟩ := round_spec E hl hx
  refine ⟨steps, ?_⟩
  rw [cost_vertex, cost, quadratic_eq]
  exact neg_le_neg h

/-- Exact reduction. The minimum over the whole box is attained at a sign
vector, and its value is the negative of the maximum cut size. -/
theorem box_minimum (hl : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ s : V → Bool, IsGreatest (Set.range (cutSize E)) (cutSize E s) ∧
      IsLeast (cost E '' {x | InBox x}) (-(cutSize E s : ℝ)) := by
  obtain ⟨s, _, hs⟩ := exists_max_image univ (cutSize E) univ_nonempty
  refine ⟨s, ⟨⟨s, rfl⟩, ?_⟩, ⟨⟨vertex s, vertex_mem s, cost_vertex E s⟩, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩
    exact hs t (mem_univ _)
  · rintro _ ⟨x, hx, rfl⟩
    rw [cost, quadratic_eq]
    apply neg_le_neg
    refine (round_bound E hl hx).trans ?_
    exact_mod_cast hs (roundedCut E x) (mem_univ _)

/-- Integer coefficients of the scaled minimization problem. -/
def coefficients (i j : V) : ℤ :=
  (if (i,j) ∈ E then 1 else 0) + (if (j,i) ∈ E then 1 else 0)

noncomputable def intQuadratic (c : ℤ) (A : V → V → ℤ) (x : V → ℝ) : ℝ :=
  (c : ℝ) + ∑ i, ∑ j, x i * (A i j : ℝ) * x j

theorem scaled_cost (x : V → ℝ) :
    intQuadratic (-2 * (E.card : ℤ)) (coefficients E) x = 4 * cost E x := by
  have hc (i j : V) : (coefficients E i j : ℝ) = -adjacency E i j := by
    unfold coefficients adjacency oriented
    split_ifs <;> norm_num
  have hconst : ((-2 * (E.card : ℤ) : ℤ) : ℝ) = -2 * (E.card : ℝ) := by
    norm_num
  rw [intQuadratic, hconst, cost, quadratic]
  simp only [hc, mul_neg, neg_mul, sum_neg_distrib]
  ring

/-- A single threshold query on the integer quadratic decides whether
there exists a cut of size at least k. The matrix has the same dimension
as the graph and each entry uses two edge membership tests. -/
theorem maxCut_reduction (hl : ∀ e ∈ E, e.1 ≠ e.2) (k : ℕ) :
    (∃ s : V → Bool, k ≤ cutSize E s) ↔
      ∃ x : V → ℝ, InBox x ∧
        intQuadratic (-2 * (E.card : ℤ)) (coefficients E) x ≤ -4 * (k : ℝ) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨vertex s, vertex_mem s, ?_⟩
    rw [scaled_cost, cost_vertex]
    have hk : (k : ℝ) ≤ (cutSize E s : ℝ) := by exact_mod_cast hs
    linarith
  · rintro ⟨x, hx, h⟩
    refine ⟨roundedCut E x, ?_⟩
    have hr := (round_le E hl hx).2
    rw [scaled_cost] at h
    rw [cost_vertex] at hr
    have hk : (k : ℝ) ≤ (cutSize E (roundedCut E x) : ℝ) := by linarith
    exact_mod_cast hk

end LeanOptML.Chapter01
