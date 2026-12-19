module

public import LeanOCO.Chapter05.Exponentiated
public import LeanOCO.Chapter07.MatrixRate
public import LeanOCO.Chapter08.Game

/-!
# Chapter 8, Exercise 5

Maximize z subject to X positive semidefinite of trace one and
⟨Aᵢ,X⟩ ≥ z for every i. The row player minimizes over the simplex and
the matrix player maximizes over the fixed-trace spectrahedron.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset LeanOCO.Chapter05 LeanOCO.Chapter07

variable {I ι : Type*} [Fintype I] [Fintype ι] (A : I → FrobeniusMatrix ι)

/-- The row player's expected loss against X. -/
noncomputable def sdpPayoff (x : I → ℝ) (X : FrobeniusMatrix ι) : ℝ :=
  ∑ i, inner ℝ (A i) X * x i

/-- A rank-one best response from the eigenvector oracle of Chapter 7. -/
theorem sdp_response [Nonempty ι] (x : I → ℝ) :
    ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ traceAtom 1 v ∈ traceHull ι 1 ∧
      ∀ U ∈ traceHull ι 1, sdpPayoff A x U ≤ sdpPayoff A x (traceAtom 1 v) := by
  classical
  let G := ∑ i, x i • A i
  have he (U : FrobeniusMatrix ι) : inner ℝ G U = sdpPayoff A x U := by
    simp only [G, sum_inner, real_inner_smul_left, sdpPayoff]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨v, _, hv, _, hm, h⟩ := eigenvector_oracle zero_le_one (-G)
  refine ⟨v, hv, hm, fun U hu => ?_⟩
  simpa only [inner_neg_left, neg_le_neg_iff, he] using h U hu

/-- EG plays the distribution before receiving the matrix player's reply. -/
noncomputable def sdpRows (T : ℕ) (X : ℕ → FrobeniusMatrix ι) : ℕ → I → ℝ :=
  egPlay (egRate (Fintype.card I) T 1) (fun t i => inner ℝ (A i) (X t))

/-- The averaged matrix is feasible and its gap against any row distribution
and any feasible matrix is bounded by the regret of Corollary 5.7 divided by T.
Taking a pure row gives the bound on each individual SDP constraint. -/
theorem sdp_gap [Nonempty I] [Nonempty ι] {T : ℕ} (ht : 0 < T)
    (X : ℕ → FrobeniusMatrix ι) (hX : ∀ t < T, X t ∈ traceHull ι 1)
    (hA : ∀ t < T, ∀ i, |inner ℝ (A i) (X t)| ≤ 1)
    (hbest : ∀ t < T, ∀ U ∈ traceHull ι 1,
      sdpPayoff A (sdpRows A T X t) U ≤ sdpPayoff A (sdpRows A T X t) (X t)) :
    let Y := ∑ t ∈ range T, (T : ℝ)⁻¹ • X t
    let x := average T (sdpRows A T X)
    (squareMatrix Y).PosSemidef ∧ (∑ i, Y (i,i)) = 1 ∧ InSimplex x ∧
      ∀ U ∈ traceHull ι 1, ∀ p, InSimplex p →
        sdpPayoff A x U ≤ sdpPayoff A p Y +
          2 * Real.sqrt (2 * T * Real.log (Fintype.card I)) / T := by
  intro Y x
  have hw : (∑ _t ∈ range T, (T : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have hy : Y ∈ traceHull ι 1 := (traceHull_convex ι 1).sum_mem
    (fun _ _ => by positivity) hw (fun t h => hX t (mem_range.mp h))
  obtain ⟨hp, htr⟩ := (mem_traceHull_iff_posSemidef zero_le_one).mp hy
  refine ⟨hp, htr, average_mem ht (fun t => egPlay_mem _ _ t), ?_⟩
  intro U hu p hmem
  have hrow : sdpPayoff A x U =
      (∑ t ∈ range T, sdpPayoff A (sdpRows A T X t) U) / T := by
    simp only [sdpPayoff, x, average, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
  have hmat : sdpPayoff A p Y = (∑ t ∈ range T, sdpPayoff A p (X t)) / T := by
    simp only [sdpPayoff, Y, inner_sum, real_inner_smul_right, sum_mul]
    rw [sum_comm, div_eq_mul_inv, mul_comm _ ((T : ℝ)⁻¹)]
    simp only [mul_sum, mul_assoc]
  have hr : (∑ t ∈ range T, sdpPayoff A (sdpRows A T X t) (X t)) -
      (∑ t ∈ range T, sdpPayoff A p (X t)) ≤
      2 * Real.sqrt (2 * T * Real.log (Fintype.card I)) := by
    simpa only [sdpPayoff, sdpRows, mul_sub, sum_sub_distrib, mul_one] using
      eg_linear_regret_le (g := fun t i => inner ℝ (A i) (X t)) zero_le_one hmem hA
  rw [hrow, hmat, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := sum_le_sum (s := range T) fun t h => hbest t (mem_range.mp h) U hu
  linarith only [hc, hr]

end LeanOCO.Chapter08
