import LeanRegret
import LeanOCO.Chapter02.Projection
import LeanOCO.Chapter07.Rectangular

/-! Check the shared results with the existing book interfaces. -/

namespace BookTests.ScaleAndMatrix

open LeanOptimization
open scoped MatrixOrder Matrix

/-- An oracle in the original OCO convention can be used directly in the
unknown-diameter algorithm. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {P : E → E} (hp : ∀ y, LeanOCO.Chapter02.IsProjection K y (P y)) :
    ∀ y, UnknownScales.IsProjection K y (P y) := by
  intro y
  let : Nonempty K := ⟨⟨P y, (hp y).mem⟩⟩
  refine ⟨(hp y).mem, le_antisymm (le_ciInf fun z => (hp y).minimizes z z.property) ?_⟩
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨P y, (hp y).mem⟩ : K)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The zero metric must stay admissible on the zero subspace. -/
example (hz : (0 : Matrix ι ι ℝ).PosSemidef) :
    Adaptive.PSD.pinv 0 hz = 0 := by
  simpa using (Adaptive.PSD.pinv_spec hz).1.2.1.symm

/-- Equality under any positive budget determines the metric on the whole space.
The input may be singular and the range condition is explicit. -/
example [DecidableEq ι] {A H : Matrix ι ι ℝ} (ha : 0 ≤ A) (hn : A ≠ 0)
    {b : ℝ} (hb : 0 < b) (hh : H.PosSemidef) (ht : H.trace ≤ b)
    (hr : LinearMap.range A.mulVecLin ≤ LinearMap.range H.mulVecLin)
    (he : (Adaptive.PSD.pinv H hh * A).trace = (CFC.sqrt A).trace ^ 2 / b) :
    H = ((CFC.sqrt A).trace / b)⁻¹ • CFC.sqrt A := by
  obtain ⟨_, _, _, _, hmin⟩ := Adaptive.PSD.optimal_trace_budget ha hb
  exact (hmin H hh ht hr).2 hn he

/-- A zero input costs zero for every metric, whether singular or invertible. -/
example (H : Matrix ι ι ℝ) (hh : H.PosSemidef) :
    (Adaptive.PSD.pinv H hh * 0).trace = 0 := by simp

/-- No SVD hypotheses enter the trace formula. -/
example [DecidableEq ι] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    (CFC.sqrt (X * Xᴴ)).trace = (CFC.sqrt (Xᴴ * X)).trace := by
  obtain ⟨left, right⟩ := MatrixTheory.nuclear_trace X
  exact left.trans right.symm

open Nuclear in
/-- Starting with a thin SVD and a radius, obtain a projection for the
same atomic constraint used by the book's linear oracle. -/
example {n : ℕ} {u : Fin n → EuclideanSpace ℝ ι} {v : Fin n → EuclideanSpace ℝ κ}
    {s : Fin n → ℝ} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hs : ∀ i, 0 ≤ s i) {R : ℝ} (hr : 0 ≤ R) :
    ∃ P, LeanOCO.Chapter07.HasNuclearBudget R P ∧
      ∀ X, LeanOCO.Chapter07.HasNuclearBudget R X →
        ‖assemble u v s - P‖ ^ 2 + ‖P - X‖ ^ 2 ≤ ‖assemble u v s - X‖ ^ 2 := by
  obtain ⟨θ, hθ, hb, he⟩ := thresholdExists hs hr
  exact ⟨assemble u v (shrink s θ), nuclearProjection hu hv hs hθ hb he⟩

end BookTests.ScaleAndMatrix
