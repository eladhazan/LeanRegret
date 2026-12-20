module

public import LeanOCO.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import LeanOptimization.Adaptive.Benchmark

/-!
# AdaGrad's optimal fixed full metric

Hazan, *Introduction to Online Convex Optimization*, §5.6.1.
If H is singular, a finite dual cost requires each gradient g to belong
to the range of H. A solution of H v = g witnesses that requirement,
and the cost gᵀv is independent of the chosen solution.

Let S be the positive semidefinite square root of the sum of the gradient
outer products. The penalized problem is minimized by S. The unit-trace
budget problem is minimized by S divided by its trace when this is positive,
and by the zero matrix when all gradients vanish.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S H : Matrix ι ι ℝ}
variable {g v : ℕ → ι → ℝ} {T : ℕ}

omit [DecidableEq ι] in
/-- The dual cost is well defined even if the linear system has many solutions. -/
theorem full_solve_cost_eq (hh : H.PosSemidef) {a b c : ι → ℝ}
    (hb : H *ᵥ b = a) (hc : H *ᵥ c = a) : a ⬝ᵥ b = a ⬝ᵥ c := by
  have he := hh.1.star_dotProduct_mulVec_comm b c
  simpa only [star_trivial, hb, hc, dotProduct_comm a] using he

-- Keep the book's explicit DecidableEq parameter on these statements.
-- The shared proofs work without this extra instance.
set_option linter.unusedSectionVars false

/-- For every gradient in the history the square-root system is solvable,
and the sum of the corresponding dual costs equals the trace of S. -/
theorem exists_full_solve (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    ∃ v : ℕ → ι → ℝ, (∀ t < T, S *ᵥ v t = g t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ v t) = S.trace :=
  LeanOptimization.Adaptive.exists_full_solve hs hsq

/-- Lemma 5.14, with equality for the full metric, for any choice of
solutions of the square-root systems. -/
theorem full_solve_trace (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t))
    (hv : ∀ t < T, S *ᵥ v t = g t) :
    (∑ t ∈ range T, g t ⬝ᵥ v t) = S.trace := by
  obtain ⟨w, hw, he⟩ := exists_full_solve hs hsq
  exact (sum_congr rfl fun t ht =>
    full_solve_cost_eq hs (hv t (mem_range.mp ht)) (hw t (mem_range.mp ht))).trans he

/-- Completing squares in the H metric gives both objective lower bounds.
The scalar k allows us to vary the trace penalty. -/
theorem full_opt_lower (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t))
    (hh : H.PosSemidef) (hv : ∀ t < T, H *ᵥ v t = g t) (k : ℝ) :
    2 * k * S.trace ≤ (∑ t ∈ range T, g t ⬝ᵥ v t) + k ^ 2 * H.trace := by
  obtain ⟨V, hV, hcost⟩ := (LeanOptimization.Adaptive.solve_root_iff hs hsq hh _).mpr
    ⟨v, hv, rfl⟩
  rw [← hcost]
  exact (LeanOptimization.Adaptive.trace_solve_gap hs.isHermitian hh hV k).1

/-- Proposition 5.16, penalized problem. Equality is attained at S by
`exists_full_solve`. -/
theorem full_opt_penalized (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t))
    (hh : H.PosSemidef) (hv : ∀ t < T, H *ᵥ v t = g t) :
    2 * S.trace ≤ (∑ t ∈ range T, g t ⬝ᵥ v t) + H.trace := by
  simpa only [mul_one, one_pow, one_mul] using full_opt_lower hs hsq hh hv 1

/-- Proposition 5.16, lower bound under a trace budget of one. -/
theorem full_opt_trace (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t))
    (hh : H.PosSemidef) (hv : ∀ t < T, H *ᵥ v t = g t) (htr : H.trace ≤ 1) :
    S.trace ^ 2 ≤ ∑ t ∈ range T, g t ⬝ᵥ v t := by
  linarith only [full_opt_lower hs hsq hh hv S.trace,
    mul_le_mul_of_nonneg_left htr (sq_nonneg S.trace)]

/-- Proposition 5.16, optimizer under a trace budget of one.
The normalization sends the zero matrix to zero. -/
theorem full_opt_attained (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    let M := (S.trace)⁻¹ • S
    M.PosSemidef ∧ M.trace ≤ 1 ∧ ∃ v : ℕ → ι → ℝ, (∀ t < T, M *ᵥ v t = g t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ v t) = S.trace ^ 2 := by
  obtain ⟨hm, ht, hW, _⟩ := LeanOptimization.Adaptive.trace_optimum hs
  exact ⟨hm, ht, (LeanOptimization.Adaptive.solve_root_iff hs hsq hm _).mp hW⟩

/-- Feasible cumulative dual costs for a fixed positive semidefinite
metric with trace at most one. -/
def fullDualCosts (g : ℕ → ι → ℝ) (T : ℕ) : Set ℝ :=
  {z | ∃ H : Matrix ι ι ℝ, H.PosSemidef ∧ H.trace ≤ 1 ∧
    ∃ v : ℕ → ι → ℝ, (∀ t < T, H *ᵥ v t = g t) ∧ (∑ t ∈ range T, g t ⬝ᵥ v t) = z}

/-- Lemma 5.11 and Corollary 5.17, full-matrix case. The minimum
is attained even if S has a null space. -/
theorem full_cost_minimum (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    IsLeast (fullDualCosts g T) (S.trace ^ 2) :=
  LeanOptimization.Adaptive.full_cost_minimum hs hsq

/-- The square-root formulation of Lemma 5.11. -/
theorem full_trace_eq_sqrt_min (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    Real.sqrt (sInf (fullDualCosts g T)) = S.trace :=
  LeanOptimization.Adaptive.full_trace_eq_sqrt_min hs hsq

end LeanOCO.Chapter05
