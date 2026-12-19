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

/-- Invert the nonzero eigenvalues of S. This construction needs only
the two pseudoinverse properties used in the proof. -/
private theorem spectral_inverse (hs : S.PosSemidef) :
    ∃ P : Matrix ι ι ℝ, S * P * S = S ∧ (P * S)ᴴ = P * S := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hs.1.eigenvectorUnitary
  let d := hs.1.eigenvalues
  have hd : e (diagonal d) = S := hs.1.spectral_theorem.symm
  let b := fun i => (d i)⁻¹
  refine ⟨e (diagonal b), ?_, ?_⟩
  · have hh : diagonal d * diagonal b * diagonal d = diagonal d := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_inv_mul_cancel (d i)
    rw [← hd, ← map_mul, ← map_mul, hh]
  · rw [← hd, ← map_mul, diagonal_mul_diagonal, ← star_eq_conjTranspose, ← map_star,
      star_eq_conjTranspose, diagonal_conjTranspose, star_trivial]

omit [DecidableEq ι] in
/-- Covariance under a linear transformation. -/
private theorem sum_outer_mulVec (M : Matrix ι ι ℝ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ t ∈ range T, vecMulVec (M *ᵥ g t) (M *ᵥ g t)) =
      M * (∑ t ∈ range T, vecMulVec (g t) (g t)) * Mᴴ := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_conjTranspose, star_trivial]

omit [DecidableEq ι] in
private theorem sum_quad_trace (H : Matrix ι ι ℝ) (w : ℕ → ι → ℝ) (T : ℕ) :
    (∑ t ∈ range T, w t ⬝ᵥ H *ᵥ w t) =
      (H * (∑ t ∈ range T, vecMulVec (w t) (w t))).trace := by
  rw [Finset.mul_sum, trace_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Pull every gradient back through S. The resulting vectors have an
orthogonal projection as their sum of outer products. -/
private theorem full_frame (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    ∃ w : ℕ → ι → ℝ, (∀ t < T, S *ᵥ w t = g t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ w t) = S.trace ∧
      ∀ H : Matrix ι ι ℝ, H.PosSemidef → (∑ t ∈ range T, w t ⬝ᵥ H *ᵥ w t) ≤ H.trace := by
  obtain ⟨P, hp, hsym⟩ := spectral_inverse hs
  refine ⟨fun t => P *ᵥ g t, ?_, ?_, ?_⟩
  · let Q := 1 - S * P
    have hq : Q * S = 0 := by rw [show Q = 1 - S * P from rfl, sub_mul, one_mul, hp, sub_self]
    have hz : (∑ t ∈ range T, (Q *ᵥ g t) ⬝ᵥ (Q *ᵥ g t)) = 0 := by
      simp_rw [← trace_vecMulVec]
      rw [← trace_sum, sum_outer_mulVec, ← hsq, ← Matrix.mul_assoc, hq, zero_mul,
        zero_mul, trace_zero]
    have hnn (t : ℕ) (_ : t ∈ range T) : 0 ≤ (Q *ᵥ g t) ⬝ᵥ (Q *ᵥ g t) :=
      sum_nonneg (fun _ _ => mul_self_nonneg _)
    intro t ht
    have hv := dotProduct_self_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg hnn).mp hz t (mem_range.mpr ht))
    unfold Q at hv
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    rw [mulVec_mulVec, ← hv]
  · rw [sum_quad_trace, ← hsq, ← Matrix.mul_assoc, trace_mul_cycle, hp]
  · intro H hh
    have hid : P * S * (P * S) = P * S := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hp]
    have hc : P * (S * S) * Pᴴ = P * S := by
      calc
        _ = P * S * (P * S)ᴴ := by rw [conjTranspose_mul, hs.1.eq]; simp only [Matrix.mul_assoc]
        _ = P * S := by rw [hsym, hid]
    have hr := (hh.conjTranspose_mul_mul_same (1 - P * S)).trace_nonneg
    have hcomp : (1 - P * S) * (1 - P * S) = 1 - P * S := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hid, sub_self, sub_zero]
    rw [conjTranspose_sub, conjTranspose_one, hsym, trace_mul_cycle, hcomp,
      sub_mul, one_mul, trace_sub, trace_mul_comm (P * S)] at hr
    rw [sum_quad_trace, sum_outer_mulVec, ← hsq, hc]
    exact sub_nonneg.mp hr

/-- For every gradient in the history the square-root system is solvable,
and the sum of the corresponding dual costs equals the trace of S. -/
theorem exists_full_solve (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    ∃ v : ℕ → ι → ℝ, (∀ t < T, S *ᵥ v t = g t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ v t) = S.trace := by
  obtain ⟨w, hw, he, _⟩ := full_frame hs hsq
  exact ⟨w, hw, he⟩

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
  obtain ⟨w, _, he, hframe⟩ := full_frame hs hsq
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hframe H hh) (sq_nonneg k)))
  rw [← he, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have h := hh.dotProduct_mulVec_nonneg (v t - k • w t)
  have heq : v t ⬝ᵥ H *ᵥ w t = g t ⬝ᵥ w t := by
    simpa only [star_trivial, hv t (mem_range.mp ht), dotProduct_comm (g t)]
      using hh.1.star_dotProduct_mulVec_comm (v t) (w t)
  simp only [star_trivial, mulVec_sub, mulVec_smul, hv t (mem_range.mp ht), sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, heq,
    dotProduct_comm (g t)] at h ⊢
  linarith only [h]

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
  obtain ⟨w, hw, he⟩ := exists_full_solve hs hsq
  dsimp only
  refine ⟨hs.smul (inv_nonneg.mpr hs.trace_nonneg), ?_, fun t => S.trace • w t, ?_, ?_⟩
  · rw [trace_smul, smul_eq_mul]
    by_cases hz : S.trace = 0
    · simp [hz]
    rw [inv_mul_cancel₀ hz]
  · intro t ht
    rw [smul_mulVec, mulVec_smul, smul_smul, ← hw t ht]
    by_cases hz : S.trace = 0
    · simp [hs.trace_eq_zero_iff.mp hz]
    rw [inv_mul_cancel₀ hz, one_smul]
  · simp only [dotProduct_smul, smul_eq_mul, ← mul_sum, he, pow_two]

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
  ⟨⟨(S.trace)⁻¹ • S, full_opt_attained hs hsq⟩,
    (LeanOptimization.Adaptive.full_cost_minimum hs hsq).2⟩

/-- The square-root formulation of Lemma 5.11. -/
theorem full_trace_eq_sqrt_min (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    Real.sqrt (sInf (fullDualCosts g T)) = S.trace := by
  rw [(full_cost_minimum hs hsq).csInf_eq, Real.sqrt_sq hs.trace_nonneg]

end LeanOCO.Chapter05
