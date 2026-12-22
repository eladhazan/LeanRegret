module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A counterexample to the printed burn-in time

Hazan and Singh, *Introduction to Online Control*, Theorem 12.5.
Take full observation, zero gain, and an initial error of Euclidean norm one.
Even with a stable diagonalization the error can exceed four in a single
step. For tolerance two the proposed time threshold vanishes for every Q.
The corrected sufficient condition is proved in `FiniteMemory.burn_in`.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.BurnIn

open Matrix
noncomputable section

/-- A non-normal error transition. The observation map is the identity and
the observer gain is zero, so the pair is observable and A − LC equals A. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4; 0, 1 / 2]

def H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 8; 0, 1]

def J : Matrix (Fin 2) (Fin 2) ℝ := !![1, -8; 0, 1]

def initial : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Explicit inverse eigenbasis and diagonal eigenvalues 0, 1/2. -/
theorem stable_diagonalization :
    H * J = 1 ∧ J * H = 1 ∧
      A = H * diagonal ![0, (1 : ℝ) / 2] * J ∧
      ∀ i : Fin 2, |(![0, (1 : ℝ) / 2]) i| < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, H, J, one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, H, J, one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, H, J, A, diagonal_apply, vecMul, dotProduct]
  · intro i
    fin_cases i <;> norm_num

/-- The time t = 1 satisfies the printed sufficient condition with ε = 2
regardless of the eigenbasis conditioning, yet the error exceeds ε. -/
theorem counterexample (Q : ℝ) :
    Q * Real.log ((1 + ‖initial‖) / 2) ≤ 1 ∧
      2 < ‖A.toEuclideanLin initial‖ := by
  have norm : ‖initial‖ = 1 := by
    norm_num [EuclideanSpace.norm_eq, initial, Fin.sum_univ_two]
  constructor
  · norm_num [norm]
  · rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    norm_num [A, initial, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      Fin.sum_univ_two]

end

end LeanOptimization.OnlineControl.BurnIn
