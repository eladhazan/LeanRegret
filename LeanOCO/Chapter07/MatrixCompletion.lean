module

public import LeanOCO.Chapter07.MatrixLoss
public import LeanOCO.Chapter07.MatrixOracle
public import LeanOCO.Chapter07.Offline

/-!
# Algorithm 26 on the fixed-trace hull

The linear oracle can use any unit maximizer of the Rayleigh form of
the negative gradient. `exists_matrix_oracle` gives such a choice in
nonzero dimension. No spectral gap or unique maximizer is needed.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Lemmata.FrankWolfe.Hilbert
open scoped Gradient

variable {ι : Type*} [Fintype ι] {k : ℝ} (Ω : Finset (ι × ι)) (M : FrobeniusMatrix ι)
variable (v : FrobeniusMatrix ι → EuclideanSpace ℝ ι)

/-- The update in Algorithm 26 with any step size. The input of `v` is
the gradient, and the Rayleigh maximization uses its negative. -/
theorem matrix_step (hk : 0 ≤ k) (X : FrobeniusMatrix ι) (η : ℝ) :
    fwStep (fun g => traceAtom k (v g)) (observedLoss Ω M) X η =
      X + η • (outerSquare (Real.sqrt k • v (observedGrad Ω M X)) - X) := by
  rw [fwStep, (observedLoss_hasGradientAt Ω M X).gradient, traceAtom_eq_outerSquare hk]

/-- Iterates of Algorithm 26 with the schedule of Algorithm 25. This
schedule allows full steps, including the initial step of weight one. -/
noncomputable def matrixCompletion (k : ℝ) (X : FrobeniusMatrix ι) : ℕ → FrobeniusMatrix ι :=
  conditionalGradient (fun g => traceAtom k (v g)) (observedLoss Ω M) X

theorem matrixCompletion_succ (hk : 0 ≤ k) (X : FrobeniusMatrix ι) (t : ℕ) :
    matrixCompletion Ω M v k X (t + 1) =
      let Y := matrixCompletion Ω M v k X t
      Y + fwWeight t • (outerSquare (Real.sqrt k • v (observedGrad Ω M Y)) - Y) := by
  simp only [matrixCompletion, conditionalGradient, fwIterates, matrix_step Ω M v hk]

/-- Applied to the masked least-squares objective, Theorem 7.1 gives
a dimension-independent error bound against every point of the hull. -/
theorem matrixCompletion_rate (hk : 0 ≤ k)
    (hv : ∀ g, ‖v g‖ = 1 ∧ ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 →
      rayleigh (-g) w ≤ rayleigh (-g) (v g))
    {X U : FrobeniusMatrix ι} (hx : X ∈ traceHull ι k) (hu : U ∈ traceHull ι k)
    {T : ℕ} (hT : 0 < T) :
    matrixCompletion Ω M v k X T ∈ traceHull ι k ∧
    observedLoss Ω M (matrixCompletion Ω M v k X T) - observedLoss Ω M U ≤
      4 * k ^ 2 / ((T : ℝ) + 1) := by
  have ho : IsLinearMinimizationOracle (traceHull ι k) (fun g => traceAtom k (v g)) :=
    fun g => matrix_oracle hk (hv g).1 (hv g).2
  have hc := traceHull_convex ι k
  refine ⟨conditionalGradient_mem hc ho hx T, ?_⟩
  have hd : ∀ a ∈ traceHull ι k, ∀ b ∈ traceHull ι k, ‖a - b‖ ≤ Real.sqrt 2 * k :=
    fun _ ha _ hb => traceHull_diameter hk ha hb
  have h := conditionalGradient_rate_on (f := observedLoss Ω M) hc ho hd zero_le_one
    (by
      intro a _ b _
      rw [(observedLoss_hasGradientAt Ω M a).gradient]
      exact observedLoss_first_order Ω M a b)
    (by
      intro a _ b _
      rw [(observedLoss_hasGradientAt Ω M a).gradient]
      exact observedLoss_smooth Ω M a b) hx hu hT
  exact h.trans_eq (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring)

end LeanOCO.Chapter07
