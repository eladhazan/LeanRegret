module

public import LeanOptimization.OnlineControl.Quadratic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The covariance term in finite-horizon LQR

Hazan and Singh, *Introduction to Online Control*, Theorem 5.2.
The coordinate-free integral in the Bellman recursion is the trace of the
product of the quadratic cost matrix and the covariance of the disturbance.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Quadratic

open MeasureTheory Finset

noncomputable section

variable {X U ι : Type*} [AddCommGroup X] [Module ℝ X] [MeasurableSpace X]
    [AddCommGroup U] [Module ℝ U] {μ : Measure X} (b : Module.Basis ι ℝ X)

/-- The matrix of a bilinear form in the given basis. -/
def formMatrix (P : Form X) : Matrix ι ι ℝ := Matrix.of fun i j => P (b i) (b j)

/-- For centered noise these second moments are the covariance matrix. -/
def secondMoment (μ : Measure X) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ w, b.coord i w * b.coord j w ∂μ

variable [Fintype ι]

omit [MeasurableSpace X] in
private theorem expand_form (P : Form X) (w : X) :
    P w w = ∑ i, ∑ j, P (b i) (b j) * (b.coord j w * b.coord i w) := by
  conv_lhs => rw [← b.sum_repr w]
  rw [LinearMap.map_sum₂]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, mul_sum]
  simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply]
  exact sum_congr rfl fun j _ => by ring

/-- Zero coordinate means and finite first and second moments suffice for the
coordinate-free hypotheses in the Bellman proof. -/
theorem Centered.of_coordinates
    (first : ∀ i, Integrable (b.coord i) μ)
    (mean : ∀ i, (∫ w, b.coord i w ∂μ) = 0)
    (second : ∀ i j, Integrable (fun w => b.coord i w * b.coord j w) μ) :
    Centered μ := by
  have lin (l : Module.Dual ℝ X) :
      (fun w => l w) = fun w => ∑ i, b.coord i w * l (b i) := by
    funext w
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  constructor
  · intro l
    change Integrable (fun w => l w) μ
    rw [lin l]
    exact integrable_finsetSum _ fun i _ => (first i).mul_const _
  · intro l
    rw [lin l, integral_finsetSum _ (fun i _ => (first i).mul_const (l (b i)))]
    simp only [integral_mul_const, mean, zero_mul, sum_const_zero]
  · intro P
    simp_rw [expand_form b P]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (second j i).const_mul _

/-- Entrywise expansion proves the trace identity without assuming independent
coordinates or Gaussian noise. -/
theorem quadratic_trace (h : Centered μ) (P : Form X) :
    (∫ w, P w w ∂μ) = Matrix.trace (formMatrix b P * secondMoment b μ) := by
  have term (i j : ι) :
      Integrable (fun w => P (b i) (b j) * (b.coord j w * b.coord i w)) μ :=
    (h.square ((b.coord j).smulRight (b.coord i))).const_mul _
  simp_rw [expand_form b P]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => term i j))]
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => term i j), Matrix.diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

/-- Theorem 5.2 with the explicit scalar recursion. Here n counts the stages
remaining, so the terminal value has index zero. -/
theorem finite_lqr_covariance [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (h : Centered μ) (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) {Q : Form X} {R : Form U}
    (hq : PSD Q) (hr : PD R) :
    ∃ (P : ℕ → Form X) (c : ℕ → ℝ) (G : ℕ → X →ₗ[ℝ] U),
      c 0 = 0 ∧
      (∀ n, c (n+1) = c n + Matrix.trace (formMatrix b (P n) * secondMoment b μ)) ∧
      ∀ T, PSD (P T) ∧ Admissible μ A B Q R (fun n => G n) T ∧
        (∀ x, cost μ A B Q R (fun n => G n) T x = P T x x + c T) ∧
        (∀ π, Admissible μ A B Q R π T → ∀ x, P T x x + c T ≤ cost μ A B Q R π T x) := by
  obtain ⟨P, c, G, opt⟩ := finite_lqr h A B hq hr
  have zero (n : ℕ) : c n = cost μ A B Q R (fun i => G i) n 0 := by
    simpa using ((opt n).2.2.1 0).symm
  refine ⟨P, c, G, (zero 0).trans rfl, ?_, opt⟩
  intro n
  rw [zero (n+1), cost, ← quadratic_trace b h]
  simp only [map_zero, add_zero, zero_add, (opt n).2.2.1]
  simpa using (average_step h (P n) 0 (c n)).2

end

end LeanOptimization.OnlineControl.Quadratic
