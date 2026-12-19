module

public import LeanOCO.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# Matrix completion on observed entries

Hazan, *Introduction to Online Convex Optimization*, §§7.2–7.3.1.
In (7.1) the loss is half the sum of squared residuals, without averaging.
The matrix space is Euclidean on pairs of indices, so its norm is Frobenius.
The set `Ω` records observed entries. The target `M` can have arbitrary
real entries, and all values outside `Ω` are ignored.
-/

@[expose] public section

namespace LeanOCO.Chapter07

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Objective in (7.1) on an arbitrary rectangular matrix. -/
noncomputable def observedLoss (Ω : Finset (ι × κ)) (M X : EuclideanSpace ℝ (ι × κ)) : ℝ :=
  1 / 2 * ∑ i ∈ Ω, (X i - M i) ^ 2

/-- Masked residual in (7.3). -/
noncomputable def observedGrad (Ω : Finset (ι × κ)) (M X : EuclideanSpace ℝ (ι × κ)) :
    EuclideanSpace ℝ (ι × κ) := by
  classical
  exact WithLp.toLp 2 (fun i => if i ∈ Ω then X i - M i else 0)

variable (Ω : Finset (ι × κ)) (M X Y : EuclideanSpace ℝ (ι × κ))

/-- The Frobenius pairing only sees entries in the mask. -/
theorem observedGrad_inner :
    inner ℝ (observedGrad Ω M X) Y = ∑ i ∈ Ω, (X i - M i) * Y i := by
  classical
  rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ Ω)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [observedGrad, hi, RCLike.inner_apply, mul_comm]
  · intro i _ hi
    simp [observedGrad, hi]

/-- Exact error of the linear approximation for the observed squared loss. -/
theorem observedLoss_expansion :
    observedLoss Ω M Y = observedLoss Ω M X + inner ℝ (observedGrad Ω M X) (Y - X)
      + 1 / 2 * ∑ i ∈ Ω, (Y i - X i) ^ 2 := by
  rw [observedGrad_inner]
  unfold observedLoss
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, PiLp.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The subgradient inequality used in the conditional gradient proof. -/
theorem observedLoss_first_order :
    observedLoss Ω M X + inner ℝ (observedGrad Ω M X) (Y - X) ≤ observedLoss Ω M Y := by
  rw [observedLoss_expansion Ω M X Y]
  exact le_add_of_nonneg_right (by positivity)

/-- The upper Taylor bound with smoothness parameter one. -/
theorem observedLoss_smooth :
    observedLoss Ω M Y ≤ observedLoss Ω M X + inner ℝ (observedGrad Ω M X) (Y - X)
      + 1 / 2 * ‖Y - X‖ ^ 2 := by
  rw [observedLoss_expansion Ω M X Y, EuclideanSpace.real_norm_sq_eq]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω)
      (fun i _ _ => sq_nonneg (Y i - X i))) (by norm_num)

/-- The masked residual is the gradient in the Fréchet sense. -/
theorem observedLoss_hasGradientAt :
    HasGradientAt (observedLoss Ω M) (observedGrad Ω M X) X := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds X hε] with Z hZ
  rw [Metric.mem_ball, dist_eq_norm] at hZ
  have hu := observedLoss_smooth Ω M X Z
  have hl := observedLoss_first_order Ω M X Z
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hl])]
  linarith only [hu, mul_le_mul_of_nonneg_right hZ.le (norm_nonneg (Z - X)), sq_nonneg ‖Z - X‖]

/-- Formula (7.3) for each index pair. -/
theorem observedLoss_gradient_apply (i : ι × κ) [Decidable (i ∈ Ω)] :
    gradient (observedLoss Ω M) X i = if i ∈ Ω then X i - M i else 0 := by
  rw [(observedLoss_hasGradientAt Ω M X).gradient]
  by_cases hi : i ∈ Ω <;> simp [observedGrad, hi]

/-- Masking coordinates is nonexpansive in Frobenius norm. -/
theorem observedGrad_nonexpansive :
    ‖observedGrad Ω M X - observedGrad Ω M Y‖ ≤ ‖X - Y‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ Ω
  · simp [observedGrad, hi]
  · simpa [observedGrad, hi] using sq_nonneg (X i - Y i)

/-- Smoothness in the Lipschitz-gradient convention. -/
theorem observedLoss_lipschitz_gradient :
    LipschitzWith 1 (gradient (observedLoss Ω M)) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [dist_eq_norm, dist_eq_norm, (observedLoss_hasGradientAt Ω M A).gradient,
    (observedLoss_hasGradientAt Ω M B).gradient]
  simpa using observedGrad_nonexpansive Ω M A B

/-- Convexity holds on any convex feasible set, independently of the mask. -/
theorem observedLoss_convexOn {K : Set (EuclideanSpace ℝ (ι × κ))} (hK : Convex ℝ K) :
    ConvexOn ℝ K (observedLoss Ω M) := by
  refine ⟨hK, ?_⟩
  intro A _ B _ a b ha hb hab
  let Z := a • A + b • B
  have hA := observedLoss_first_order Ω M Z A
  have hB := observedLoss_first_order Ω M Z B
  rw [inner_sub_right] at hA hB
  have hz : inner ℝ (observedGrad Ω M Z) Z =
      a * inner ℝ (observedGrad Ω M Z) A + b * inner ℝ (observedGrad Ω M Z) B := by
    conv => lhs; arg 2; unfold Z
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change observedLoss Ω M Z ≤ a * observedLoss Ω M A + b * observedLoss Ω M B
  linarith only [mul_le_mul_of_nonneg_left hA ha, mul_le_mul_of_nonneg_left hB hb,
    congrArg (fun r => r * (observedLoss Ω M Z - inner ℝ (observedGrad Ω M Z) Z)) hab, hz]

end LeanOCO.Chapter07
