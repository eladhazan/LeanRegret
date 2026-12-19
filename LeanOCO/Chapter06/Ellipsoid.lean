module

public import LeanOCO.Chapter06.Isotropy
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Ellipsoidal sampling

Hazan, *Introduction to Online Convex Optimization*, Corollary 6.8.
Changing variables by an invertible linear map transforms gradients by
the inverse adjoint. The simpler inverse in the printed formula works
for a self-adjoint map, as in the SCRIBLE application. A quarter turn
in the real plane shows why the distinction matters.
-/

@[expose] public section

noncomputable section

namespace LeanOCO.Chapter06.Ellipsoid

open MeasureTheory Metric LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃L[ℝ] E) {f : E → ℝ}
local notation "dim" => Module.finrank ℝ

/-- Uniform averaging over the image of the unit ball under A. -/
def smooth (f : E → ℝ) (x : E) : ℝ :=
  (∫ v in closedBall (0 : E) 1, f (x + A v) ∂μ) / μ.real (closedBall (0 : E) 1)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem smooth_eq (f : E → ℝ) :
    smooth μ A f = ballSmooth μ 1 (f ∘ A) ∘ A.symm := by
  funext x
  rw [Function.comp_apply, ballSmooth_center]
  simp only [Function.comp_apply, map_add, A.apply_symm_apply, smooth]

/-- Corollary 6.8 with the inverse transpose for arbitrary invertible A. -/
theorem gradient (hf : Continuous f) (x : E) :
    HasGradientAt (smooth μ A f)
      (∫ u, ((dim E : ℝ) * f (x + A (u : E))) •
        ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap (u : E) ∂uniformSphere μ) x := by
  let L := ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap
  let G := fun u : sphere (0 : E) 1 => ((dim E : ℝ) * f (x + A (u : E))) • (u : E)
  have hc : Continuous G := by unfold G; fun_prop
  have hi : Integrable G (uniformSphere μ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint := L.integral_comp_comm hi
  simp only [G, map_smul] at hint
  have h := sphere_gradient μ one_pos (hf.comp A.continuous) (A.symm x)
  simp only [Function.comp_apply, map_add, A.apply_symm_apply, div_one, one_smul] at h
  have he (v : E) : InnerProductSpace.toDual ℝ E (L v) =
      (InnerProductSpace.toDual ℝ E v).comp A.symm.toContinuousLinearMap := by
    ext z
    exact ContinuousLinearMap.adjoint_inner_left A.symm.toContinuousLinearMap z v
  rw [smooth_eq, hint, hasGradientAt_iff_hasFDerivAt, he]
  exact h.hasFDerivAt.comp x A.symm.hasFDerivAt

/-- Symmetry of the inverse suffices for the inverse-only formula. -/
theorem gradient_symmetric (hf : Continuous f)
    (hA : ∀ a b, inner ℝ (A.symm a) b = inner ℝ a (A.symm b)) (x : E) :
    HasGradientAt (smooth μ A f)
      (∫ u, ((dim E : ℝ) * f (x + A (u : E))) • A.symm (u : E) ∂uniformSphere μ) x := by
  have he (v : E) : ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap v = A.symm v := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (hA v w).symm
  simpa only [he] using gradient μ A hf x

omit [Nontrivial E] in
/-- Smoothing a linear loss adds a constant, so its gradient is unchanged. -/
theorem linear_gradient (c x : E) :
    HasGradientAt (smooth μ A (fun z => inner ℝ c z)) c x := by
  let w := ContinuousLinearMap.adjoint A.toContinuousLinearMap c
  have he : (fun z => inner ℝ c z) ∘ A = fun v => inner ℝ w v + 0 := by
    funext v
    rw [add_zero, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have h := (ballSmooth_affine_gradient μ w 0 (A.symm x)).hasFDerivAt.comp x A.symm.hasFDerivAt
  have hd : (InnerProductSpace.toDual ℝ E w).comp A.symm.toContinuousLinearMap =
      InnerProductSpace.toDual ℝ E c := by
    ext z
    change inner ℝ w (A.symm z) = inner ℝ c z
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  rw [smooth_eq, he, hasGradientAt_iff_hasFDerivAt, ← hd]
  exact h

/-- The expected value of the estimator for a linear loss. -/
theorem linear_unbiased (c x : E) :
    (∫ u, ((dim E : ℝ) * inner ℝ c (x + A (u : E))) •
      ContinuousLinearMap.adjoint A.symm.toContinuousLinearMap (u : E) ∂uniformSphere μ) = c :=
  (gradient μ A (show Continuous (fun z => inner ℝ c z) by fun_prop) x).unique
    (linear_gradient μ A c x)

/-- The sampling map in Algorithm 24 is symmetric. -/
theorem symmetric_linear_unbiased
    (hA : ∀ a b, inner ℝ (A.symm a) b = inner ℝ a (A.symm b)) (c x : E) :
    (∫ u, ((dim E : ℝ) * inner ℝ c (x + A (u : E))) •
      A.symm (u : E) ∂uniformSphere μ) = c :=
  (gradient_symmetric μ A (show Continuous (fun z => inner ℝ c z) by fun_prop) hA x).unique
    (linear_gradient μ A c x)


/-- A quarter turn in the plane, represented by multiplication by i. -/
def quarterTurn : ℂ ≃L[ℝ] ℂ where
  toFun z := Complex.I * z
  invFun z := -Complex.I * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp [mul_left_comm]
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem quarterTurn_adjoint (v : ℂ) :
    ContinuousLinearMap.adjoint quarterTurn.symm.toContinuousLinearMap v =
      -(quarterTurn.symm v) := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ v (-Complex.I * w) = inner ℝ (-(-Complex.I * v)) w
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

/-- On the real plane take A to be a quarter turn, and take f to be
the first coordinate. At the origin the printed estimator averages to
the negative of the true gradient. -/
theorem printed_counterexample :
    HasGradientAt (smooth volume quarterTurn (fun z => inner ℝ (1 : ℂ) z)) 1 0 ∧
    (∫ u : sphere (0 : ℂ) 1, ((dim ℂ : ℝ) * inner ℝ (1 : ℂ) (0 + quarterTurn (u : ℂ))) •
      quarterTurn.symm (u : ℂ) ∂uniformSphere volume) = -1 ∧ (-1 : ℂ) ≠ 1 := by
  refine ⟨linear_gradient volume quarterTurn 1 0, ?_, by norm_num⟩
  have h := linear_unbiased volume quarterTurn 1 0
  simp only [quarterTurn_adjoint, smul_neg, integral_neg] at h
  exact neg_eq_iff_eq_neg.mp h

end LeanOCO.Chapter06.Ellipsoid
