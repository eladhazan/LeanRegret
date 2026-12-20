module

public import LeanOptML.LeastSquares
public import LeanOptML.Preconditioner
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Second-order methods, exercises 10.1–10.3

A real Hilbert space covers the Euclidean setting of the notes. The first
iterate has index zero. The adjoint specializes to matrix transpose.
-/

set_option autoImplicit false
noncomputable section
namespace OptMLSolutions.SecondOrder

open LeanOptML.Chapter10 LeanOptimization
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section LeastSquares

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] (A : E →L[ℝ] F) (b : F)

/-- The least-squares objective. -/
def loss (x : E) : ℝ := ‖A x - b‖ ^ 2 / 2

/-- The Gram operator is the constant Hessian. -/
def gram : E →L[ℝ] E := (ContinuousLinearMap.adjoint A).comp A

/-- Exercise 10.1. Differentiate the squared norm of the affine residual. -/
theorem loss_gradient (x : E) :
    HasGradientAt (loss A b) (ContinuousLinearMap.adjoint A (A x - b)) x := by
  have h := ((A.hasFDerivAt (x := x)).sub_const b).norm_sq.const_smul (1/2 : ℝ)
  have hl : loss A b = (1/2 : ℝ) • (fun y => ‖A y - b‖ ^ 2) := by
    funext y
    simp only [loss, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hl, hasGradientAt_iff_hasFDerivAt]
  apply h.congr_fderiv
  ext y
  rw [InnerProductSpace.toDual_apply_apply, A.adjoint_inner_left]
  simp [smul_eq_mul, inner_sub_left]

/-- Differentiate the gradient, retaining the constant Gram operator. -/
theorem loss_hessian (x : E) : HasFDerivAt (∇ (loss A b)) (gram A) x := by
  rw [gradient_eq (loss_gradient A b)]
  exact (ContinuousLinearMap.adjoint A).hasFDerivAt.comp x (A.hasFDerivAt.sub_const b)

/-- The two Moore–Penrose identities used here are HJH = H and symmetry
of HJ. No full-rank condition is needed on A. -/
theorem newton_optimal (J : E →ₗ[ℝ] E)
    (hJ : ∀ v, gram A (J (gram A v)) = gram A v)
    (hs : ∀ v w, inner ℝ (gram A (J v)) w = inner ℝ v (gram A (J w)))
    (x y : E) : loss A b (x - J (∇ (loss A b) x)) ≤ loss A b y := by
  rw [(loss_gradient A b x).gradient]
  exact least_squares_newton (A := A.toLinearMap)
    (B := (ContinuousLinearMap.adjoint A).toLinearMap) (P := J)
    (fun v w => (A.adjoint_inner_right v w).symm) hJ hs b x y

/-- The starting point contributes only a vector annihilated by A. -/
theorem newton_kernel (J : E →ₗ[ℝ] E)
    (hJ : ∀ v, gram A (J (gram A v)) = gram A v) (x : E) :
    x - J (∇ (loss A b) x) = J (ContinuousLinearMap.adjoint A b) + (x - J (gram A x)) ∧
      A (x - J (gram A x)) = 0 := by
  constructor
  · rw [(loss_gradient A b x).gradient, map_sub, map_sub]
    change x - (J (gram A x) - _) = _
    abel
  · apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← real_inner_self_eq_norm_sq, ← A.adjoint_inner_right]
    change inner ℝ _ (gram A (x - J (gram A x))) = _
    rw [map_sub, hJ, sub_self, inner_zero_right]

end LeastSquares

section Variables

variable {A : E ≃L[ℝ] E} {f : E → ℝ}

/-- The inverse of a symmetric isomorphism is symmetric. -/
theorem inverse_symmetric (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (u v : E) :
    inner ℝ (A.symm u) v = inner ℝ u (A.symm v) := by
  simpa only [A.apply_symm_apply] using (hs (A.symm u) (A.symm v)).symm

variable [CompleteSpace E]

/-- Exercise 10.2. The chain rule supplies the first inverse. -/
theorem gradient_change (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hf : Differentiable ℝ f) (y : E) :
    HasGradientAt (f ∘ A.symm) (A.symm (∇ f (A.symm y))) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  apply ((hf (A.symm y)).hasGradientAt.hasFDerivAt.comp y A.symm.hasFDerivAt).congr_fderiv
  ext w
  exact (inverse_symmetric hs _ w).symm

/-- Transforming the iterates supplies the second inverse. The equivalence
holds for time-varying step sizes as well as a constant step size. -/
theorem update_iff (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hf : Differentiable ℝ f) (η : ℕ → ℝ) (x : ℕ → E) :
    (∀ t, A (x (t+1)) = A (x t) - η t • ∇ (f ∘ A.symm) (A (x t))) ↔
    (∀ t, x (t+1) = x t - η t • A.symm (A.symm (∇ f (x t)))) := by
  apply forall_congr'
  intro t
  rw [(gradient_change hs hf _).gradient, A.symm_apply_apply, ← A.injective.eq_iff
    (a := x (t+1)), map_sub, map_smul, A.apply_symm_apply]


/-- Given the common initialization, either update determines both coordinate
descriptions. -/
theorem iterates_correspond (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hf : Differentiable ℝ f) {η : ℕ → ℝ} {x y : ℕ → E} (h₀ : y 0 = A (x 0))
    (hx : ∀ t, x (t+1) = x t - η t • A.symm (A.symm (∇ f (x t))))
    (hy : ∀ t, y (t+1) = y t - η t • ∇ (f ∘ A.symm) (y t)) (t : ℕ) :
    y t = A (x t) := by
  induction t with
  | zero => exact h₀
  | succ t ih => rw [hy, ih, (update_iff hs hf η x).mpr hx t]

end Variables

section Curvature

variable {A : E ≃L[ℝ] E} {P : E →ₗ[ℝ] E} {K : Set E} {f : E → ℝ}
  {g : E → E}

/-- Exercise 10.3. Take A to be the symmetric square root of P.
Along every direction w in the transformed coordinates, the P-energy
of its preimage is exactly the ordinary squared norm of w. -/
theorem normalized_hessian (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hsq : ∀ u, P u = A (A u)) (h : HessianComparison K f g P) :
    HessianComparison (A.symm ⁻¹' K) (f ∘ A.symm)
      (fun z => A.symm (g (A.symm z))) LinearMap.id := by
  refine ⟨h.convex.linear_preimage A.symm.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · intro z w t ht
    change A.symm (z + t • w) ∈ K at ht
    rw [map_add, map_smul] at ht
    simpa only [Function.comp_apply, map_add, map_smul, inverse_symmetric hs]
      using h.grad (A.symm z) (A.symm w) t ht
  · intro z w t ht
    change A.symm (z + t • w) ∈ K at ht
    rw [map_add, map_smul] at ht
    obtain ⟨c,hc,hl,hu⟩ := h.hess (A.symm z) (A.symm w) t ht
    have he : inner ℝ (P (A.symm w)) (A.symm w) = inner ℝ w w := by
      rw [hsq, A.apply_symm_apply, hs, A.apply_symm_apply]
    rw [he] at hl hu
    refine ⟨c, ?_, hl, hu⟩
    simpa only [map_add, map_smul, inverse_symmetric hs] using hc

/-- The lower and upper quadratic models on transformed coordinates
have constants 1/2 and 2 respectively. -/
theorem normalized_models (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hsq : ∀ u, P u = A (A u)) (h : HessianComparison K f g P)
    {z w : E} (hz : A.symm z ∈ K) (hw : A.symm w ∈ K) :
    let F := f ∘ A.symm
    let p := A.symm (g (A.symm z))
    F z + inner ℝ p (w-z) + ‖w-z‖ ^ 2 / 4 ≤ F w ∧
    F w ≤ F z + inner ℝ p (w-z) + ‖w-z‖ ^ 2 := by
  simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq] using
    (normalized_hessian hs hsq h).models (x := z) (y := w) hz hw

/-- Apply the ordinary gradient descent estimate to z = A x. The map
A takes the original step exactly to the half step on the new objective. -/
theorem normalized_step (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hsq : ∀ u, P u = A (A u)) (h : HessianComparison K f g P)
    {x u : E} (hx : x ∈ K) (hu : u ∈ K)
    (hy : x - (1/2 : ℝ) • A.symm (A.symm (g x)) ∈ K) :
    f (x - (1/2 : ℝ) • A.symm (A.symm (g x))) - f u ≤ (3/4) * (f x - f u) := by
  let y := x - (1/2 : ℝ) • A.symm (A.symm (g x))
  have step : A y = A x - (1/2 : ℝ) • A.symm (g x) := by
    unfold y
    rw [map_sub, map_smul, A.apply_symm_apply]
  have low := (normalized_models hs hsq h (z := A x) (w := A u)
    (by simpa only [A.symm_apply_apply] using hx) (by simpa only [A.symm_apply_apply] using hu)).1
  have up := (normalized_models hs hsq h (z := A x) (w := A y)
    (by simpa only [A.symm_apply_apply] using hx) (by simpa only [A.symm_apply_apply] using hy)).2
  simp only [Function.comp_apply, A.symm_apply_apply] at low up
  have result := Preconditioned.exact_step (f := f ∘ A.symm) (P := LinearMap.id)
    (x := A x) (u := A u) (y := A y) (g := A.symm (g x)) (p := A.symm (g x))
    (fun v => by rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    (fun _ _ => rfl) rfl
    (by simpa only [Function.comp_apply, A.symm_apply_apply, LinearMap.id_apply,
       real_inner_self_eq_norm_sq] using low)
    (by simpa only [Function.comp_apply, A.symm_apply_apply, LinearMap.id_apply,
       real_inner_self_eq_norm_sq] using up) step
  simpa only [Function.comp_apply, A.symm_apply_apply] using result

/-- Lemma 10.7. The same Hessian comparison gives a geometric contraction
and both the stronger and the stated exponential bounds. Only the iterates
up to T and the minimizer need to lie in K. -/
theorem preconditioned_bounds (hs : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hsq : ∀ u, P u = A (A u)) (h : HessianComparison K f g P)
    {x u : E} {T : ℕ} (hu : u ∈ K) (hmin : ∀ a ∈ K, f u ≤ f a)
    (hm : ∀ t ≤ T, preconditioned (fun v => A.symm (A.symm v)) g x t ∈ K) :
    let gap := f (preconditioned (fun v => A.symm (A.symm v)) g x T) - f u
    gap ≤ (f x - f u) * (3/4)^T ∧
    gap ≤ (f x - f u) * Real.exp (-(T:ℝ)/4) ∧
    gap ≤ (f x - f u) * Real.exp (-(T:ℝ)/8) := by
  let solve : E → E := fun v => A.symm (A.symm v)
  let a := preconditioned solve g x
  have hstep (t : ℕ) (ht : t < T) : f (a (t+1)) - f u ≤ (3/4) * (f (a t) - f u) :=
    normalized_step hs hsq h (hm t ht.le) hu (hm (t+1) ht)
  have init : f u ≤ f x := hmin _ (hm 0 (Nat.zero_le _))
  have he := Preconditioned.exact_exp_rate (a := a) init hstep
  refine ⟨Preconditioned.exact_rate hstep, he, he.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) T]))
    (sub_nonneg.mpr init)

end Curvature
end OptMLSolutions.SecondOrder
