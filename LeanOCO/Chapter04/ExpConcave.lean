module

public import LeanOCO.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul
public import LeanOptimization.SecondOrder.OnlineCurvature

/-!
# Exp-concavity and curvature along the gradient

Definition 4.1 and Lemmas 4.2–4.3 of Hazan, *Introduction to Online Convex
Optimization*, §4.2 (arXiv:1909.05207v3). The lower bound holds both for a supporting
subgradient on the domain and for a derivative along a comparison chord.
-/

@[expose] public section

namespace LeanOCO.Chapter04

/-- Scalar logarithm estimate in Lemma 4.3. The upper endpoint is open
because the argument of the logarithm must be positive. -/
theorem log_one_sub_quadratic {z : ℝ} (hl : -1 ≤ z) (hu : z < 1) :
    Real.log (1 - z) ≤ -z - z ^ 2 / 4 :=
  LeanOptimization.OnlineNewton.log_one_sub_quadratic hl hu

variable {ι : Type*} [Fintype ι]

/-- Definition 4.1. The exponential transform is concave on the feasible set. -/
def ExpConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) (α : ℝ) (f : E → ℝ) : Prop :=
  LeanOptimization.OnlineNewton.ExpConcaveOn K α f

variable {K : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {x y g : ι → ℝ} {α γ G D : ℝ}

/-- The tangent bound to the exponential transform along the comparison chord. -/
theorem ExpConcaveOn.tangent (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0) :
    Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)) :=
  LeanOptimization.OnlineNewton.ExpConcaveOn.tangent hc hy hx hd

open Filter Topology

/-- A supporting subgradient of the loss gives a supporting plane from above
for its exponential transform. This includes nonsmooth boundary points. -/
theorem ExpConcaveOn.tangent_of_subgradient (hc : ExpConcaveOn K α f)
    (hy : y ∈ K) (hx : x ∈ K) (ha : 0 < α)
    (hs : ∀ z ∈ K, f y + g ⬝ᵥ (z - y) ≤ f z) :
    Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)) :=
  LeanOptimization.OnlineNewton.ExpConcaveOn.tangent_of_subgradient hc hy hx ha hs

/-- A derivative along a feasible chord supplies the supporting inequality. -/
theorem ExpConcaveOn.support_of_deriv (hc : ExpConcaveOn K α f)
    (hy : y ∈ K) (hx : x ∈ K) (ha : 0 < α)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0) :
    f y + g ⬝ᵥ (x - y) ≤ f x :=
  LeanOptimization.OnlineNewton.ExpConcaveOn.support_of_deriv hc hy hx ha hd

/-- Lemma 4.3 for any chosen subgradient on the feasible set. -/
theorem expConcave_lower_of_subgradient (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hs : ∀ z ∈ K, f y + g ⬝ᵥ (z - y) ≤ f z)
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 :=
  LeanOptimization.OnlineNewton.expConcave_lower_of_subgradient hc hy hx hs hb hγ ha hscale

/-- Lemma 4.3 when only the derivative toward the comparator is known. -/
theorem expConcave_lower (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0)
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 :=
  LeanOptimization.OnlineNewton.expConcave_lower hc hy hx hd hb hγ ha hscale

/-- On an open interval the sign of the second derivative of the transformed
function is exactly the required scalar curvature condition. -/
private theorem exp_concave_line_iff {S : Set ℝ} {a b c : ℝ → ℝ}
    (hS : Convex ℝ S) (ho : IsOpen S) (hα : 0 < α)
    (ha : ∀ t ∈ S, HasDerivAt a (b t) t) (hb : ∀ t ∈ S, HasDerivAt b (c t) t) :
    ConcaveOn ℝ S (fun t => Real.exp (-α * a t)) ↔ ∀ t ∈ S, α * b t ^ 2 ≤ c t := by
  let F := fun t => Real.exp (-α * a t)
  let F' := fun t => F t * (-α * b t)
  let F'' := fun t => F t * α * (α * b t ^ 2 - c t)
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt F (F' t) t :=
    ((ha t ht).const_mul (-α)).exp
  have hd' (t : ℝ) (ht : t ∈ S) : HasDerivAt F' (F'' t) t := by
    convert (hd t ht).fun_mul ((hb t ht).const_mul (-α)) using 1
    unfold F'' F'
    ring
  have hsign (t : ℝ) : F'' t ≤ 0 ↔ α * b t ^ 2 ≤ c t := by
    have hp : 0 < F t * α := mul_pos (Real.exp_pos _) hα
    rw [show F'' t = F t * α * (α * b t ^ 2 - c t) from rfl, ← mul_zero (F t * α),
      mul_le_mul_iff_right₀ hp, sub_nonpos]
  constructor
  · intro hc t ht
    have hm : AntitoneOn (deriv F) S :=
      hc.antitoneOn_deriv (fun u hu => (hd u hu).differentiableAt)
    have hm' : AntitoneOn F' S := by
      intro u hu v hv huv
      rw [← (hd u hu).deriv, ← (hd v hv).deriv]
      exact hm hu hv huv
    apply (hsign t).mp
    rw [← (hd' t ht).deriv, ← derivWithin_of_isOpen ho ht]
    exact hm'.derivWithin_nonpos
  · intro h
    exact concaveOn_of_hasDerivWithinAt2_nonpos hS
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hsign t).mpr (h t (interior_subset ht)))

open scoped Matrix

/-- Lemma 4.2 as an equivalence on an open convex domain. The assumptions
describe the first and second derivatives along each line. The Hessian
inequality is stated through its quadratic form in every direction. -/
theorem expConcave_iff_hessian {grad : (ι → ℝ) → ι → ℝ}
    {H : (ι → ℝ) → Matrix ι ι ℝ} (hK : Convex ℝ K) (ho : IsOpen K) (hα : 0 < α)
    (hd : ∀ x v : ι → ℝ, ∀ t : ℝ, x + t • v ∈ K →
      HasDerivAt (fun s : ℝ => f (x + s • v)) (grad (x + t • v) ⬝ᵥ v) t)
    (hd' : ∀ x v : ι → ℝ, ∀ t : ℝ, x + t • v ∈ K →
      HasDerivAt (fun s : ℝ => grad (x + s • v) ⬝ᵥ v) (v ⬝ᵥ (H (x + t • v) *ᵥ v)) t) :
    ExpConcaveOn K α f ↔ ∀ x ∈ K, ∀ v, α * (grad x ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (H x *ᵥ v) := by
  let L : (ι → ℝ) → (ι → ℝ) → ℝ →ᵃ[ℝ] (ι → ℝ) := fun x v => AffineMap.lineMap x (x + v)
  have hL (x v : ι → ℝ) (t : ℝ) : L x v t = x + t • v := by
    simp [L, AffineMap.lineMap_apply_module', add_comm]
  have hline (x v : ι → ℝ) :
      ConcaveOn ℝ (L x v ⁻¹' K) ((fun z => Real.exp (-α * f z)) ∘ L x v) ↔
      ∀ t ∈ L x v ⁻¹' K, α * (grad (L x v t) ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (H (L x v t) *ᵥ v) := by
    refine exp_concave_line_iff (a := fun t => f (L x v t))
      (b := fun t => grad (L x v t) ⬝ᵥ v) (c := fun t => v ⬝ᵥ (H (L x v t) *ᵥ v))
      (hK.affine_preimage (L x v)) (ho.preimage AffineMap.lineMap_continuous) hα ?_ ?_
    · intro t ht
      simp only [Set.mem_preimage, hL] at ht ⊢
      exact hd x v t ht
    · intro t ht
      simp only [Set.mem_preimage, hL] at ht ⊢
      exact hd' x v t ht
  unfold ExpConcaveOn LeanOptimization.OnlineNewton.ExpConcaveOn
  constructor
  · intro hc x hx v
    simpa [hL] using (hline x v).mp (hc.comp_affineMap (L x v)) 0 (by simpa [hL] using hx)
  · intro h
    refine ⟨hK, ?_⟩
    intro x hx y hy a b ha hb hab
    have hc := (hline x (y - x)).mpr (fun t ht => h _ ht (y - x))
    have hh := hc.2 (x := 0) (y := 1) (by simpa [hL] using hx) (by simpa [hL] using hy) ha hb hab
    have he : x + b • (y - x) = a • x + b • y := by
      rw [show a = 1 - b from eq_sub_of_add_eq hab, sub_smul, one_smul, smul_sub]
      abel
    simpa [Function.comp_def, hL, he] using hh

end LeanOCO.Chapter04
