module

public import LeanOCO.Basic
public import LeanOptimization.Regularization.Leader

/-!
# Bregman projections and lazy mirror descent

Hazan, *Introduction to Online Convex Optimization*, §§5.1 and 5.3–5.4.1
(arXiv:1909.05207v3). Time starts at zero. The gradient map is explicit,
so the algebra works for any supplied dual coordinates. The projection
theorem uses a continuous choice of supporting gradients on the feasible set.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 5.1. The first-order remainder at the base point `y`. -/
noncomputable def bregman (R : E → ℝ) (dR : E → E) (x y : E) : ℝ :=
  R x - R y - inner ℝ (dR y) (x - y)

@[simp] theorem bregman_self (R : E → ℝ) (dR : E → E) (x : E) :
    bregman R dR x x = 0 := by
  simp [bregman]

theorem bregman_nonneg {R : E → ℝ} {dR : E → E} {x y : E}
    (hs : R y + inner ℝ (dR y) (x - y) ≤ R x) : 0 ≤ bregman R dR x y :=
  LeanOptimization.divergence_nonneg hs

/-- The three-point identity in the proof of Theorem 5.6. -/
theorem bregman_three_point (R : E → ℝ) (dR : E → E) (x y z : E) :
    inner ℝ (dR z - dR y) (x - y) =
      bregman R dR x y - bregman R dR x z + bregman R dR y z := by
  simp only [bregman, inner_sub_left, inner_sub_right]
  ring

theorem bregman_add_swap (R : E → ℝ) (dR : E → E) (x y : E) :
    bregman R dR x y + bregman R dR y x = inner ℝ (dR x - dR y) (x - y) := by
  rw [bregman_three_point R dR, bregman_self, sub_zero]

/-- Generalized Pythagorean inequality when `y` is the projection of `z`. -/
theorem bregman_pythagorean {R : E → ℝ} {dR : E → E} {x y z : E}
    (h : 0 ≤ inner ℝ (dR y - dR z) (x - y)) :
    bregman R dR x y + bregman R dR y z ≤ bregman R dR x z :=
  LeanOptimization.projection_pythagorean (R := R) h

/-- A Bregman minimizer satisfies the first-order condition. Along the segment
from the minimizer to a feasible point, use a support at the moving point
and let the step size tend to zero through positive values. -/
theorem bregman_stationary {K : Set E} {R : E → ℝ} {dR : E → E} {x y z : E}
    (hK : Convex ℝ K) (hx : x ∈ K) (hz : z ∈ K)
    (hcont : ContinuousWithinAt dR K x)
    (hsupport : ∀ w ∈ K, R w + inner ℝ (dR w) (x - w) ≤ R x)
    (hmin : ∀ w ∈ K, bregman R dR x y ≤ bregman R dR w y) :
    0 ≤ inner ℝ (dR x - dR y) (z - x) :=
  LeanOptimization.stationary_of_support (R := R) (b := y) hK hx hcont hsupport hmin hz

/-- Generalized Pythagorean inequality directly from the projection property.
The point being projected may be outside the feasible set. -/
theorem bregman_projection_le {K : Set E} {R : E → ℝ} {dR : E → E} {x y z : E}
    (hK : Convex ℝ K) (hx : x ∈ K) (hz : z ∈ K)
    (hcont : ContinuousWithinAt dR K x)
    (hsupport : ∀ w ∈ K, R w + inner ℝ (dR w) (x - w) ≤ R x)
    (hmin : ∀ w ∈ K, bregman R dR x y ≤ bregman R dR w y) :
    bregman R dR z x + bregman R dR x y ≤ bregman R dR z y :=
  bregman_pythagorean (bregman_stationary hK hx hz hcont hsupport hmin)

/-- §5.4.1. A shifted half squared norm gives Euclidean divergence,
independently of the chosen center. -/
theorem bregman_quadratic_center (c x y : E) :
    bregman (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) x y =
      ‖x - y‖ ^ 2 / 2 :=
  LeanOptimization.divergence_sq c x y

theorem bregman_quadratic (x y : E) :
    bregman (fun w : E => ‖w‖ ^ 2 / 2) id x y = ‖x - y‖ ^ 2 / 2 := by
  simpa only [bregman, sub_zero, id_eq] using bregman_quadratic_center (0 : E) x y

theorem bregman_quadratic_projection_iff {K : Set E} (c x y : E) :
    (∀ u ∈ K, bregman (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) x y ≤
      bregman (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) u y) ↔
      (∀ u ∈ K, ‖x - y‖ ≤ ‖u - y‖) := by
  simp only [bregman_quadratic_center, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Algorithm 14, lazy version. The auxiliary point `y t` need not belong to
`K`. We allow all choices of minimizer in the projection. -/
structure IsLazyOMDRun (K : Set E) (R : E → ℝ) (dR : E → E)
    (g x y : ℕ → E) (η : ℝ) (T : ℕ) : Prop where
  positive : 0 < η
  initial : dR (y 0) = 0
  step : ∀ s < T, dR (y (s + 1)) = dR (y s) - η • g s
  mem : ∀ t ≤ T, x t ∈ K
  project : ∀ t ≤ T, ∀ u ∈ K, bregman R dR (x t) (y t) ≤ bregman R dR u (y t)

variable {K : Set E} {R : E → ℝ} {dR : E → E} {g y : ℕ → E} {η : ℝ} {T : ℕ}

/-- Unroll the lazy update in dual coordinates. -/
theorem lazyOMD_dual (h0 : dR (y 0) = 0)
    (hstep : ∀ s < T, dR (y (s + 1)) = dR (y s) - η • g s) :
    ∀ t ≤ T, dR (y t) = -(η • ∑ s ∈ range t, g s) :=
  LeanOptimization.lazy_dual h0 hstep

/-- Lemma 5.5. The two objectives differ by a constant independent of the
candidate, so the sets of minimizers agree even before choosing ties. -/
theorem lazyOMD_iff_rftl (h0 : dR (y 0) = 0)
    (hstep : ∀ s < T, dR (y (s + 1)) = dR (y s) - η • g s)
    {t : ℕ} (ht : t ≤ T) (x : E) :
    (∀ u ∈ K, bregman R dR x (y t) ≤ bregman R dR u (y t)) ↔
      (∀ u ∈ K, R x + η * ∑ s ∈ range t, inner ℝ (g s) x ≤
        R u + η * ∑ s ∈ range t, inner ℝ (g s) u) :=
  LeanOptimization.lazy_min_iff (R := R) (K := K) h0 hstep ht x

/-- §5.4.1. Lazy OMD with a quadratic regularizer projects the center minus
the sum of all previous scaled gradients. -/
theorem IsLazyOMDRun.quadratic_projection {c : E} {x : ℕ → E}
    (run : IsLazyOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) g x y η T)
    {t : ℕ} (ht : t ≤ T) :
    y t = c - η • ∑ s ∈ range t, g s ∧
      x t ∈ K ∧ ∀ u ∈ K, ‖x t - y t‖ ≤ ‖u - y t‖ := by
  have he : y t - c = -(η • ∑ s ∈ range t, g s) :=
    lazyOMD_dual (dR := fun w => w - c) run.initial run.step t ht
  refine ⟨?_, run.mem t ht, (bregman_quadratic_projection_iff c (x t) (y t)).mp
    (run.project t ht)⟩
  rw [sub_eq_iff_eq_add.mp he]
  abel

end LeanOCO.Chapter05
