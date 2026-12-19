module

public import LeanOCO.Chapter02.Polyak
public import LeanOCO.Chapter03.OGD

/-!
# Unconstrained gradient descent

Algorithm 2 returns the best point along a prescribed step schedule.
We give its pathwise bound for any nonnegative schedule, and identify
the data-dependent choice used by Algorithm 3.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Finset LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : E → E} {f : E → ℝ} {a : E} {η : ℕ → ℝ}

/-- The identity map is the projection onto the whole space. -/
noncomputable def gradientPath (g : E → E) (a : E) (η : ℕ → ℝ) :=
  ogd id a η (fun _ => g)

theorem gradientPath_zero (g : E → E) (a : E) (η : ℕ → ℝ) :
    gradientPath g a η 0 = a := by rw [gradientPath, ogd]

theorem gradientPath_succ (g : E → E) (a : E) (η : ℕ → ℝ) (t : ℕ) :
    gradientPath g a η (t + 1) = gradientPath g a η t - η t • g (gradientPath g a η t) := by
  rw [gradientPath, ogd]
  rfl

/-- Algorithm 2, using all T + 1 candidates, including the initial point. -/
noncomputable def gradientDescent (f : E → ℝ) (g : E → E) (a : E) (η : ℕ → ℝ) (T : ℕ) : E :=
  bestIterate f (gradientPath g a η) T

theorem gradientDescent_spec (f : E → ℝ) (g : E → E) (a : E) (η : ℕ → ℝ) (T : ℕ) :
    (∃ j ≤ T, gradientDescent f g a η T = gradientPath g a η j) ∧
    ∀ j ≤ T, f (gradientDescent f g a η T) ≤ f (gradientPath g a η j) :=
  ⟨bestIterate_mem _ _ _, fun _ hj => bestIterate_le _ _ hj⟩

/-- No smoothness assumption. A division-free estimate also covers
an empty horizon, zero steps, or an exact minimizer at initialization. -/
theorem gradientDescent_bound (hc : LowerModel f g 0) (a u : E) {T : ℕ}
    (hη : ∀ t < T, 0 ≤ η t) :
    2 * (∑ t ∈ range T, η t) * (f (gradientDescent f g a η T) - f u) +
      ‖gradientPath g a η T - u‖^2 ≤
        ‖a-u‖^2 + ∑ t ∈ range T, (η t)^2 * ‖g (gradientPath g a η t)‖^2 := by
  let x := gradientPath g a η
  let z := gradientDescent f g a η T
  have one (t : ℕ) (ht : t ∈ range T) :
      2 * η t * (f z - f u) ≤ ‖x t - u‖^2 - ‖x (t+1) - u‖^2 + (η t)^2 * ‖g (x t)‖^2 := by
    have hh := bestIterate_le f x (mem_range.mp ht).le
    have hl := hc (x t) u
    rw [inner_sub_right] at hl
    have hm : f z - f u ≤ inner ℝ (g (x t)) (x t - u) := by
      rw [inner_sub_right]
      change f z ≤ f (x t) at hh
      linarith only [hh,hl]
    have hn := hη t (mem_range.mp ht)
    rw [show x (t+1) = x t - η t • g (x t) from gradientPath_succ _ _ _ _,
      sub_right_comm (x t) (η t • _), norm_sub_sq_real (x t-u) (η t • _),
      real_inner_smul_right, real_inner_comm (g (x t)), norm_smul, Real.norm_of_nonneg hn]
    linarith only [mul_le_mul_of_nonneg_left hm hn]
  have h := sum_le_sum one
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_range_sub'
    (fun t => ‖x t - u‖ ^ 2), show x 0 = a from gradientPath_zero _ _ _] at h
  change 2 * (∑ t ∈ range T, η t) * (f z - f u) + ‖x T - u‖^2 ≤
    ‖a-u‖^2 + ∑ t ∈ range T, (η t)^2 * ‖g (x t)‖^2
  linarith only [h]

theorem gradientPath_polyak (f : E → ℝ) (g : E → E) (a : E) (m : ℝ) :
    gradientPath g a (fun t => (f (polyak f g m a t) - m) / ‖g (polyak f g m a t)‖^2) =
      polyak f g m a := by
  funext t
  induction t with
  | zero => rw [gradientPath_zero, polyak]
  | succ t ih =>
    rw [gradientPath_succ, ih]
    conv_rhs => rw [polyak, polyakStep]

end LeanOCO.Chapter02
