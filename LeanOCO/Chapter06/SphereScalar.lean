module

public import LeanOCO.Chapter06.Bandit
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Scalar one-point gradient estimator

Hazan, *Introduction to Online Convex Optimization*, Example 6.6.
-/

@[expose] public section

namespace LeanOCO.Chapter06

open Filter
open scoped Topology

/-- At a point of differentiability, the mean of the two possible
one-point estimates tends to the derivative as the radius vanishes. -/
theorem random_sign_estimate_tendsto {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun δ => (1 / 2 : ℝ) * (f (x + δ) / δ) + 1 / 2 * (-f (x - δ) / δ))
      (𝓝[>] 0) (𝓝 d) := by
  have hp := (hasDerivAt_id' (0 : ℝ)).const_add x
  have hm := (hasDerivAt_id' (0 : ℝ)).const_sub x
  have ha : HasDerivAt (fun t => f (x + t)) d 0 := by
    simpa [Function.comp_def] using hf.comp_of_eq 0 hp (by simp)
  have hb : HasDerivAt (fun t => f (x - t)) (-d) 0 := by
    simpa [Function.comp_def] using hf.comp_of_eq 0 hm (by simp)
  have h := ((ha.sub hb).tendsto_slope_zero_right).div_const 2
  rw [show (d - -d) / 2 = d by ring] at h
  refine h.congr (fun δ => ?_)
  rw [random_sign_estimate]
  simp only [Pi.sub_apply, zero_add, add_zero, sub_zero, sub_self, smul_eq_mul]
  ring

end LeanOCO.Chapter06
