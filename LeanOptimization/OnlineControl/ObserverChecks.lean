module

public import LeanOptimization.OnlineControl.FiniteMemory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Observer burn-in and first-step growth

Hazan and Singh, *Introduction to Online Control*, Theorem 12.5 and
Exercise 12.1. The sufficient time is well defined at zero initial error.
A double pole at zero allows transient growth even with bounded gain.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.ObserverChecks

/-- Theorem 12.5. Apply this to the estimate from `FiniteMemory.observer_decay`. -/
theorem burn_in {S : Type*} [NormedAddCommGroup S] {e : ℕ → S}
    {κ δ ε : ℝ} {t : ℕ} (hκ : 0 ≤ κ) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (decay : ∀ j : ℕ, ‖e j‖ ≤ κ * (1 - δ) ^ j * ‖e 0‖)
    (he : 0 < ε) (ht : δ⁻¹ * Real.log (1 + κ * ‖e 0‖ / ε) ≤ t) :
    ‖e t‖ ≤ ε := by
  apply FiniteMemory.burn_in hκ hd₁ decay he
  rcases (div_nonneg (mul_nonneg hκ (norm_nonneg (e 0))) he.le).eq_or_lt with hz | hp
  · rw [← hz, Real.log_zero]
    exact mul_nonneg hd.le (Nat.cast_nonneg t)
  · have bound := (inv_mul_le_iff₀ hd).mp ht
    exact (Real.log_le_log hp (le_add_of_nonneg_left zero_le_one)).trans bound

open Matrix Filter
open scoped Topology
noncomputable section

/-- The first two outputs are x and x+y. Their difference recovers y. -/
theorem observable : Function.Injective (fun v : ℝ × ℝ => (v.1, v.1 + v.2)) := by
  intro v w h
  have hx : v.1 = w.1 := congrArg Prod.fst h
  have hs : v.1 + v.2 = w.1 + w.2 := congrArg Prod.snd h
  rw [hx] at hs
  exact Prod.ext hx (add_left_cancel hs)

/-- Gain for a repeated real pole r. -/
def gain (r : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[2 * (1 - r), (1 - r)^2]

/-- For C = [1, 0], subtracting LC changes only the first column of A. -/
def errorMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - gain r 0, 1; -(gain r 1), 1]

/-- The characteristic determinant at every real argument. -/
theorem repeated_pole (r z : ℝ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - errorMatrix r).det = (z - r)^2 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  norm_num [errorMatrix, gain]
  ring

/-- Even as both poles approach zero, the gain stays finite. -/
theorem gain_limit :
    Tendsto (fun r => ‖gain r‖) (𝓝 0) (𝓝 (Real.sqrt 5)) := by
  have formula (r : ℝ) :
      ‖gain r‖ = Real.sqrt ((2 * (1 - r))^2 + ((1 - r)^2)^2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Real.sq_sqrt (by positivity)]
    simp [gain, Fin.sum_univ_two]
  have hc : Continuous (fun r : ℝ => Real.sqrt ((2 * (1 - r))^2 + ((1 - r)^2)^2)) := by
    fun_prop
  simp_rw [formula]
  rw [show (5 : ℝ) = (2 * (1 - 0))^2 + ((1 - 0)^2)^2 by norm_num]
  exact hc.tendsto 0

/-- The initial error (0,1) grows to (1,1) in one step at pole zero. -/
theorem first_step :
    ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
    ‖(errorMatrix 0).toEuclideanLin !₂[0, 1]‖ = Real.sqrt 2 := by
  constructor
  · norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Real.sq_sqrt (by norm_num)]
    unfold errorMatrix gain
    norm_num [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]

end

end LeanOptimization.OnlineControl.ObserverChecks
