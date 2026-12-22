module

public import LeanOptimization.Potential

public import LeanOptimization.FirstVariation
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Projection in a positive semidefinite quadratic form

Adapted from LeanOCO Chapters 4 and 5. A weighted projection may have multiple
minimizers when the matrix is singular. The potential inequality holds for
every minimizer. Solving H v = g avoids choosing an inverse on the null space.
-/

@[expose] public section

namespace LeanOptimization.Adaptive

open Matrix Finset

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
variable {K : Set (ι → ℝ)} {x y u g v : ι → ℝ}

/-- Squared matrix seminorm. -/
noncomputable def energy (H : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (H *ᵥ v)

/-- Exact constrained minimization, allowing arbitrary ties. -/
structure IsWeightedProjection (K : Set (ι → ℝ)) (H : Matrix ι ι ℝ)
    (y x : ι → ℝ) : Prop where
  mem : x ∈ K
  minimizes : ∀ u ∈ K, energy H (y - x) ≤ energy H (y - u)

theorem energy_nonneg (hh : H.PosSemidef) (v : ι → ℝ) : 0 ≤ energy H v := by
  simpa [energy] using hh.dotProduct_mulVec_nonneg v

theorem weighted_symm (hh : H.PosSemidef) (v w : ι → ℝ) :
    v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ v) := by
  have he : Hᵀ = H := by simpa using hh.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, he, dotProduct_comm]

theorem energy_sub_smul (hh : H.PosSemidef) (x v : ι → ℝ) (a : ℝ) :
    energy H (x - a • v) =
      energy H x - 2 * a * (x ⬝ᵥ (H *ᵥ v)) + a^2 * energy H v := by
  simp only [energy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [weighted_symm hh v x]
  ring

/-- A minimizer exists on nonempty compact K even for a singular form. -/
theorem exists_weightedProjection (hc : IsCompact K) (hne : K.Nonempty)
    (H : Matrix ι ι ℝ) (y : ι → ℝ) : ∃ x, IsWeightedProjection K H y x := by
  have hct : Continuous (fun x => energy H (y - x)) := by
    simp only [energy, mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne hct.continuousOn
  exact ⟨x, hx, fun _ hu => hm hu⟩

/-- The first variation along any feasible chord is nonnegative. -/
theorem IsWeightedProjection.stationary (hp : IsWeightedProjection K H y x)
    (hK : Convex ℝ K) (hh : H.PosSemidef) (hu : u ∈ K) :
    (y - x) ⬝ᵥ (H *ᵥ (u - x)) ≤ 0 := by
  suffices 2 * ((y - x) ⬝ᵥ (H *ᵥ (u - x))) ≤ 0 by linarith
  apply nonpos_of_le_mul_on_Ioo (b := energy H (u - x))
  intro t ht
  have hmem := hK.add_smul_sub_mem hp.mem hu (Set.Ioo_subset_Icc_self ht)
  have he := hp.minimizes _ hmem
  rw [← sub_sub, energy_sub_smul hh] at he
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [he]

theorem IsWeightedProjection.pythagorean (hp : IsWeightedProjection K H y x)
    (hK : Convex ℝ K) (hh : H.PosSemidef) (hu : u ∈ K) :
    energy H (y - x) + energy H (x - u) ≤ energy H (y - u) := by
  have he := energy_sub_smul hh (y - x) (u - x) 1
  rw [one_smul, sub_sub_sub_cancel_right] at he
  have hn : energy H (x - u) = energy H (u - x) := by
    rw [← neg_sub u x]
    rw [energy, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, energy]
  linarith only [hp.stationary hK hh hu, he, hn]

/-- Shared one-step inequality for online Newton step and AdaGrad. -/
theorem IsWeightedProjection.step (hh : H.PosSemidef) (hK : Convex ℝ K)
    (hu : u ∈ K) (hv : H *ᵥ v = g) {η : ℝ} {z : ι → ℝ}
    (hp : IsWeightedProjection K H (x - η • v) z) :
    2 * η * (g ⬝ᵥ (x - u)) ≤
      energy H (x - u) - energy H (z - u) + η^2 * (g ⬝ᵥ v) := by
  have he := (le_add_of_nonneg_left (energy_nonneg hh _)).trans (hp.pythagorean hK hh hu)
  rw [sub_right_comm, energy_sub_smul hh, hv, dotProduct_comm _ g,
      show energy H v = g ⬝ᵥ v by rw [energy, hv, dotProduct_comm]] at he
  linarith only [he]

/-- Projected updates in a sequence of possibly singular PSD metrics, starting at zero.
The sequence need not be monotone. -/
structure IsMetricRun (K : Set (ι → ℝ)) (η : ℝ) (T : ℕ) (x g : ℕ → ι → ℝ)
    (S : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) : Prop where
  start : x 0 ∈ K
  psd : ∀ t ≤ T, (S t).PosSemidef
  initial : S 0 = 0
  solve : ∀ t < T, S (t+1) *ᵥ v t = g t
  project : ∀ t < T, IsWeightedProjection K (S (t+1)) (x t - η • v t) (x (t+1))

variable {K : Set (ι → ℝ)} {η D : ℝ} {T : ℕ} {x g v : ℕ → ι → ℝ}
variable {S : ℕ → Matrix ι ι ℝ} {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ}

theorem IsMetricRun.mem (run : IsMetricRun K η T x g S v) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t+1, ht => (run.project t ht).mem

/-- Variation of the squared distance at the current play when the
metric is updated. -/
noncomputable def drift (S : ℕ → Matrix ι ι ℝ) (x : ℕ → ι → ℝ)
    (u : ι → ℝ) (t : ℕ) : ℝ :=
  energy (S (t+1)) (x t - u) - energy (S t) (x t - u)

/-- Projected regret in changing positive semidefinite metrics. Here κ is
the curvature allowance evaluated at the comparator displacement. Only
the updated metric needs a solve. Zero steps and singular metrics are allowed. -/
theorem IsWeightedProjection.potential {c r κ : ℕ → ℝ}
    (hK : Convex ℝ K) (hu : u ∈ K)
    (psd : ∀ t < T, (S (t+1)).PosSemidef)
    (solve : ∀ t < T, S (t+1) *ᵥ v t = g t)
    (project : ∀ t < T, IsWeightedProjection K (S (t+1)) (x t - c t • v t) (x (t+1)))
    (hc : ∀ t < T, 0 ≤ c t)
    (model : ∀ t < T, r t + κ t ≤ g t ⬝ᵥ (x t - u)) :
    (∑ t ∈ range T, 2 * c t * r t) + energy (S T) (x T - u) ≤
      energy (S 0) (x 0 - u) + ∑ t ∈ range T,
        (c t ^ 2 * (g t ⬝ᵥ v t) + (drift S x u t - 2 * c t * κ t)) := by
  apply potential_bound (V := fun t => energy (S t) (x t - u))
  intro t ht
  have hp := (project t ht).step (psd t ht) hK hu (solve t ht)
  have h := mul_le_mul_of_nonneg_left (model t ht) (mul_nonneg zero_le_two (hc t ht))
  unfold drift
  linarith only [hp, h]

/-- The local energy certificate telescopes independently of the metric's update rule. -/
theorem IsMetricRun.energy_sum_le (run : IsMetricRun K η T x g S v)
    (he : ∀ t < T, g t ⬝ᵥ v t ≤ 2 * ((S (t+1)).trace - (S t).trace)) :
    (∑ t ∈ range T, g t ⬝ᵥ v t) ≤ 2 * (S T).trace := by
  have h := sum_le_sum (s := range T) fun t ht => he t (mem_range.mp ht)
  rw [← mul_sum, sum_range_sub (fun t => (S t).trace), run.initial, trace_zero, sub_zero] at h
  exact h

/-- The common potential argument keeps the actual drift, before any diameter estimate. -/
theorem IsMetricRun.regret_le_drift (run : IsMetricRun K η T x g S v)
    (henergy : ∀ t < T, g t ⬝ᵥ v t ≤ 2 * ((S (t+1)).trace - (S t).trace))
    (hK : Convex ℝ K) (hη : 0 < η) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    regret f x T u ≤
      η * (S T).trace + (∑ t ∈ range T, drift S x u t) / (2 * η) := by
  have hs := IsWeightedProjection.potential (c := fun _ => η)
    (r := fun t => f t (x t) - f t u) (κ := fun _ => 0) hK hu
    (fun t ht => run.psd (t+1) ht) run.solve run.project (fun _ _ => hη.le) (by
      intro t ht
      have h := hsub t ht
      rw [← neg_sub (x t) u, dotProduct_neg] at h
      linarith only [h])
  simp only [mul_zero, sub_zero, ← mul_sum, sum_add_distrib] at hs
  have h0 : energy (S 0) (x 0 - u) = 0 := by simp [run.initial, energy]
  have ht := energy_nonneg (run.psd T le_rfl) (x T - u)
  have he := mul_le_mul_of_nonneg_left (run.energy_sum_le henergy) (sq_nonneg η)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * η by positivity)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : 2 * η ≠ 0)]
  linarith only [hs, h0, ht, he]

/-- A trace bound from two local inequalities. The diagonal and dense instances
supply them with different notions of diameter. -/
theorem IsMetricRun.regret_le (run : IsMetricRun K η T x g S v)
    (he : ∀ t < T, g t ⬝ᵥ v t ≤ 2 * ((S (t+1)).trace - (S t).trace))
    (hd : ∀ t < T, drift S x u t ≤ D ^ 2 * ((S (t+1)).trace - (S t).trace))
    (hK : Convex ℝ K) (hη : 0 < η) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    regret f x T u ≤
      (η + D ^ 2 / (2 * η)) * (S T).trace := by
  have h := sum_le_sum (s := range T) fun t ht => hd t (mem_range.mp ht)
  rw [← mul_sum, sum_range_sub (fun t => (S t).trace), run.initial, trace_zero, sub_zero] at h
  refine (run.regret_le_drift he hK hη hu hsub).trans ?_
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))

theorem tuned_coefficient (hD : 0 < D) :
    D / Real.sqrt 2 + D ^ 2 / (2 * (D / Real.sqrt 2)) = Real.sqrt 2 * D := by
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem diameter_coefficient (hD : 0 < D) : D + D ^ 2 / (2 * D) = 3 / 2 * D := by
  field_simp
  ring

end LeanOptimization.Adaptive
