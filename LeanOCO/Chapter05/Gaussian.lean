module

public import LeanOCO.Chapter05.GaussianMoment
public import LeanOCO.Chapter05.GaussianShift

/-!
# Gaussian perturbations in Algorithms 16 and 17

The Gaussian law satisfies the two stability requirements with σ = √n
and L = 1. The last theorem specializes the general bound to Algorithm 16
using the minimizer of the elementary two-term bound in Theorem 5.8.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory ProbabilityTheory Finset Module

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Chapter 5, Exercise 6. The strict first moment estimate in nonzero
dimension is proved separately by gaussian_moment_lt. -/
theorem gaussian_stable :
    StableDensity volume gaussianDensity (fun x : E => ‖x‖) (Real.sqrt (finrank ℝ E)) 1 where
  nonneg x := (gaussianDensity_pos x).le
  integrable := gaussian_integrable E
  mass := gaussian_mass E
  moment_integrable := by
    rw [gaussian_law]
    exact IsGaussian.integrable_id.norm
  moment := by rw [gaussian_law]; exact gaussian_moment E
  sensitivity v := by
    rw [one_mul]
    exact gaussian_translation (gaussianScale_pos E).le (fun _ => rfl)
      (gaussian_integrable E) (gaussian_mass E) v
  L_nonneg := zero_le_one

variable {E} [Nontrivial E] {K : Set E} {m : E → E} {g : ℕ → E}
  {T : ℕ} {D G : ℝ} {u : E}

/-- The fourth root is written as two successive square roots. -/
theorem Oracle.gaussian_regret (hm : Oracle K m)
    (geo : Geometry K (fun z => ‖z‖) D)
    (hG : 0 < G) (hT : 0 < T) (hu : u ∈ K) (hg : ∀ t < T, ‖g t‖ ≤ G)
    {f : ℕ → E → ℝ}
    (hsub : ∀ t < T,
      f t (mean volume gaussianDensity m g
        (Real.sqrt (Real.sqrt (finrank ℝ E)) / (G * Real.sqrt T)) t) +
      inner ℝ (g t) (u - mean volume gaussianDensity m g
        (Real.sqrt (Real.sqrt (finrank ℝ E)) / (G * Real.sqrt T)) t) ≤ f t u) :
    ∑ t ∈ range T, (f t (mean volume gaussianDensity m g
        (Real.sqrt (Real.sqrt (finrank ℝ E)) / (G * Real.sqrt T)) t) - f t u) ≤
      2 * D * G * Real.sqrt (Real.sqrt (finrank ℝ E)) * Real.sqrt T := by
  have hn : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  let r := Real.sqrt (Real.sqrt (finrank ℝ E))
  let η := r / (G * Real.sqrt T)
  have hr : 0 < r := by unfold r; positivity
  have hη : 0 < η := by unfold η; positivity
  have hD := geo.nonneg
  refine (hm.regret_le (g := g) (f := f) (gaussian_stable E) geo hη hu hg hsub).trans ?_
  have hs : r ^ 2 = Real.sqrt (finrank ℝ E) := Real.sq_sqrt (by positivity)
  have ht : 0 < Real.sqrt T := by positivity
  refine (add_le_add (half_le_self (by positivity : 0 ≤ η * 1 * D * G ^ 2 * T)) le_rfl).trans ?_
  apply le_of_eq
  change η * 1 * D * G ^ 2 * T + Real.sqrt (finrank ℝ E) * D / η = 2 * D * G * r * Real.sqrt T
  have aux : η * 1 * D * G ^ 2 * (T : ℝ) = η * 1 * D * G ^ 2 * (Real.sqrt T) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
  rw [aux, ← hs]
  unfold η
  field_simp
  ring

end LeanOCO.Chapter05.FPL
