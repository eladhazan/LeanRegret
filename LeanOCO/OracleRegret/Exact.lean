module

public import LeanOCO.OracleRegret.FTPL

/-!
# Gaussian FTPL with an exact oracle

Specialize the stability argument to zero error. The per-round oscillation
bound also applies pathwise to any feasible predictions.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory Finset Module

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} {K : Set E} {f : ℕ → E → ℝ}
  {G D : ℝ} {m : ℕ → E → E} {g : ℕ → Ω → E}

/-- Theorem 14.2. One exact minimization of the linearly perturbed past sum per round. -/
theorem oracle_ftpl_exact (hK : IsCompact K) (hne : K.Nonempty) (hT : 0 < T) (hG : 0 < G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f (fun _ => 0) m T)
    (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E)) :
    expectedRegret K f μ (play m (2 * G * Real.sqrt T) g) T ≤
      2 * G * D * Real.sqrt ((finrank ℝ E : ℝ) * T) := by
  simpa only [sum_const_zero, add_zero] using oracle_ftpl hK hne hT hG hD hlip hm hg

/-- The stronger Gaussian width bound before estimating the width by the diameter. -/
theorem oracle_ftpl_width (hK : IsCompact K) (hne : K.Nonempty) (hT : 0 < T) (hG : 0 < G)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f (fun _ => 0) m T)
    (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E)) :
    expectedRegret K f μ (play m (2 * G * Real.sqrt T) g) T ≤
      4 * G * Phi K (fun _ => 0) 1 * Real.sqrt T := by
  have hσ : 0 < 2 * G * Real.sqrt T := by positivity
  have h := regret_width hK hne hG hlip hm hg hσ
  rw [sum_const_zero, add_zero] at h
  refine h.trans_eq ?_
  have hz : 0 < Real.sqrt T := by positivity
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg T)]
  ring

/-- Oscillation of Lipschitz losses controls regret even for very short horizons. -/
theorem regret_cap [IsProbabilityMeasure μ] (hK : IsCompact K) (hne : K.Nonempty)
    (hG : 0 < G) (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f (fun _ => 0) m T)
    (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E)) (σ : ℝ) :
    expectedRegret K f μ (play m σ g) T ≤ G * D * T := by
  let _ : Nonempty K := hne.to_subtype
  have ic (t : ℕ) (ht : t ∈ range T) :
      Integrable (fun ω => f t (play m σ g t ω)) μ := by
    have ht' := mem_range.mp ht
    have hf : ContinuousOn (f t) K := by
      apply LipschitzOnWith.continuousOn (K := ⟨G, hG.le⟩)
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      rw [Real.dist_eq, dist_eq_norm]
      exact hlip t ht' x hx y hy
    exact (hg t ht').integrable_comp_of_integrable ((hm t ht').integrable_cost hK hf σ)
  unfold expectedRegret
  rw [sub_le_comm]
  apply le_ciInf
  intro u
  rw [sub_le_iff_le_add]
  refine (integral_mono (integrable_finsetSum _ ic)
    (integrable_const (past f T u + G * D * T)) ?_).trans_eq (by simp)
  intro ω
  have hs := sum_le_sum (s := range T) (fun t ht =>
    (le_abs_self _).trans ((hlip t (mem_range.mp ht) _ ((hm t (mem_range.mp ht)).mem
      (σ • g t ω)) _ u.property).trans (mul_le_mul_of_nonneg_left
        (hD _ ((hm t (mem_range.mp ht)).mem _) _ u.property) hG.le)))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  change (∑ t ∈ range T, f t (m t (σ • g t ω))) ≤ (∑ t ∈ range T, f t u) + G * D * T
  linarith only [hs]

end LeanOCO.OracleRegret
