module

public import LeanOCO.OracleRegret.Comparison
public import LeanOCO.OracleRegret.Cube

/-!
# Regret minimization with an optimization oracle

Theorem 14.2 and Corollary 14.3 of *Introduction to Online Convex Optimization*.
Time is zero based. Costs and the approximate minimization maps are fixed before
the draws. Linearity of expectation needs just the standard Gaussian marginal
at each time, which includes the independent draws in Algorithm 40.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory Finset Module

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} {K : Set E} {f : ℕ → E → ℝ}
  {G D : ℝ} {ε : ℕ → ℝ} {m : ℕ → E → E} {g : ℕ → Ω → E}

/-- The cost accumulated strictly before round t. -/
noncomputable def past (f : ℕ → E → ℝ) (t : ℕ) (u : E) : ℝ :=
  ∑ i ∈ range t, f i u

theorem past_succ {E : Type*} (f : ℕ → E → ℝ) (t : ℕ) : past f (t+1) = past f t + f t := by
  funext x
  exact sum_range_succ (fun i => f i x) t

/-- Each call uses exactly the costs already observed, with error on their sum.
The map may use a different measurable rule to break ties at each round. -/
def IsRun (K : Set E) (f : ℕ → E → ℝ) (ε : ℕ → ℝ) (m : ℕ → E → E) (T : ℕ) : Prop :=
  ∀ t < T, Oracle K (past f t) (ε t) (m t)

/-- Algorithm 40. Draw a perturbation and call the oracle once. -/
noncomputable def play (m : ℕ → E → E) (σ : ℝ) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  m t (σ • g t ω)

/-- Expected total cost minus the cost of the best fixed decision. -/
noncomputable def expectedRegret (K : Set E) (f : ℕ → E → ℝ) (μ : Measure Ω)
    (x : ℕ → Ω → E) (T : ℕ) : ℝ :=
  (∫ ω, ∑ t ∈ range T, f t (x t ω) ∂μ) - ⨅ u : K, past f T u

private theorem root_step {σ : ℝ} (hσ : 0 < σ) (G : ℝ) :
    2 * (Real.sqrt (σ ^ 2 + (2 * G) ^ 2) - σ) ≤ 4 * G ^ 2 / σ := by
  apply (le_div_iff₀ hσ).mpr
  nlinarith only [Real.sq_sqrt (show 0 ≤ σ ^ 2 + (2 * G) ^ 2 by positivity),
    sq_nonneg (Real.sqrt (σ ^ 2 + (2 * G) ^ 2) - σ)]

/-- Equation (14.5) with the actual Gaussian width, before choosing the scale. -/
theorem regret_width (hK : IsCompact K) (hne : K.Nonempty) (hG : 0 < G)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f ε m T) (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E))
    {σ : ℝ} (hσ : 0 < σ) :
    expectedRegret K f μ (play m σ g) T ≤
      (σ + 4 * G ^ 2 * T / σ) * Phi K (fun _ => 0) 1 + ∑ t ∈ range T, ε t := by
  let W := Phi K (fun _ => 0) 1
  let A (t : ℕ) := Phi K (past f t) σ
  let cost (t : ℕ) (ω : Ω) := f t (play m σ g t ω)
  have hf (t : ℕ) (ht : t < T) : ContinuousOn (f t) K := by
    apply LipschitzOnWith.continuousOn (K := ⟨G, hG.le⟩)
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, dist_eq_norm]
    exact hlip t ht x hx y hy
  have hL (t : ℕ) (ht : t ≤ T) : ContinuousOn (past f t) K :=
    continuousOn_finsetSum _ fun i hi => hf i ((mem_range.mp hi).trans_le ht)
  have ic (t : ℕ) (ht : t ∈ range T) : Integrable (cost t) μ :=
    (hg t (mem_range.mp ht)).integrable_comp_of_integrable
      ((hm t (mem_range.mp ht)).integrable_cost hK (hf t (mem_range.mp ht)) σ)
  have hW : 0 ≤ W := by
    obtain ⟨u, hu⟩ := hne
    simpa only [neg_zero] using
      neg_le_Phi hK ⟨u, hu⟩ (L := fun _ => 0) continuousOn_const 1 hu
  have step (t : ℕ) (ht : t ∈ range T) :
      (∫ ω, cost t ω ∂μ) ≤ A t - A (t+1) + (4 * G ^ 2 / σ) * W + ε t := by
    have ht' := mem_range.mp ht
    have hi := (hm t ht').integrable_cost hK (hf t ht') σ
    have law := hg t ht'
    have he : (∫ ω, cost t ω ∂μ) = ∫ z : E, f t (m t (σ • z)) ∂stdGaussian E := by
      have hi' : Integrable (fun z : E => f t (m t (σ • z))) (μ.map (g t)) :=
        law.map_eq.symm ▸ hi
      have eq := integral_map law.measurable.aemeasurable hi'.aestronglyMeasurable
      rw [law.map_eq] at eq
      exact eq.symm
    have hc := gaussian_comparison hK hne (hL t ht'.le) (hf t ht') hG.le
      (hlip t ht') (hm t ht') σ
    have hs := Real.le_sqrt_of_sq_le (show σ ^ 2 ≤ σ ^ 2 + (2 * G) ^ 2 from
      le_add_of_nonneg_right (sq_nonneg _))
    have hp := Phi_increment hK hne (hL t ht'.le) hs
    have hd := mul_le_mul_of_nonneg_right (root_step hσ G) hW
    unfold A
    rw [he, past_succ]
    unfold W at *
    linarith only [hc, hp, hd]
  have hs := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_range_sub' A, sum_const, card_range,
    nsmul_eq_mul] at hs
  have h0 : A 0 ≤ σ * W := by
    have hz : past f 0 = fun _ => 0 := by funext u; simp [past]
    unfold A
    rw [hz]
    exact Phi_zero_width hK hne σ hσ.le
  have hT : -A T ≤ ⨅ u : K, past f T u := by
    let _ : Nonempty K := hne.to_subtype
    refine le_ciInf fun u => ?_
    exact neg_le.mp (neg_le_Phi hK hne (hL T le_rfl) σ u.property)
  change (∫ ω, ∑ t ∈ range T, cost t ω ∂μ) - _ ≤ _ * W + _
  rw [integral_finsetSum _ ic]
  rw [show 4 * G ^ 2 * T / σ = T * (4 * G ^ 2 / σ) by ring]
  linarith only [hs, h0, hT]

/-- Theorem 14.2. The feasible set and the fixed Lipschitz costs can be nonconvex. -/
theorem oracle_ftpl (hK : IsCompact K) (hne : K.Nonempty) (hT : 0 < T) (hG : 0 < G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f ε m T) (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E)) :
    expectedRegret K f μ (play m (2 * G * Real.sqrt T) g) T ≤
      2 * G * D * Real.sqrt ((finrank ℝ E : ℝ) * T) + ∑ t ∈ range T, ε t := by
  have hσ : 0 < 2 * G * Real.sqrt T := by positivity
  refine (regret_width hK hne hG hlip hm hg hσ).trans ?_
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left (Phi_width hK hne hD) (by positivity)).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt (Nat.cast_nonneg T)
  have hz : 0 < Real.sqrt T := by positivity
  apply le_of_eq
  field_simp
  rw [hsq]
  ring

/-- Corollary 14.3. The comparator is a single expert among the 2^d vertices. -/
theorem oracle_cube {d : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hf : ∀ t < T, ∀ x ∈ cube d, f t x ∈ Set.Icc (0 : ℝ) 1)
    (hm : IsRun (cube d) f (fun _ => 0) m T)
    (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian _)) :
    expectedRegret (cube d) f μ (play m (2 * Real.sqrt T) g) T / T ≤
      2 * d / Real.sqrt T := by
  have h := oracle_ftpl (cube_compact d) (cube_nonempty d) hT zero_lt_one (cube_diameter d)
    (fun t ht => cube_lipschitz _ (hf t ht)) hm hg
  simp only [mul_one, sum_const_zero, add_zero] at h
  rw [← cube_bound d T hT, mul_one]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- Since the costs and oracle maps are fixed, the same perturbation may be
reused across rounds for this expectation guarantee. This does not cover an
adversary that chooses future costs after seeing the plays. -/
theorem oracle_ftpl_one_draw (hK : IsCompact K) (hne : K.Nonempty) (hT : 0 < T) (hG : 0 < G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f ε m T) :
    expectedRegret K f (stdGaussian E) (play m (2 * G * Real.sqrt T) (fun _ => id)) T ≤
      2 * G * D * Real.sqrt ((finrank ℝ E : ℝ) * T) + ∑ t ∈ range T, ε t :=
  oracle_ftpl hK hne hT hG hD hlip hm (fun _ _ => MeasurePreserving.id _)

/-- Upper bound on the number of unit operations for the oracle inputs and calls.
Each round allows d Gaussian draws, d scalings, t copies of column indices, one
call and one prediction. Here t counts previously observed columns. -/
theorem cube_input_work (d T : ℕ) :
    (∑ t ∈ range T, (d + d + t + 2)) ≤ 2 * (d * T + T ^ 2) := by
  cases T with
  | zero => simp
  | succ n =>
    calc
      _ ≤ ∑ _t ∈ range (n+1), (d + d + n + 2) := by
        refine sum_le_sum fun t ht => ?_
        have := mem_range.mp ht
        omega
      _ ≤ _ := by
        rw [sum_const, card_range, smul_eq_mul]
        nlinarith

end LeanOCO.OracleRegret
