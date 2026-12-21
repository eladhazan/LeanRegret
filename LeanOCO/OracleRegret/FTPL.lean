module

public import LeanOCO.OracleRegret.Stability
public import LeanOCO.OracleRegret.LeaderCost
public import LeanOCO.OracleRegret.Cube

/-!
# Regret minimization with an optimization oracle

Theorem 14.2 and Corollary 14.4 of *Introduction to Online Convex Optimization*.
Time is zero based. Costs and the approximate minimization maps are fixed before
the draws. Linearity of expectation needs just the standard Gaussian marginal
at each time, which includes the independent draws in Algorithm 40.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Lemma 5.4 with initial cost u ↦ -⟪z,u⟫. Each b t is the cost of a
leader that has already seen loss t. The comparison holds for each fixed z. -/
theorem perturbed_be_the_leader (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ∀ t ≤ T, ContinuousOn (past f t) K) (z : E) {b : ℕ → ℝ}
    (he : ∀ t < T, ∃ y ∈ K,
      V K (past f (t+1)) z = ⟪z,y⟫ - past f (t+1) y ∧ f t y = b t) :
    ∑ t ∈ range T, b t ≤ V K (fun _ => 0) z - V K (past f T) z := by
  have leaders (t : ℕ) (ht : t ≤ T) : ∃ y ∈ K,
      V K (past f t) z = ⟪z,y⟫ - past f t y ∧ ∀ i, t = i + 1 → f i y = b i := by
    cases t with
    | zero =>
      obtain ⟨y,hy,ey⟩ := V_eq hK hne (hL 0 ht) z
      exact ⟨y,hy,ey,by simp⟩
    | succ i =>
      obtain ⟨y,hy,ey,eb⟩ := he i ht
      exact ⟨y,hy,ey,by simpa using eb⟩
  choose! y hy ey eb using leaders
  let R (u : E) := -⟪z,u⟫
  have opt (t : ℕ) (ht : t ≤ T) (u : E) (hu : u ∈ K) :
      R (y t) + past f t (y t) ≤ R u + past f t u := by
    unfold R
    linarith only [ey t ht, le_V hK hne (hL t ht) z hu]
  have btl := LeanOptimization.be_the_leader (R := R) (f := f) hy opt (hy T le_rfl)
  have hsum : ∑ t ∈ range T, f t (y (t+1)) = ∑ t ∈ range T, b t :=
    sum_congr rfl fun t ht => eb (t+1) (mem_range.mp ht) t rfl
  rw [hsum] at btl
  have e0 := ey 0 (Nat.zero_le _)
  rw [show past f 0 = fun _ => 0 by funext u; simp [past]] at e0
  change -⟪z,y 0⟫ + _ ≤ -⟪z,y T⟫ + past f T (y T) at btl
  linarith only [btl, e0, ey T le_rfl]

/-- The expected cost of the exact look-ahead leaders exceeds the best
fixed cost by at most the scale times the Gaussian width. -/
theorem expected_btl (hK : IsCompact K) (hne : K.Nonempty)
    (hL : ∀ t ≤ T, ContinuousOn (past f t) K) {b : ℕ → E → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (ib : ∀ t ∈ range T, Integrable (fun g : E => b t (σ • g)) (stdGaussian E))
    (he : ∀ t < T, ∀ z, ∃ y ∈ K,
      V K (past f (t+1)) z = ⟪z,y⟫ - past f (t+1) y ∧ f t y = b t z) :
    (∑ t ∈ range T, ∫ g : E, b t (σ • g) ∂stdGaussian E) ≤
      σ * Phi K (fun _ => 0) 1 + ⨅ u : K, past f T u := by
  have i0 := integrable_V hK hne (L := fun _ => 0) continuousOn_const σ
  have iT := integrable_V hK hne (hL T le_rfl) σ
  have h := integral_mono (integrable_finsetSum _ ib) (i0.sub iT) fun g =>
    perturbed_be_the_leader hK hne hL (σ • g) (b := fun t => b t (σ • g))
      (fun t ht => he t ht _)
  rw [integral_finsetSum _ ib, integral_sub' i0 iT] at h
  have hT : -Phi K (past f T) σ ≤ ⨅ u : K, past f T u := by
    let _ : Nonempty K := hne.to_subtype
    exact le_ciInf fun u => neg_le.mp (neg_le_Phi hK hne (hL T le_rfl) σ u.property)
  rw [sub_eq_add_neg] at h
  exact h.trans (add_le_add (Phi_zero_width hK hne σ hσ.le) hT)

/-- Equation (14.5) with the actual Gaussian width, before choosing the scale. -/
theorem regret_width (hK : IsCompact K) (hne : K.Nonempty) (hG : 0 < G)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f ε m T) (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E))
    {σ : ℝ} (hσ : 0 < σ) :
    expectedRegret K f μ (play m σ g) T ≤
      (σ + 4 * G ^ 2 * T / σ) * Phi K (fun _ => 0) 1 + ∑ t ∈ range T, ε t := by
  let W := Phi K (fun _ => 0) 1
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
  -- Couple all predictions with one draw, retaining each round's marginal.
  have exists_cost (t : ℕ) (ht : t < T) := exists_leader_cost hK hne (hL (t+1) ht) (hf t ht)
  choose! b hb he using exists_cost
  have ib (t : ℕ) (ht : t ∈ range T) :
      Integrable (fun z : E => b t (σ • z)) (stdGaussian E) :=
    integrable_leader_cost hK (hf t (mem_range.mp ht)) (hb t (mem_range.mp ht))
      (he t (mem_range.mp ht)) σ
  have btl := expected_btl hK hne hL hσ ib he
  have step (t : ℕ) (ht : t ∈ range T) :
      (∫ ω, cost t ω ∂μ) - (∫ z : E, b t (σ • z) ∂stdGaussian E) ≤
        (4 * G ^ 2 / σ) * W + ε t := by
    have ht' := mem_range.mp ht
    have hi := (hm t ht').integrable_cost hK (hf t ht') σ
    have law := hg t ht'
    have eq : (∫ ω, cost t ω ∂μ) = ∫ z : E, f t (m t (σ • z)) ∂stdGaussian E := by
      have hi' : Integrable (fun z : E => f t (m t (σ • z))) (μ.map (g t)) :=
        law.map_eq.symm ▸ hi
      have h := integral_map law.measurable.aemeasurable hi'.aestronglyMeasurable
      rw [law.map_eq] at h
      exact h.symm
    rw [eq, ← integral_sub hi (ib t ht)]
    apply gaussian_stability hK hne (hL t ht'.le) (hf t ht') hG.le (hlip t ht')
      (hm t ht') (hb t ht') _ hσ
    rw [← past_succ]
    exact he t ht'
  have hs := sum_le_sum step
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  change (∫ ω, ∑ t ∈ range T, cost t ω ∂μ) - _ ≤ _ * W + _
  rw [integral_finsetSum _ ic, show 4 * G ^ 2 * T / σ = T * (4 * G ^ 2 / σ) by ring]
  unfold W at *
  linarith only [hs, btl]

/-- Approximate-oracle remark following Theorem 14.2. Errors are on the perturbed sums. -/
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

/-- Corollary 14.4. The comparator is a single expert among the 2^d vertices. -/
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

/-- At T = 16d², the perturbed oracle attains the accuracy in Theorem 14.1. -/
theorem oracle_cube_half {d : ℕ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (h : T = 16 * d ^ 2)
    (hf : ∀ t < T, ∀ x ∈ cube d, f t x ∈ Set.Icc (0 : ℝ) 1)
    (hm : IsRun (cube d) f (fun _ => 0) m T)
    (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian _)) :
    expectedRegret (cube d) f μ (play m (2 * Real.sqrt T) g) T / T ≤ 1 / 2 :=
  (oracle_cube hT hf hm hg).trans_eq (cube_half_eq hT h)

end LeanOCO.OracleRegret
