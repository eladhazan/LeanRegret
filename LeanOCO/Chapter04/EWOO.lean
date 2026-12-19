module

public import LeanOCO.Chapter04.ExpConcave
public import LeanOCO.Chapter04.Barycenter
public import LeanOCO.Chapter04.Volume

/-!
# Algorithm 11 and Theorem 4.4

The exponential weights are densities over a compact convex body of
positive volume. The proof uses the barycenter of each density and a
contraction about the comparator. The specific contraction 1/T requires
at least two rounds.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open MeasureTheory Finset

/-- The logarithmic cost of shrinking a body about the comparator. -/
private theorem shrink_cost {T : ℕ} (ht : 2 ≤ T) :
    -(T : ℝ) * Real.log (1 - (T : ℝ)⁻¹) ≤ 2 := by
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast ht
  have hpos : (0 : ℝ) < T := by linarith
  have hl : 0 < 1 - (T : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_one₀ hpos]
    linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hl)
  rw [Real.log_inv] at h
  have hh : (1 - (T : ℝ)⁻¹)⁻¹ - 1 ≤ 2 / T := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hl]
    field_simp
    linarith only [ht']
  rw [neg_mul, ← mul_neg]
  exact (mul_le_mul_of_nonneg_left (h.trans hh) hpos.le).trans_eq (by field_simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At time t only the t earlier losses enter the density. -/
noncomputable def ewooWeight (α : ℝ) (f : ℕ → E → ℝ) (t : ℕ) (x : E) : ℝ :=
  Real.exp (-α * ∑ s ∈ range t, f s x)

variable {K : Set E} {u : E} {f : ℕ → E → ℝ} {α δ : ℝ} {T : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem ewooWeight_succ (α : ℝ) (f : ℕ → E → ℝ) (t : ℕ) (x : E) :
    ewooWeight α f (t+1) x = ewooWeight α f t x * Real.exp (-α * f t x) := by
  rw [ewooWeight, ewooWeight, sum_range_succ, mul_add, Real.exp_add]

omit [NormedSpace ℝ E] in
theorem ewooWeight_continuousOn (α : ℝ) (hf : ∀ t < T, ContinuousOn (f t) K) :
    ContinuousOn (ewooWeight α f T) K := by
  unfold ewooWeight
  exact (continuousOn_const.mul (continuousOn_finsetSum _ fun t ht =>
    hf t (mem_range.mp ht))).rexp

/-- Pointwise comparison on the image of the scaled body. -/
theorem ewooWeight_lower (he : ∀ t < T, ExpConcaveOn K α (f t)) (hu : u ∈ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) {x : E} (hx : x ∈ K) :
    (1 - δ) ^ T * ewooWeight α f T u ≤ ewooWeight α f T ((1 - δ) • u + δ • x) := by
  induction T with
  | zero => simp [ewooWeight]
  | succ t ih =>
    have hp := sub_nonneg.mpr hδ'
    have hc := (he t (by omega)).2 hu hx hp hδ.le (sub_add_cancel 1 δ)
    simp only [smul_eq_mul] at hc
    have hc' := (le_add_of_nonneg_right (mul_nonneg hδ.le (Real.exp_pos _).le)).trans hc
    rw [pow_succ, ewooWeight_succ, ewooWeight_succ]
    have hb := ih (fun s hs => he s (by omega))
    have hw : 0 < ewooWeight α f t ((1 - δ) • u + δ • x) := Real.exp_pos _
    convert mul_le_mul hb hc' (mul_nonneg hp (Real.exp_pos _).le) hw.le using 1
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The play prescribed by Algorithm 11. -/
noncomputable def ewoo (K : Set E) (α : ℝ) (f : ℕ → E → ℝ) (t : ℕ) : E :=
  weightedMean μ K (ewooWeight α f t)

theorem ewoo_mem (hc : IsCompact K) (hK : Convex ℝ K) (hm : 0 < μ.real K)
    (hf : ∀ t < T, ContinuousOn (f t) K) (α : ℝ) :
    ewoo μ K α f T ∈ K :=
  weightedMean_mem hc hK hm (ewooWeight_continuousOn α hf) (fun _ _ => Real.exp_pos _)

/-- Jensen's inequality for each play gives (4.1), in exponential form. -/
theorem ewoo_mass_le (hc : IsCompact K) (hm : 0 < μ.real K)
    (hf : ∀ t < T, ContinuousOn (f t) K) (he : ∀ t < T, ExpConcaveOn K α (f t)) :
    (∫ x in K, ewooWeight α f T x ∂μ) ≤
      μ.real K * Real.exp (-α * ∑ t ∈ range T, f t (ewoo μ K α f t)) := by
  induction T with
  | zero => simp [ewooWeight]
  | succ t ih =>
    have hft : ∀ s < t, ContinuousOn (f s) K := fun s hs => hf s (by omega)
    have hprev := ih hft (fun s hs => he s (by omega))
    have hlast : ContinuousOn (fun x => Real.exp (-α * f t x)) K :=
      (continuousOn_const.mul (hf t (by omega))).rexp
    have hj := weightedMean_jensen hc hm (ewooWeight_continuousOn α hft)
      (fun _ _ => Real.exp_pos _) hlast (he t (by omega))
    simp only [ewooWeight_succ, sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
    exact hj.trans (mul_le_mul_of_nonneg_right hprev (Real.exp_pos _).le)

/-- Theorem 4.4. No diameter or gradient bound occurs. -/
theorem ewoo_regret (hc : IsCompact K) (hK : Convex ℝ K) (hm : 0 < μ.real K)
    (ha : 0 < α) (hf : ∀ t < T, ContinuousOn (f t) K)
    (he : ∀ t < T, ExpConcaveOn K α (f t)) (hu : u ∈ K) (ht : 2 ≤ T) :
    ∑ t ∈ range T, (f t (ewoo μ K α f t) - f t u) ≤
      (Module.finrank ℝ E : ℝ) / α * Real.log T + 2 / α := by
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast ht
  have hp : (0 : ℝ) < T := by linarith
  have hδ : 0 < (T : ℝ)⁻¹ := inv_pos.mpr hp
  have hs : (T : ℝ)⁻¹ < 1 := (inv_lt_one₀ hp).mpr (by linarith)
  have hlo := ewoo_integral_lower μ hc hK hu (ewooWeight_continuousOn α hf)
    (fun _ _ => (Real.exp_pos _).le) hδ hs.le (fun _ hx => ewooWeight_lower he hu hδ hs.le hx)
  have hub := ewoo_mass_le μ hc hm hf he
  rw [mul_assoc] at hlo
  have h := le_of_mul_le_mul_left (hlo.trans hub) hm
  have hz : 0 < 1 - (T : ℝ)⁻¹ := sub_pos.mpr hs
  unfold ewooWeight at h
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_inv, Real.log_pow, Real.log_exp, Real.log_exp] at hlog
  rw [sum_sub_distrib]
  field_simp
  linarith only [hlog, shrink_cost ht]

/-- Regret against the best fixed point in hindsight. -/
theorem ewoo_regret_best (hc : IsCompact K) (hK : Convex ℝ K) (hm : 0 < μ.real K)
    (ha : 0 < α) (hf : ∀ t < T, ContinuousOn (f t) K)
    (he : ∀ t < T, ExpConcaveOn K α (f t)) (ht : 2 ≤ T) :
    (∑ t ∈ range T, f t (ewoo μ K α f t)) - (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      (Module.finrank ℝ E : ℝ) / α * Real.log T + 2 / α := by
  let _ : Nonempty K := ⟨⟨_, ewoo_mem μ hc hK hm hf α⟩⟩
  apply sub_le_comm.mp
  apply le_ciInf
  intro u
  have h := ewoo_regret μ hc hK hm ha hf he u.property ht
  rw [sum_sub_distrib] at h
  exact sub_le_comm.mp h

end LeanOCO.Chapter04
