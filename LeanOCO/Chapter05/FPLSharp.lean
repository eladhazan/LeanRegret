module

public import LeanOCO.Chapter05.FPL

/-!
# Sharp stability for follow the perturbed leader

The shift estimate in §5.5 holds at every intermediate update. Averaging
the corresponding leader inequalities improves the L¹ coefficient to
one quarter. A finite partition proof avoids any differentiability
assumption on the oracle, its value function or the noise density.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory Finset Filter

/-- Left endpoint linearization with a quadratic remainder. The support
inequality at the right endpoint of each subinterval supplies a lower
bound on the increment. Summing and taking arbitrarily many intervals
produces the factor of one half. -/
private theorem interpolate {P A : ℝ → ℝ} {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hgain : ∀ s t, (t - s) * A t ≤ P t - P s)
    (hchange : ∀ t, 0 ≤ t → A 0 - A t ≤ t * C) :
    η * A 0 ≤ P η - P 0 + η ^ 2 * C / 2 := by
  have partition (d : ℝ) (hd : 0 ≤ d) (k : ℕ) :
      k * d * A 0 ≤ P (k * d) - P 0 + d ^ 2 * C * k * (k + 1) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      have h := hgain (k * d) ((k + 1) * d)
      have hs := mul_le_mul_of_nonneg_left (hchange ((k + 1) * d) (by positivity)) hd
      linarith only [ih, h, hs]
  by_contra! h
  let e := η * A 0 - (P η - P 0 + η ^ 2 * C / 2)
  have he : 0 < e := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (η ^ 2 * C / 2 / e)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hs := partition (η / n) (by positivity) n
  rw [mul_div_cancel₀ _ hn'.ne'] at hs
  have hu : (n : ℝ) * e ≤ η ^ 2 * C / 2 := by
    unfold e
    field_simp at hs
    linarith only [hs]
  exact (not_lt_of_ge hu) ((div_lt_iff₀ he).mp hn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ : Measure E} {p q : E → ℝ} {D σ L η G : ℝ}
  {K : Set E} {m : E → E} {g : ℕ → E} {u : E} {T : ℕ}

/-- Centering each perturbed minimum at the comparator avoids any
moment hypothesis beyond integrability of the dual norm. -/
noncomputable def potential (μ : Measure E) (p : E → ℝ) (m : E → E) (u w : E) :=
  ∫ z, inner ℝ (z + w) (m (z + w) - u) ∂law μ p

private theorem Oracle.potential_int (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hu : u ∈ K) (w : E) :
    Integrable (fun z => inner ℝ (z + w) (m (z + w) - u)) (law μ p) := by
  have := h.probability
  have hw := measurable_id.add_const w
  have hm' : Measurable (fun z => inner ℝ (z + w) (m (z + w) - u)) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      (hw.prodMk ((hm.measurable.comp hw).sub_const u))
  refine ((h.moment_integrable.const_mul D).add (integrable_const (D * q w))).mono'
    hm'.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖inner ℝ (z + w) (m (z + w) - u)‖ ≤ D * q z + D * q w
  rw [Real.norm_eq_abs, inner_add_left]
  have hw' := hm.mem (z + w)
  refine abs_le.mpr ⟨?_, add_le_add (geo.diameter z _ hw' _ hu) (geo.diameter w _ hw' _ hu)⟩
  have hc := add_le_add (geo.diameter z _ hu _ hw') (geo.diameter w _ hu _ hw')
  simp only [inner_sub_right] at hc ⊢
  linarith only [hc]

omit [FiniteDimensional ℝ E] in
private theorem Oracle.lin_int (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hu : u ∈ K) (w v : E) :
    Integrable (fun z => inner ℝ v (m (z + w) - u)) (law μ p) := by
  have := h.probability
  have hh : Measurable (fun z => inner ℝ v (m (z + w) - u)) :=
    (innerSL ℝ v).continuous.measurable.comp
      ((hm.measurable.comp (measurable_id.add_const w)).sub_const u)
  refine Integrable.of_bound hh.aestronglyMeasurable (D * q v) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, geo.diameter v _ (hm.mem _) _ hu⟩
  have hh' := geo.diameter v _ hu _ (hm.mem (z + w))
  rw [inner_sub_right] at hh' ⊢
  linarith only [hh']

variable [μ.IsAddRightInvariant]

private theorem Oracle.step_bound (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (hu : u ∈ K) (w v : E) :
    η * (∫ z, inner ℝ v (m (z + w) - u) ∂law μ p) ≤
      potential μ p m u (w + η • v) - potential μ p m u w +
        η ^ 2 * L * D * q v ^ 2 / 4 := by
  let P (t : ℝ) := potential μ p m u (w + t • v)
  let A (t : ℝ) := ∫ z, inner ℝ v (m (z + (w + t • v)) - u) ∂law μ p
  have gain (s t : ℝ) : (t - s) * A t ≤ P t - P s := by
    unfold A P potential
    rw [← integral_const_mul, ← integral_sub (hm.potential_int h geo hu _) (hm.potential_int h geo hu _)]
    refine integral_mono ((hm.lin_int h geo hu _ v).const_mul _) ((hm.potential_int h geo hu _).sub
      (hm.potential_int h geo hu _)) (fun z => ?_)
    let x := m (z + (w + t • v))
    let y := m (z + (w + s • v))
    have ho : inner ℝ (z + (w + s • v)) y ≤ inner ℝ (z + (w + s • v)) x :=
      hm.optimal _ _ (hm.mem _)
    change (t - s) * inner ℝ v (x - u) ≤
      inner ℝ (z + (w + t • v)) (x - u) - inner ℝ (z + (w + s • v)) (y - u)
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left] at ho ⊢
    linarith only [ho]
  have shift (t : ℝ) (ht : 0 ≤ t) : A 0 - A t ≤ t * (L * D * q v ^ 2 / 2) := by
    obtain ⟨c, hc⟩ := hm.center geo v u
    have hf : Measurable (fun z => inner ℝ v (m (z + w) - u)) :=
      (innerSL ℝ v).continuous.measurable.comp
        ((hm.measurable.comp (measurable_id.add_const w)).sub_const u)
    have he := h.translate hf (fun z => hc _ (hm.mem _)) (t • v)
    simp only [A, zero_smul, add_zero, geo.homogeneous t ht, add_assoc,
      add_comm (t • v) w] at he ⊢
    exact he.trans_eq (by ring)
  have hC := div_nonneg (mul_nonneg (mul_nonneg h.L_nonneg geo.nonneg)
    (sq_nonneg (q v))) (show (0 : ℝ) ≤ 2 by norm_num)
  have hh := interpolate hη hC gain shift
  simp only [A, P, zero_smul, add_zero] at hh
  exact hh.trans_eq (by ring)

omit [μ.IsAddRightInvariant] in
private theorem Oracle.potential_bound (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hu : u ∈ K) (w : E) :
    potential μ p m u w - potential μ p m u 0 ≤ σ * D := by
  have hw : potential μ p m u w ≤ 0 := by
    refine integral_nonpos fun z => ?_
    rw [inner_sub_right]
    exact sub_nonpos.mpr (hm.optimal _ u hu)
  have hz : -potential μ p m u 0 ≤ D * σ := by
    unfold potential
    rw [← integral_neg]
    refine (integral_mono (hm.potential_int h geo hu 0).neg
      (h.moment_integrable.const_mul D) (fun z => ?_)).trans ?_
    · change -inner ℝ (z + 0) (m (z + 0) - u) ≤ D * q z
      rw [add_zero, ← inner_neg_right, neg_sub]
      exact geo.diameter z _ hu _ (hm.mem _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h.moment geo.nonneg
  rw [mul_comm σ]
  linarith only [hw, hz]

/-- Summing the integrated stability estimate over rounds. -/
theorem Oracle.linear_bound (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (g : ℕ → E) (T : ℕ) (hu : u ∈ K) :
    ∑ t ∈ range T, inner ℝ (g t) (mean μ p m g η t - u) ≤
      η * L * D * (∑ t ∈ range T, q (g t) ^ 2) / 4 + σ * D / η := by
  let w (t : ℕ) := η • ∑ s ∈ range t, g s
  let P (t : ℕ) := potential μ p m u (w t)
  have hs (t : ℕ) : η * inner ℝ (g t) (mean μ p m g η t - u) ≤
      P (t+1) - P t + η ^ 2 * L * D * q (g t) ^ 2 / 4 := by
    have hw : w (t+1) = w t + η • g t := by simp [w, sum_range_succ, smul_add]
    unfold P
    rw [← hm.integral_gap h, hw]
    exact hm.step_bound h geo hη hu (w t) (g t)
  have hsum := sum_le_sum (s := range T) fun t _ => hs t
  rw [← mul_sum, sum_add_distrib, sum_range_sub, ← sum_div, ← mul_sum] at hsum
  have hp : P T - P 0 ≤ σ * D := by
    simpa [P, w] using hm.potential_bound h geo hu (w T)
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, mul_div_cancel₀ _ hη.ne']
  linarith only [hsum, hp]

/-- Corollary 5.9 with the improved coefficient. A single random
perturbation, fixed linear losses and no convexity requirement on K. -/
theorem Oracle.sampled_regret_sharp (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (g : ℕ → E) (T : ℕ) (hu : u ∈ K) :
    (∫ z, ∑ t ∈ range T, inner ℝ (g t) (play m g η t z - u) ∂law μ p) ≤
      η * L * D * (∑ t ∈ range T, q (g t) ^ 2) / 4 + σ * D / η := by
  have hi (t : ℕ) (_ : t ∈ range T) :
      Integrable (fun z => inner ℝ (g t) (play m g η t z - u)) (law μ p) :=
    hm.lin_int h geo hu (η • ∑ s ∈ range t, g s) (g t)
  rw [integral_finsetSum _ hi]
  simp_rw [hm.integral_gap h]
  exact hm.linear_bound h geo hη g T hu

/-- Theorem 5.8 with coefficient 1/4 on the stability term. -/
theorem Oracle.mean_regret_sharp (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (hu : u ∈ K)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T,
      f t (mean μ p m g η t) + inner ℝ (g t) (u - mean μ p m g η t) ≤ f t u) :
    ∑ t ∈ range T, (f t (mean μ p m g η t) - f t u) ≤
      η * L * D * (∑ t ∈ range T, q (g t) ^ 2) / 4 + σ * D / η := by
  refine le_trans (sum_le_sum (fun t ht => ?_)) (hm.linear_bound h geo hη g T hu)
  rw [inner_sub_right]
  have hs := hsub t (mem_range.mp ht)
  rw [inner_sub_right] at hs
  linarith only [hs]

/-- The minimizer of the sharp two-term estimate. -/
noncomputable def optimalRate (σ L G : ℝ) (T : ℕ) : ℝ := 2 * σ / (G * √(L * σ * T))

/-- The best uniform numerical coefficient of D G √(L σ T) is one.
The one-round example uses an actual first absolute moment. -/
theorem Oracle.optimal_regret (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hσ : 0 < σ) (hL : 0 < L) (hG : 0 < G) (hT : 0 < T)
    (hu : u ∈ K) (hg : ∀ t < T, q (g t) ≤ G)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T,
      f t (mean μ p m g (optimalRate σ L G T) t) +
        inner ℝ (g t) (u - mean μ p m g (optimalRate σ L G T) t) ≤ f t u) :
    ∑ t ∈ range T, (f t (mean μ p m g (optimalRate σ L G T) t) - f t u) ≤
      D * G * √(L * σ * T) := by
  have hη : 0 < optimalRate σ L G T := by unfold optimalRate; positivity
  refine (hm.mean_regret_sharp h geo hη hu hsub).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_sq_bound geo hg)
      (mul_nonneg (mul_nonneg hη.le h.L_nonneg) geo.nonneg))
    (show (0 : ℝ) ≤ 4 by norm_num)) le_rfl).trans_eq ?_
  unfold optimalRate
  have hp : 0 < √(L * σ * T) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

end LeanOCO.Chapter05.FPL
