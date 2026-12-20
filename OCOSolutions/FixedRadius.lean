module

public import OCOSolutions.Geometry

@[expose] public section

/-!
# Exercise 6.5, fixed sampling radius

The comparison requires a Lipschitz bound only on the action set. Extend
each loss by projection to apply the sphere formula. Every possible
query and every comparator stay in the set, so this leaves the entire
adaptive recursion unchanged.
-/

set_option autoImplicit false

namespace OCOSolutions.Geometry

open MeasureTheory Metric LeanOCO.Chapter02 LeanOCO.Chapter06.FKM
open scoped NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {K : Set E} {u x : E} {δ H : ℝ} {G : ℝ≥0} {f g : ℕ → E → ℝ}

local notation "dimE" => (Module.finrank ℝ E : ℝ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- An extension away from K changes neither the queried losses nor any
subsequent iterate, even for a history-dependent sequence of centers. -/
theorem one_query_congr (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hu : u ∈ K) {P : E → E}
    (hp : ∀ y, IsProjection (shrink K δ) y (P y)) (he : ∀ t, Set.EqOn (f t) (g t) K)
    (t k : ℕ) (hx : x ∈ shrink K δ) :
    expectedGap μ false P δ H 0 f u t k x = expectedGap μ false P δ H 0 g u t k x := by
  induction k generalizing t x with
  | zero => rw [expectedGap, expectedGap]
  | succ k ih =>
    rw [expectedGap, expectedGap]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun v => ?_
    have hq := he t (query_feasible hc hb hd hd' hx v)
    have hn : nextPoint false P δ H 0 t (f t) x v = nextPoint false P δ H 0 t (g t) x v := by
      simp only [nextPoint, estimator, Bool.false_eq_true, ite_false, estimate, hq]
    have hm : nextPoint false P δ H 0 t (g t) x v ∈ shrink K δ := (hp _).mem
    change f t (query δ x v) - f t u + _ = g t (query δ x v) - g t u + _
    rw [hq, he t hu, hn, ih (t+1) hm]

/-- The one-query perturbation and OGD costs for any fixed radius, with
strong convexity, Lipschitzness, and boundedness restricted to K. -/
theorem one_query_radius (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) {T : ℕ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hl : ∀ t, LipschitzOnWith G (f t) K)
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1) :
    expectedGap μ false (projector hk hc hb δ) δ H 0 f u 0 T 0 ≤
      (G + 2 : ℝ) * T * δ + dimE^2 * (1 + Real.log T) / (2*H*δ^2) := by
  let P := projection ⟨u,hu⟩ hk.isClosed hc
  have hp : ∀ y, IsProjection K y (P y) := projection_spec _ _ _
  let F := fun t y => f t (P y)
  have he (t : ℕ) : Set.EqOn (f t) (F t) K := by
    intro y hy
    have h := (hp y).minimizes y hy
    rw [sub_self, norm_zero] at h
    exact congrArg (f t) (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))))
  have hl' (t : ℕ) : LipschitzWith G (F t) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    refine ((hl t).dist_le_mul _ (hp y).mem _ (hp z).mem).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [dist_eq_norm] using (hp y).nonexpansive (hp z) hc
  have hs (t : ℕ) : StrongConvexOn K H (F t) := by
    refine ⟨hc, ?_⟩
    intro y hy z hz a b ha hb' hab
    rw [← he t (hc hy hz ha hb' hab), ← he t hy, ← he t hz]
    exact (hsc t).2 hy hz ha hb' hab
  have hunit' : ∀ t, ∀ z ∈ K, |F t z| ≤ 1 := fun t z _ => hunit t _ (hp z).mem
  rw [one_query_congr μ hc hb hd hd' hu (P := projector hk hc hb δ)
    (projection_spec _ _ _) he 0 T (zero_mem hb δ)]
  exact one_query_radius_global μ hk hc hb hd hd' hu hH hs hl' hunit'

/-- Balancing the perturbation and estimation costs improves the
logarithmic factor to its cube root. -/
theorem one_query_tuned (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) {T : ℕ} (hT : 0 < T)
    (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hl : ∀ t, LipschitzOnWith G (f t) K)
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1) :
    let δ := ((1 + Real.log T) / T) ^ (1/3 : ℝ)
    expectedGap μ false (projector hk hc hb δ) δ H 0 f u 0 T 0 ≤
      (G + 2 + dimE^2 / (2*H)) * (T : ℝ)^(2/3 : ℝ) * (1 + Real.log T)^(1/3 : ℝ) := by
  let δ := ((1 + Real.log T) / T) ^ (1/3 : ℝ)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hlT := Real.log_nonneg ht'
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    unfold δ
    apply Real.rpow_le_one (by positivity) _ (by norm_num)
    rw [div_le_one ht]
    linarith [Real.log_le_sub_one_of_pos ht]
  have hcube : δ^3 = (1 + Real.log T) / T := by
    unfold δ
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have he : (T : ℝ) * δ = (T : ℝ)^(2/3 : ℝ) * (1 + Real.log T)^(1/3 : ℝ) := by
    unfold δ
    rw [Real.div_rpow (by positivity) ht.le, ← mul_div_assoc,
      div_eq_iff (by positivity), mul_right_comm _ ((1 + Real.log T)^(1/3 : ℝ)),
      ← Real.rpow_add ht]
    norm_num
  refine (one_query_radius μ hk hc hb (T := T) hδ hδ' hu hH hsc hl hunit).trans_eq ?_
  calc
    _ = (G + 2 + dimE^2 / (2*H)) * ((T : ℝ) * δ) := by
      rw [← (eq_div_iff ht.ne').mp hcube]
      field_simp
    _ = _ := by rw [he, mul_assoc]

end
end OCOSolutions.Geometry
