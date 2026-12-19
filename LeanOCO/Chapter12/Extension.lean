module

public import LeanOCO.Chapter02.Projection
public import LeanOCO.Chapter06.Sphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Ball smoothing of distance-penalized losses

Hazan, *Introduction to Online Convex Optimization*, Definition 12.3
and Lemma 12.4. We retain the exact average radius of the ball. A loss
with Lipschitz constant G generally has constant 2G after penalization.
-/

@[expose] public section

namespace LeanOCO.Chapter12

open MeasureTheory Metric LeanOCO.Chapter02 LeanOCO.Chapter06
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E → E} {K : Set E} {f : E → ℝ} {G κ : ℝ≥0} {δ : ℝ}

noncomputable def distance (p : E → E) (x : E) : ℝ := ‖x - p x‖

omit [InnerProductSpace ℝ E] in
theorem distance_zero (hp : ∀ x, IsProjection K x (p x)) {u : E} (hu : u ∈ K) :
    distance p u = 0 := by
  apply le_antisymm _ (norm_nonneg _)
  simpa only [sub_self, norm_zero] using (hp u).minimizes _ hu

omit [InnerProductSpace ℝ E] in
theorem distance_lipschitz (hp : ∀ x, IsProjection K x (p x)) :
    LipschitzWith 1 (distance p) := by
  have aux (x y : E) : distance p x - distance p y ≤ ‖x-y‖ := by
    unfold distance
    linarith only [(hp x).minimizes _ (hp y).mem, norm_sub_le_norm_sub_add_norm_sub x y (p y)]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by linarith only [aux x y, aux y x, norm_sub_rev x y], aux x y⟩

theorem distance_convex (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K) :
    ConvexOn ℝ Set.univ (distance p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  refine le_trans ((hp _).minimizes _ (hK (hp x).mem (hp y).mem ha hb hab)) ?_
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact le_rfl

noncomputable def penalize (p : E → E) (κ : ℝ≥0) (f : E → ℝ) (x : E) : ℝ :=
  f x + κ * distance p x

theorem penalty_convex (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K)
    (hf : ConvexOn ℝ Set.univ f) (κ : ℝ≥0) : ConvexOn ℝ Set.univ (penalize p κ f) := by
  exact hf.add ((distance_convex hp hK).smul κ.coe_nonneg)

omit [InnerProductSpace ℝ E] in
theorem penalty_lipschitz (hp : ∀ x, IsProjection K x (p x)) (hf : LipschitzWith G f)
    (κ : ℝ≥0) : LipschitzWith (G+κ) (penalize p κ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, penalize, penalize, add_sub_add_comm, ← mul_sub, NNReal.coe_add, add_mul]
  have h := (distance_lipschitz hp).norm_sub_le x y
  rw [NNReal.coe_one, one_mul] at h
  rw [dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add (hf.norm_sub_le x y) ?_)
  rw [norm_mul, Real.norm_of_nonneg κ.coe_nonneg]
  exact mul_le_mul_of_nonneg_left h κ.coe_nonneg

omit [InnerProductSpace ℝ E] in
theorem projection_penalty (p : E → E) (hf : LipschitzWith G f) (x : E) :
    f (p x) ≤ penalize p G f x := by
  have h := hf.norm_sub_le (p x) x
  rw [norm_sub_rev (p x) x, Real.norm_eq_abs] at h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Definition 12.3 generalized to any projection p and nonnegative penalty κ. -/
noncomputable def extension (p : E → E) (κ : ℝ≥0) (δ : ℝ) (f : E → ℝ) :=
  ballSmooth μ δ (penalize p κ f)

/-- Central symmetry and convexity put a lower bound on every ball average. -/
theorem le_ballSmooth (hδ : 0 < δ) (hf : ConvexOn ℝ Set.univ f)
    (hfc : Continuous f) (x : E) : f x ≤ ballSmooth μ δ f x := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) δ
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have he : Neg.neg ⁻¹' S = S := by ext z; simp [S, mem_closedBall]
  have hneg : MeasurePreserving (Neg.neg : E → E) μ μ := by
    refine ⟨measurable_neg, ?_⟩
    simpa [abs_inv, abs_pow] using Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)
  have hs : (∫ z in S, f (x + z) ∂μ) = ∫ z in S, f (x + -z) ∂μ := by
    rw [← hneg.setIntegral_preimage_emb
      measurableEmbedding_neg (fun z => f (x + z)) S, he]
  have hi₁ := hi (w := fun z => f (x+z)) (by fun_prop)
  have hi₂ := hi (w := fun z => f (x + -z)) (by fun_prop)
  have hl : (∫ _ in S, 2 * f x ∂μ) ≤ ∫ z in S, f (x + z) + f (x + -z) ∂μ := by
    refine setIntegral_mono_on (hi continuous_const) (hi₁.add hi₂) measurableSet_closedBall ?_
    intro z _
    have h := hf.2 (Set.mem_univ (x+z)) (Set.mem_univ (x + -z))
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ x,
      smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul,
      smul_eq_mul, smul_eq_mul] at h
    linarith only [h]
  rw [setIntegral_const, smul_eq_mul, integral_add hi₁ hi₂, ← hs] at hl
  rw [ballSmooth_center, le_div_iff₀ (ball_volume_pos μ hδ)]
  unfold S at hl
  linarith only [hl]

theorem projection_le_extension (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K)
    (hδ : 0 < δ) (hf : ConvexOn ℝ Set.univ f) (hl : LipschitzWith G f) (x : E) :
    f (p x) ≤ extension μ p G δ f x :=
  (projection_penalty p hl x).trans
    (le_ballSmooth μ hδ (penalty_convex hp hK hf G) (penalty_lipschitz hp hl G).continuous x)

private theorem extension_split (hp : ∀ x, IsProjection K x (p x)) (hf : Continuous f)
    (κ : ℝ≥0) (δ : ℝ) (x : E) :
    extension μ p κ δ f x = ballSmooth μ δ f x + κ * ballSmooth μ δ (distance p) x := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w (closedBall x δ) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  unfold extension ballSmooth penalize
  rw [integral_add (hi hf) (hi ((distance_lipschitz hp).continuous.const_mul (κ : ℝ))),
    integral_const_mul, add_div, mul_div_assoc]

/-- Lemma 12.3(2) of arXiv v3. Projection improves the extension up to δG
by applying Jensen to the distance penalty alone. -/
theorem projection_extension (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K)
    (hδ : 0 < δ) (hl : LipschitzWith G f) (x : E) :
    extension μ p G δ f (p x) ≤ extension μ p G δ f x + δ * G := by
  have h₁ := (ballSmooth_lipschitz μ hδ hl).norm_sub_le (p x) x
  rw [Real.norm_eq_abs, norm_sub_rev (p x) x] at h₁
  have h₂ := le_ballSmooth μ hδ (distance_convex hp hK) (distance_lipschitz hp).continuous x
  have h₃ := (abs_le.mp (ballSmooth_approx μ hδ (distance_lipschitz hp) (p x))).2
  rw [distance_zero hp (hp x).mem, sub_zero, NNReal.coe_one, mul_one] at h₃
  rw [extension_split μ hp hl.continuous, extension_split μ hp hl.continuous]
  change |_ - _| ≤ (G : ℝ) * distance p x at h₁
  linarith only [(abs_le.mp h₁).2, mul_le_mul_of_nonneg_left h₂ G.coe_nonneg,
    mul_le_mul_of_nonneg_left h₃ G.coe_nonneg]


variable [Nontrivial E]
local notation "d" => (Module.finrank ℝ E : ℝ)

/-- The mean radius of the d-dimensional ball is δd/(d+1). -/
theorem integral_radius (hδ : 0 < δ) :
    (∫ z in closedBall (0 : E) δ, ‖z‖ ∂μ) =
      μ.real (closedBall (0 : E) δ) * (δ * d / (d+1)) := by
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hs : Polar.slice δ (fun z : E => ‖z‖) 0 = fun _ => δ ^ (Module.finrank ℝ E + 1) / (d+1) := by
    funext u
    rw [Polar.slice, Polar.radius_zero hδ]
    calc
      _ = ∫ r in (0 : ℝ)..δ, r ^ Module.finrank ℝ E := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le hδ.le] at hr
        rw [Polar.shell, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1,
          ← pow_succ, Nat.sub_add_cancel hn]
      _ = _ := by rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [(Polar.slices μ (δ := δ) (h := (0 : E)) (by simpa) continuous_norm).2, hs,
    integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ,
    Measure.addHaar_real_closedBall μ _ hδ.le, pow_succ]
  ring

/-- A sharp form of the smoothing error for general Lipschitz losses. -/
theorem smoothing_error (hδ : 0 < δ) (hl : LipschitzWith G f) (x : E) :
    ballSmooth μ δ f x - f x ≤ G * (δ * d / (d+1)) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) δ
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have h : (∫ z in S, f (x + z) ∂μ) ≤ ∫ z in S, f x + (G : ℝ) * ‖z‖ ∂μ := by
    have hc := hl.continuous
    refine setIntegral_mono_on (hi (by fun_prop)) (hi (by fun_prop)) measurableSet_closedBall ?_
    intro z _
    have hi' := hl.norm_sub_le (x+z) x
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hi'
    linarith only [(abs_le.mp hi').2]
  unfold S at *
  rw [integral_add (hi continuous_const) (hi (continuous_norm.const_mul (G : ℝ))),
    setIntegral_const, smul_eq_mul, integral_const_mul, integral_radius μ hδ] at h
  rw [ballSmooth_center, sub_le_iff_le_add, div_le_iff₀ (ball_volume_pos μ hδ)]
  linarith only [h]

/-- A sharper form of Lemma 12.4(1) accounting for the Lipschitz constant of
the penalty. Convexity controls the sign of the error. -/
theorem extension_error (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K)
    (hδ : 0 < δ) (hf : ConvexOn ℝ Set.univ f) (hl : LipschitzWith G f)
    (κ : ℝ≥0) {x : E} (hx : x ∈ K) :
    |extension μ p κ δ f x - f x| ≤ ((G : ℝ) + κ) * (δ * d / (d+1)) := by
  have hh := penalty_lipschitz hp hl κ
  have h₁ := le_ballSmooth μ hδ (penalty_convex hp hK hf κ) hh.continuous x
  have h₂ := smoothing_error μ hδ hh x
  have he : penalize p κ f x = f x := by rw [penalize, distance_zero hp hx, mul_zero, add_zero]
  rw [he] at h₁ h₂
  rw [extension, abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact h₂

/-- For K = {0} and f(x) = ‖x‖ the corrected bound is attained.
Already in dimension two it exceeds δG at κ = G = 1. -/
theorem extension_counterexample (hd : 1 < d) (hδ : 0 < δ) :
    (∀ x : E, IsProjection ({0} : Set E) x 0) ∧
    LipschitzWith 1 (fun x : E => ‖x‖) ∧ ConvexOn ℝ Set.univ (fun x : E => ‖x‖) ∧
    δ < extension μ (fun _ => 0) 1 δ (fun z : E => ‖z‖) 0 := by
  refine ⟨fun x => ⟨rfl, ?_⟩, lipschitzWith_one_norm, convexOn_univ_norm, ?_⟩
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
  · have he : penalize (fun _ : E => 0) 1 (fun z => ‖z‖) = fun z => 2 * ‖z‖ := by
      funext z
      simp [penalize, distance, two_mul]
    rw [extension, he, ballSmooth, integral_const_mul, integral_radius μ hδ]
    have hp := ball_volume_pos μ hδ
    field_simp
    linarith only [hd]

/-- The example persists for a closed ball of small positive radius,
so the counterexample also allows a decision set with interior. -/
theorem extension_ball_counterexample (hd : 1 < d) (hδ : 0 < δ)
    {r : ℝ} (hr : 0 < r) (hs : r < δ * (d-1) / (d+1)) :
    ∃ p : E → E, (∀ x, IsProjection (closedBall 0 r) x (p x)) ∧
      δ < extension μ p 1 δ (fun z : E => ‖z‖) 0 := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let K := closedBall (0 : E) r
  have hn : K.Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  let p := projection hn isClosed_closedBall (convex_closedBall _ _)
  have hp : ∀ x, IsProjection K x (p x) :=
    projection_spec hn isClosed_closedBall (convex_closedBall _ _)
  refine ⟨p,hp,?_⟩
  let F := penalize p 1 (fun z => ‖z‖)
  let S := closedBall (0 : E) δ
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hc : Continuous F := (penalty_lipschitz hp lipschitzWith_one_norm 1).continuous
  have hm : (∫ z in S, 2 * ‖z‖ ∂μ) ≤ ∫ z in S, F z + r ∂μ := by
    refine setIntegral_mono_on (hi (by fun_prop)) ((hi hc).add (hi continuous_const))
      measurableSet_closedBall ?_
    intro z _
    have hz : ‖p z‖ ≤ r := by simpa [K, mem_closedBall] using (hp z).mem
    simp only [F,penalize,distance,NNReal.coe_one,one_mul]
    linarith only [norm_le_norm_add_norm_sub' z (p z), hz]
  rw [integral_const_mul, integral_add (hi hc) (hi continuous_const),
    setIntegral_const, smul_eq_mul] at hm
  unfold S at hm
  rw [integral_radius μ hδ] at hm
  have hv := ball_volume_pos μ hδ
  have he : δ + r < 2 * (δ * d / (d+1)) := by
    field_simp at hs ⊢
    linarith only [hs]
  change δ < (∫ z in closedBall (0 : E) δ, F z ∂μ) / _
  rw [lt_div_iff₀ hv]
  linarith only [hm,mul_lt_mul_of_pos_left he hv]

omit [Nontrivial E] in
/-- Lemma 12.4(1) in the revised text. Lemma 2.8 applies directly
to the penalized loss, which agrees with f on K. -/
theorem extension_error_book (hp : ∀ x, IsProjection K x (p x)) (hδ : 0 < δ)
    (hl : LipschitzWith G f) {x : E} (hx : x ∈ K) :
    |extension μ p G δ f x - f x| ≤ 2 * G * δ := by
  have h := ballSmooth_approx μ hδ (penalty_lipschitz hp hl G) x
  have he : penalize p G f x = f x := by rw [penalize, distance_zero hp hx, mul_zero, add_zero]
  rw [he, NNReal.coe_add, ← two_mul, mul_comm δ] at h
  exact h

end LeanOCO.Chapter12
