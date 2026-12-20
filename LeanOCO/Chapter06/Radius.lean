module

public import LeanOCO.Chapter06.FKM
public import LeanOCO.Chapter06.Sphere
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ball smoothing with a variable radius

The derivative in the radius complements `sphere_gradient`, which differentiates
in the center. Together they compare a sphere average to a value on a convex
set, with no Lipschitz assumption. An interior extension permits jumps on the
boundary of the set.
-/

@[expose] public section

set_option autoImplicit false

namespace LeanOCO.Chapter06.FKM

open MeasureTheory Metric Filter LeanOCO.Chapter02
open scoped Gradient Pointwise Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {x u w y : E} {F G : E → ℝ} {δ R H t : ℝ}
local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

section Radial

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Average of a function over the sphere of radius `r` centered at `x`. -/
def sphereAverage (r : ℝ) (F : E → ℝ) (x : E) :=
  ∫ v : Dir, F (query r x v) ∂uniformSphere μ

/-- The radial derivative of the ball average is the area-to-volume ratio
times the excess of the boundary average over the ball average. -/
theorem ballSmooth_radius_deriv (hd : 0 < δ) (hf : Continuous F) (x : E) :
    HasDerivAt (fun r => ballSmooth μ r F x) (dimE / δ *
      (sphereAverage μ δ F x - ballSmooth μ δ F x)) δ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g := fun z => F (x+z)
  let f := fun (r : ℝ) (v : Dir) => Polar.shell g v r
  have hg : Continuous g := by unfold g; fun_prop
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f Polar.shell
    fun_prop
  let z := fun r => ∫ v, f r v ∂μ.toSphere
  have hz : Continuous z := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ.toSphere) hc isCompact_univ
  let I := fun r => ∫ s in (0 : ℝ)..r, z s
  let V := fun r : ℝ => μ.real (closedBall (0 : E) r)
  have hrep (r : ℝ) (hr : 0 < r) :
      I r = ∫ y in closedBall (0 : E) r, g y ∂μ := by
    have hi : Integrable (Function.uncurry f) ((volume.restrict (Set.uIoc 0 r)).prod μ.toSphere) := by
      rw [← Measure.restrict_univ (μ := μ.toSphere), Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_univ)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc (Set.Subset.refl _))
    unfold I z
    rw [intervalIntegral_integral_swap hi,
      (Polar.slices μ (by simpa : ‖(0:E)‖ < r) hg).2]
    simp only [Polar.slice, Polar.radius_zero hr, f]
  have he (r : ℝ) (hr : 0 < r) : ballSmooth μ r F x = I r / V r := by
    rw [ballSmooth_center, hrep r hr]
  have hi : HasDerivAt I (z δ) δ :=
    intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable _ _)
      (hz.stronglyMeasurableAtFilter _ _) hz.continuousAt
  have hvol : HasDerivAt V (dimE / δ * V δ) δ := by
    have hh := ((hasDerivAt_id' δ).pow (Module.finrank ℝ E)).mul_const (V 1)
    have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
    have hvs (r : ℝ) (hr : 0 < r) : V r = r ^ Module.finrank ℝ E * V 1 :=
      Measure.addHaar_real_closedBall' μ 0 hr.le
    have hp : δ ^ Module.finrank ℝ E = δ ^ (Module.finrank ℝ E - 1) * δ := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hvs δ hd, hp]
    convert hh.congr_of_eventuallyEq (f₁ := V) (by
      filter_upwards [lt_mem_nhds hd] with r hr using hvs r hr) using 1
    field_simp
  have hz' : z δ / V δ = dimE / δ * sphereAverage μ δ F x := by
    unfold z f Polar.shell g sphereAverage query uniformSphere
    rw [integral_const_mul, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have ha := Polar.normalization μ hd
    unfold V
    rw [div_eq_inv_mul, ← mul_assoc, ← ha]
    rw [mul_comm (_⁻¹ : ℝ), mul_assoc]; rfl
  have hv : 0 < V δ := ball_volume_pos μ hd
  rw [he δ hd]
  convert (hi.div hvol hv.ne').congr_of_eventuallyEq (f₁ := fun r => ballSmooth μ r F x)
    (by filter_upwards [lt_mem_nhds hd] with r hr using he r hr) using 1
  rw [mul_sub, ← hz']
  field_simp

end Radial

private theorem query_ball (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) {x : E} (hx : x ∈ shrink K δ) :
    closedBall x δ ⊆ K := by
  intro y hy
  have h : y - x ∈ closedBall (0 : E) δ := by
    simpa [mem_closedBall, dist_eq_norm] using hy
  simpa using query_mem hc hb hd hd' hx h

/-- The smaller sampling sphere is strictly inside the domain. -/
theorem query_mem_interior (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hx : x ∈ shrink K R) (v : Dir) :
    query δ x v ∈ interior K := by
  apply interior_maximal (show ball x R ⊆ K from
    ball_subset_closedBall.trans (query_ball hc hb (hd.trans hdR) hR hx)) isOpen_ball
  rw [mem_ball, query, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_eq_of_mem_sphere, Real.norm_of_nonneg hd.le, mul_one]
  exact hdR

private theorem smooth_point (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1)
    (hu : u ∈ K) (hH : 0 ≤ H) (hsc : StrongConvexOn K H F)
    (hunit : ∀ y ∈ K, |F y| ≤ 1)
    (hw : w = (1-R) • u) (ht : 0 < t) (ht' : t < 1)
    (hy : (1-t) • y + t • w = x)
    {v : E} (hv : v ∈ closedBall (0 : E) 1)
    (hyv : y + δ • v ∈ K) :
    F (x + (δ + t*(R-δ)) • v) ≤
      (1-t)*F (y + δ • v) + t*(F u + 2*R)
        - ((1-t)*t*(H/2)) * ‖(y-w)+(δ-R) • v‖^2 := by
  have hr := hd.trans hdR
  have hcv := hsc.convexOn (fun r => mul_nonneg (by positivity) (sq_nonneg r))
  have hwv : w + R • v ∈ K := by
    rw [hw]
    exact hcv.1 hu (hb hv) (sub_nonneg.mpr hR) hr.le (by ring)
  have hbnd : F (w+R • v) ≤ F u + 2*R := by
    rw [hw]
    have h := hcv.2 hu (hb hv) (sub_nonneg.mpr hR) hr.le (by ring)
    rw [smul_eq_mul, smul_eq_mul] at h
    exact h.trans (by nlinarith [(abs_le.mp (hunit _ (hb hv))).2, (abs_le.mp (hunit _ hu)).1])
  have h := hsc.2 hyv hwv (sub_nonneg.mpr ht'.le) ht.le (by ring)
  rw [smul_add, smul_add t, add_add_add_comm, hy, smul_smul, smul_smul,
      ← add_smul, show (1-t)*δ+t*R = δ+t*(R-δ) by ring,
      add_sub_add_comm, ← sub_smul, smul_eq_mul, smul_eq_mul] at h
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hbnd ht.le])

private theorem radius_norm (ht : 0 < t) (ht' : t < 1)
    (hy : (1-t) • y + t • w = x) (v : E) :
    2 * ‖x-w‖^2 ≤ ‖(y-w)+v‖^2 + ‖(y-w)+ -v‖^2 := by
  have e : x-w = (1-t) • (y-w) := by
    rw [← hy, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hn : ‖x-w‖ ≤ ‖y-w‖ := by
    rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht'.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_right]
  nlinarith [norm_nonneg (x-w), sq_nonneg ‖v‖]

variable [FiniteDimensional ℝ E]

private theorem local_extension (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hx : x ∈ shrink K R)
    (hcv : ConvexOn ℝ K F) :
    ∃ G : E → ℝ, Continuous G ∧ Set.EqOn G F (closedBall x ((R+δ)/2)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := closedBall x ((R+δ)/2)
  have ha : A ⊆ interior K :=
    (closedBall_subset_ball (by linarith : (R+δ)/2 < R)).trans
      (interior_maximal (ball_subset_closedBall.trans
        (query_ball hc hb (hd.trans hdR) hR hx)) isOpen_ball)
  have hn : A.Nonempty := ⟨x, mem_closedBall_self (by linarith)⟩
  let P := projection hn isClosed_closedBall (convex_closedBall x _)
  have hp : ∀ z, IsProjection A z (P z) :=
    projection_spec hn isClosed_closedBall (convex_closedBall x _)
  refine ⟨F ∘ P, (hcv.continuousOn_interior.mono ha).comp_continuous
    (projection_continuous (convex_closedBall x _) hp) (fun z => (hp z).mem), ?_⟩
  intro z hz
  have h := (hp z).minimizes z hz
  rw [sub_self, norm_zero] at h
  have hz' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact congrArg F hz'.symm

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
private theorem pair_average {g f : E → ℝ} (hf : Continuous f) (hg : Continuous g) {a c : ℝ}
    (hp : ∀ v ∈ closedBall (0 : E) 1, f v + f (-v) ≤ a * (g v + g (-v)) + 2*c) :
    (∫ v in closedBall (0 : E) 1, f v ∂μ) / μ.real (closedBall (0 : E) 1) ≤
    a * ((∫ v in closedBall (0 : E) 1, g v ∂μ) / μ.real (closedBall (0 : E) 1)) + c := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) 1
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hn : (fun z : E => -z) ⁻¹' S = S := by
    ext z; simp [S, mem_closedBall]
  have he (w : E → ℝ) : (∫ z in S, w (-z) ∂μ) = ∫ z in S, w z ∂μ := by
    have h := (Measure.measurePreserving_neg μ).setIntegral_preimage_emb
      measurableEmbedding_neg w S
    rw [hn] at h
    exact h
  have hh : (∫ v in S, f v + f (-v) ∂μ) ≤ ∫ v in S, a*(g v + g (-v)) + 2*c ∂μ := by
    apply setIntegral_mono_on (hi (by fun_prop)) (hi (by fun_prop)) measurableSet_closedBall
    exact hp
  rw [integral_add (hi hf) (hi (w := fun z => f (-z)) (by fun_prop)), he,
      integral_add (hi (w := fun z => a*(g z + g (-z))) (by fun_prop)) (hi continuous_const), integral_const_mul,
      integral_add (hi hg) (hi (w := fun z => g (-z)) (by fun_prop)), he,
      setIntegral_const, smul_eq_mul] at hh
  have hvol := ball_volume_pos μ (E := E) (δ := 1) (by norm_num)
  unfold S at hh
  field_simp
  linarith only [hh]

/- Pair v with −v to cancel the cross term in the strong-convexity penalty.
The comparator's value is bounded pointwise, so no boundary integral of F
is needed even for a loss with jumps at the boundary. -/
omit [Nontrivial E] in
private theorem radius_mix (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1)
    (hx : x ∈ shrink K R) (hu : u ∈ K) (hH : 0 ≤ H) (hsc : StrongConvexOn K H F)
    (hunit : ∀ y ∈ K, |F y| ≤ 1)
    (hg : Continuous G) (he : Set.EqOn G F (closedBall x ((R+δ)/2)))
    (hw : w = (1-R) • u) (ht : 0 < t) (ht' : t < 1)
    (hy : (1-t) • y + t • w = x) (hnear : dist y x + δ ≤ (R+δ)/2)
    (hr : δ+t*(R-δ) ≤ (R+δ)/2) :
    ballSmooth μ (δ+t*(R-δ)) G x ≤ (1-t)*ballSmooth μ δ G y +
      (t*(F u+2*R) - ((1-t)*t*(H/2))*‖x-w‖^2) := by
  have hrp : 0 < δ+t*(R-δ) := add_pos hd (mul_pos ht (sub_pos.mpr hdR))
  rw [ballSmooth_unitBall μ hrp, ballSmooth_unitBall μ hd]
  apply pair_average μ (by fun_prop) (by fun_prop)
  intro v hv
  have hpt (q : E) (hq : q ∈ closedBall (0 : E) 1) :
      G (x + (δ + t*(R-δ)) • q) ≤
      (1-t)*G (y + δ • q) + t*(F u + 2*R)
        - ((1-t)*t*(H/2)) * ‖(y-w)+(δ-R) • q‖^2 := by
    have hq' : ‖q‖ ≤ 1 := by simpa [mem_closedBall] using hq
    have hyq : y + δ • q ∈ closedBall x ((R+δ)/2) := by
      rw [mem_closedBall]
      refine (dist_triangle _ y _).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
      linarith only [hnear, mul_le_of_le_one_right hd.le hq']
    have hxq : x + (δ + t*(R-δ)) • q ∈ closedBall x ((R+δ)/2) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hrp.le]
      exact (mul_le_of_le_one_right hrp.le hq').trans hr
    rw [he hyq, he hxq]
    exact smooth_point hb hd hdR hR hu hH hsc hunit hw ht ht' hy hq
      (query_ball hc hb (hd.trans hdR) hR hx
        (closedBall_subset_closedBall (by linarith : (R+δ)/2 ≤ R) hyq))
  have hp := hpt v hv
  have hm := hpt (-v) (by simpa [mem_closedBall] using hv)
  rw [smul_neg (δ-R)] at hm
  have hcoeff : 0 ≤ ((1-t)*t*(H/2)) := by
    have := sub_pos.mpr ht'
    positivity
  linarith only [hp, hm,
    mul_le_mul_of_nonneg_left (radius_norm ht ht' hy ((δ-R) • v)) hcoeff]

/- Compare the path (x, δ+t(R−δ)) with a mixture of (y(t),δ) and (w,R).
The choice (1−t)y(t)+tw=x keeps the first path's center fixed. The two
right derivatives at zero therefore use just the radial and FKM identities. -/
set_option maxHeartbeats 1000000 in
private theorem path_tangent (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hmatch : R - δ = δ / dimE)
    (hx : x ∈ shrink K R) (hu : u ∈ K) (hH : 0 ≤ H) (hsc : StrongConvexOn K H F)
    (hunit : ∀ y ∈ K, |F y| ≤ 1)
    (hg : Continuous G) (he : Set.EqOn G F (closedBall x ((R+δ)/2)))
    (hw : w = (1-R) • u) :
    sphereAverage μ δ G x - F u + H/2 * ‖x - w‖^2 ≤
      inner ℝ (x - w) (∫ v, estimate δ G x v ∂uniformSphere μ) + 2*R := by
  let r := fun t : ℝ => δ + t*(R-δ)
  let y := fun t : ℝ => w + (1-t)⁻¹ • (x-w)
  let B := ballSmooth μ δ G
  let g := ∫ v, estimate δ G x v ∂uniformSphere μ
  let a := fun t : ℝ => ballSmooth μ (r t) G x
  let b := fun t : ℝ => (1-t)*B (y t) +
      (t*(F u+2*R) - ((1-t)*t*(H/2))*‖x-w‖^2)
  have hr0 : r 0 = δ := by simp [r]
  have hy0 : y 0 = x := by simp [y]
  have hr : HasDerivAt r (R-δ) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (R-δ)).const_add δ)
  have ha : HasDerivAt a (sphereAverage μ δ G x - B x) 0 := by
    have h : HasDerivAt (fun s => ballSmooth μ s G x)
        (dimE/δ*(sphereAverage μ δ G x - B x)) (r 0) := by
      rw [hr0]
      exact ballSmooth_radius_deriv μ hd hg x
    have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
    convert h.comp 0 hr using 1
    · rfl
    rw [hmatch]
    field_simp
  have hy : HasDerivAt y (x-w) 0 := by
    simpa [y] using (((((hasDerivAt_id' (0:ℝ)).const_sub 1).inv
      (by norm_num)).smul_const (x-w)).const_add w)
  have hgrad : HasGradientAt B g (y 0) := by
    rw [hy0]
    exact sphere_gradient μ hd hg x
  have hb' : HasDerivAt b (inner ℝ (x-w) g - B x +
      (F u + 2*R - H/2 * ‖x-w‖^2)) 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    have h := ((hi.const_sub 1).mul (hgrad.hasFDerivAt.comp_hasDerivAt 0 hy)).add
      ((hi.mul_const (F u + 2*R)).sub
        ((((hi.const_sub 1).mul hi).mul_const (H/2)).mul_const (‖x-w‖^2)))
    convert h using 1
    · rfl
    simp only [Function.comp_apply, sub_zero, one_mul, hy0,
      InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm (x-w)]
    ring
  have h0 : a 0 = b 0 := by simp [a, b, hr0, hy0, B]
  have hr_near : ∀ᶠ t in 𝓝[>] (0:ℝ), r t < (R+δ)/2 := by
    have h := hr.continuousAt.eventually (gt_mem_nhds
      (show r 0 < (R+δ)/2 by rw [hr0]; linarith))
    exact h.filter_mono nhdsWithin_le_nhds
  have hy_near : ∀ᶠ t in 𝓝[>] (0:ℝ), dist (y t) x + δ < (R+δ)/2 := by
    have h := ((hy.continuousAt.dist (continuousAt_const (y := x))).add
      (continuousAt_const (y := δ))).eventually
        (gt_mem_nhds (show dist (y 0) x + δ < (R+δ)/2 by
          rw [hy0, dist_self]; linarith))
    exact h.filter_mono nhdsWithin_le_nhds
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hb'.sub ha)
  have hle : 0 ≤ (inner ℝ (x-w) g - B x +
      (F u + 2*R - H/2 * ‖x-w‖^2)) - (sphereAverage μ δ G x - B x) := by
    apply ge_of_tendsto (h.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), hr_near, hy_near] with t ht htr hty
    simp only [zero_add, Pi.sub_apply, h0, sub_self, sub_zero, smul_eq_mul]
    have hxy : (1-t) • y t + t • w = x := by
      unfold y
      rw [smul_add, smul_inv_smul₀ (sub_pos.mpr ht.2).ne',
        sub_smul, one_smul]
      abel
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr
      (radius_mix μ hc hb hd hdR hR hx hu hH hsc hunit hg he hw ht.1 ht.2 hxy hty.le htr.le))
  unfold g at hle
  linarith only [hle]

/-- A single FKM estimate controls the loss incurred at the smaller
radius, compared with any fixed decision in the original domain. Taking
`H = 0` gives the convex case. Only the small sphere is sampled. -/
theorem two_radius_bound (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hmatch : R - δ = δ / dimE)
    (hx : x ∈ shrink K R) (hu : u ∈ K) (hH : 0 ≤ H) (hsc : StrongConvexOn K H F)
    (hunit : ∀ y ∈ K, |F y| ≤ 1) :
    sphereAverage μ δ F x - F u + H/2 * ‖x - (1-R) • u‖^2 ≤
      inner ℝ (x - (1-R) • u) (∫ v, estimate δ F x v ∂uniformSphere μ) + 2*R := by
  have hcv := hsc.convexOn (fun r => mul_nonneg (by positivity) (sq_nonneg r))
  obtain ⟨G, hg, he⟩ := local_extension hc hb hd hdR hR hx hcv
  have hq (v : Dir) : G (query δ x v) = F (query δ x v) := by
    apply he
    rw [mem_closedBall, query, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_eq_of_mem_sphere, Real.norm_of_nonneg hd.le, mul_one]
    linarith
  have h := path_tangent μ hc hb hd hdR hR hmatch hx hu hH hsc hunit hg he rfl
  simpa only [sphereAverage, estimate, hq] using h

end

end LeanOCO.Chapter06.FKM
