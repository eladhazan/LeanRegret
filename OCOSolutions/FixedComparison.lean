module

public import OCOSolutions.TwoRadii

@[expose] public section

/-!
# Exercise 6.5. Fixed radii for bounded strongly convex losses

The learner projects onto the domain contracted by R and queries a
strictly smaller sphere of radius δ. This makes the cost continuous at
every query, even if a loss is discontinuous on the boundary. The
potential therefore compares the actual expected costs to a fixed
comparator using the two-radius inequality.
-/

set_option autoImplicit false
namespace OCOSolutions.Geometry

open MeasureTheory Metric
open scoped Pointwise
open LeanOCO.Chapter02 LeanOCO.Chapter06 LeanOCO.Chapter06.FKM

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {x u : E} {δ R H : ℝ} {f : ℕ → E → ℝ} {P : E → E}
local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

private def rawStep (δ H : ℝ) (t : ℕ) (F : E → ℝ) (z : E) (v : Dir) :=
  z - (inverseStep H 0 (t+1))⁻¹ • estimate δ F z v

private theorem continuous_rawStep {A : Type*} [TopologicalSpace A]
    (t : ℕ) (H : ℝ) {F : E → ℝ} {p : A → E} {v : A → Dir}
    (hpc : Continuous p) (hv : Continuous v)
    (hf : Continuous (fun a => F (query δ (p a) (v a)))) :
    Continuous (fun a => rawStep δ H t F (p a) (v a)) := by
  unfold rawStep estimate
  exact hpc.sub (continuous_const.smul
    ((continuous_const.mul hf).smul (continuous_subtype_val.comp hv)))

private theorem fixed_projection {z w g : E} {a M : ℝ} (ha : 0 < a)
    (hd : ‖z-w‖ ≤ ‖x - a⁻¹ • g - w‖) (hg : ‖g‖ ≤ M) :
    a/2 * ‖z-w‖^2 + inner ℝ (x-w) g ≤ a/2 * ‖x-w‖^2 + M^2 / (2*a) := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [show x - a⁻¹ • g - w = x - w - a⁻¹ • g by abel,
      norm_sub_sq_real (x-w) (a⁻¹ • g), norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), real_inner_smul_right] at hs
  have hb := pow_le_pow_left₀ (norm_nonneg _) hg 2
  field_simp at hs ⊢
  linarith only [hs, hb]

private def fixedCost (H M R : ℝ) (t : ℕ) : ℝ :=
  2 * R * t + M^2 / (2*H) * (harmonic t : ℝ)

private theorem fixedCost_step (hH : 0 < H) (M R : ℝ) (t : ℕ) :
    fixedCost H M R (t+1) = fixedCost H M R t +
      M^2 / (2 * inverseStep H 0 (t+1)) + 2*R := by
  simp only [fixedCost, inverseStep, harmonic_succ, Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast, Nat.cast_succ, zero_add]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem continuous_fixed_future (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1)
    (hp : ∀ y, IsProjection (shrink K R) y (P y)) (hf : ∀ t, ConvexOn ℝ K (f t))
    (H : ℝ) (u : E) (t k : ℕ) :
    Continuous (fun y => expectedGap μ false P δ H 0 f u t k (P y)) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction k generalizing t with
  | zero => simp only [expectedGap]; exact continuous_const
  | succ k ih =>
    let r := fun (y : E) (v : Dir) => f t (query δ (P y) v) - f t u +
      expectedGap μ false P δ H 0 f u (t+1) k (P (rawStep δ H t (f t) (P y) v))
    have hpc : Continuous (fun a : E × Dir => P a.1) :=
      (projection_continuous (shrink_convex hc R) hp).comp continuous_fst
    have hv : Continuous (fun a : E × Dir => a.2) := continuous_snd
    have hfq : Continuous (fun a : E × Dir => f t (query δ (P a.1) a.2)) := by
      apply (hf t).continuousOn_interior.comp_continuous
      · unfold query
        exact hpc.add (continuous_const.smul (continuous_subtype_val.comp hv))
      · exact fun a => query_interior hc hb hd hdR hR (hp a.1).mem a.2
    have hr : Continuous (Function.uncurry r) :=
      (hfq.sub continuous_const).add ((ih (t+1)).comp (continuous_rawStep t H hpc hv hfq))
    have h := continuous_parametric_integral_of_continuous (μ := uniformSphere μ)
      hr isCompact_univ
    simp only [Measure.restrict_univ] at h
    convert h using 1
    funext y
    rw [expectedGap]
    rfl

set_option maxHeartbeats 1200000 in
private theorem fixed_recursion (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hdR : δ < R) (hR : R ≤ 1) (hmatch : R - δ = δ / dimE)
    (hp : ∀ y, IsProjection (shrink K R) y (P y)) (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1)
    (t k : ℕ) (hx : x ∈ shrink K R) :
    expectedGap μ false P δ H 0 f u t k x ≤
      inverseStep H 0 t / 2 * ‖x - (1-R) • u‖^2 +
      fixedCost H (dimE/δ) R (t+k) - fixedCost H (dimE/δ) R t := by
  have hcv (i) := (hsc i).convexOn (fun r => mul_nonneg (by positivity) (sq_nonneg r))
  induction k generalizing t x with
  | zero =>
    rw [expectedGap, Nat.add_zero, add_sub_cancel_right]
    unfold inverseStep
    positivity
  | succ k ih =>
    let w := (1-R) • u
    let a := inverseStep H 0 (t+1) / 2 * ‖x-w‖^2 +
      fixedCost H (dimE/δ) R (t+(k+1)) - fixedCost H (dimE/δ) R t - 2*R
    let ℓ := InnerProductSpace.toDual ℝ E (x-w)
    have hq : Continuous (fun v : Dir => f t (query δ x v)) := by
      apply (hcv t).continuousOn_interior.comp_continuous
      · unfold query; fun_prop
      · exact fun v => query_interior hc hb hd hdR hR hx v
    have hg : Continuous (estimate δ (f t) x) := by
      unfold estimate
      exact (continuous_const.mul hq).smul continuous_subtype_val
    have hs : Continuous (rawStep δ H t (f t) x) :=
      continuous_rawStep t H (p := fun _ : Dir => x) continuous_const
        (v := fun v => v) continuous_id hq
    have hi := integrable_direction (uniformSphere μ) hg
    have hj : Integrable (fun v => ℓ (estimate δ (f t) x v)) (uniformSphere μ) :=
      integrable_direction _ (ℓ.continuous.comp hg)
    have hiq := integrable_direction (uniformSphere μ) hq
    have hif := hiq.sub (integrable_const (f t u))
    have hin := (integrable_const a).sub hj
    have ht := integrable_direction (uniformSphere μ)
      ((continuous_fixed_future μ hc hb hd hdR hR hp hcv H u (t+1) k).comp hs)
    rw [expectedGap]
    refine le_trans (integral_mono (hif.add ht) (hif.add hin) ?_) ?_
    · intro v
      have hstep := hp (rawStep δ H t (f t) x v)
      have hnext := ih (t+1) hstep.mem
      rw [show t+1+k = t+(k+1) by omega, fixedCost_step hH _ R t] at hnext
      have hg' := estimate_bound hd (f t) x v
        (hunit t _ (interior_subset (query_interior hc hb hd hdR hR hx v)))
      have hproj := fixed_projection (show 0 < inverseStep H 0 (t+1) by
        unfold inverseStep; positivity)
        (hstep.norm_sub_le (shrink_convex hc R) (shrink_mem hu R)) hg'
      apply add_le_add le_rfl
      change expectedGap μ false P δ H 0 f u (t+1) k (P (rawStep δ H t (f t) x v)) ≤
        a - ℓ (estimate δ (f t) x v)
      unfold a ℓ w
      rw [InnerProductSpace.toDual_apply_apply]
      linarith only [hnext, hproj]
    · simp only [Pi.add_apply]
      rw [integral_add hif hin]
      simp only [Pi.sub_apply]
      rw [integral_sub hiq (integrable_const (f t u)), integral_sub (integrable_const a) hj,
        ℓ.integral_comp_comm hi, integral_const, integral_const, probReal_univ, one_smul, one_smul]
      have hcomp := two_radius_comparison μ hc hb hd hdR hR hmatch hx hu hH (hsc t) (hunit t)
      have hstep : inverseStep H 0 (t+1) = inverseStep H 0 t + H := by
        simp only [inverseStep, Nat.cast_succ]
        ring
      unfold ℓ a w
      rw [InnerProductSpace.toDual_apply_apply, hstep]
      unfold sphereAverage at hcomp
      linarith only [hcomp]

/-- Exercise 6.5 with fixed comparator radius R. The smaller query radius
nR/(n+1) removes the need for Lipschitzness with a single observation. -/
theorem fixed_two_radius_regret (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) (T : ℕ) (hu : u ∈ K)
    (hr : 0 < R) (hR : R ≤ 1) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hunit : ∀ t, ∀ x ∈ K, |f t x| ≤ 1) :
    let δ := dimE * R / (dimE + 1)
    expectedGap μ false (projector hk hc hb R) δ H 0 f u 0 T 0 ≤
      2*R*T + dimE^2 * (1 + Real.log T) / (2*H*δ^2) := by
  have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
  let δ := dimE * R / (dimE + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hdR : δ < R := by
    unfold δ
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hmatch : R - δ = δ / dimE := by
    unfold δ
    field_simp
    ring
  have h := fixed_recursion μ hc hb hd hdR hR hmatch
    (P := projector hk hc hb R) (projection_spec _ _ _) hu hH hsc hunit
    0 T (zero_mem hb R)
  have hcost : fixedCost H (dimE/δ) R 0 = 0 := by simp [fixedCost]
  rw [Nat.zero_add, show inverseStep H 0 0 = 0 by simp [inverseStep],
    zero_div, zero_mul, zero_add, hcost, sub_zero] at h
  refine h.trans ?_
  unfold fixedCost
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T)
    (show 0 ≤ (dimE/δ)^2 / (2*H) by positivity)).trans_eq ?_
  unfold δ
  field_simp

end
end OCOSolutions.Geometry
