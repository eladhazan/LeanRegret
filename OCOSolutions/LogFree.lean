module

public import OCOSolutions.TwoRadii
public import OCOSolutions.Schedule

@[expose] public section

/-!
# Exercise 6.5. A single value per round, no logarithmic factor

The state z stays in the original set. Only the center of the query is
contracted. This permits the same comparator u at every step of the
telescoping argument. Integrals below are iterated over fresh directions.
-/

set_option autoImplicit false
namespace OCOSolutions.Geometry

open MeasureTheory Metric
open scoped Pointwise
open LeanOCO.Chapter02 LeanOCO.Chapter03 LeanOCO.Chapter06 LeanOCO.Chapter06.FKM

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {K : Set E} {z u : E} {H : ℝ} {f : ℕ → E → ℝ} {P : E → E}

local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

/-- Round indices begin at zero. -/
def scheduledQuery (t : ℕ) (z : E) (v : Dir) :=
  query (innerRadius dimE t) ((1 - outerRadius t) • z) v

/-- The state before projection. The only loss used in the estimate is
the one evaluated at scheduledQuery, by scheduledEstimate_eq. -/
def scheduledStep (t : ℕ) (H : ℝ) (F : E → ℝ) (z : E) (v : Dir) :=
  z - (4 / (H * ((t : ℝ) + 1))) • scheduledEstimate t F z v

def scheduledGap (P : E → E) (H : ℝ) (f : ℕ → E → ℝ) (u : E) :
    ℕ → ℕ → E → ℝ
  | _, 0, _ => 0
  | t, k+1, z => ∫ v, f t (scheduledQuery t z v) - f t u +
      scheduledGap P H f u (t+1) k (P (scheduledStep t H (f t) z v)) ∂uniformSphere μ

omit [MeasurableSpace E] [BorelSpace E] in
theorem scheduledQuery_mem (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (t : ℕ) (hz : z ∈ K) (v : Dir) : scheduledQuery t z v ∈ interior K := by
  have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
  exact query_interior hc hb (innerRadius_pos hn t) (innerRadius_lt hn t)
    (by linarith [outerRadius_le_half t]) (shrink_mem hz _) v

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_cost {A : Type*} [TopologicalSpace A]
    (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    {F : E → ℝ} (hF : ConvexOn ℝ K F) (t : ℕ)
    {p : A → E} {v : A → Dir} (hpc : Continuous p) (hv : Continuous v)
    (hp : ∀ a, p a ∈ K) :
    Continuous (fun a => F (scheduledQuery t (p a) (v a))) := by
  have hq : Continuous (fun a => scheduledQuery t (p a) (v a)) := by
    unfold scheduledQuery query
    fun_prop
  exact hF.continuousOn_interior.comp_continuous hq
    (fun a => scheduledQuery_mem hc hb t (hp a) (v a))

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem continuous_step {A : Type*} [TopologicalSpace A]
    (t : ℕ) (H : ℝ) {F : E → ℝ} {p : A → E} {v : A → Dir}
    (hpc : Continuous p) (hv : Continuous v)
    (hf : Continuous (fun a => F (scheduledQuery t (p a) (v a)))) :
    Continuous (fun a => scheduledStep t H F (p a) (v a)) := by
  unfold scheduledStep scheduledEstimate estimate
  unfold scheduledQuery at hf
  exact hpc.sub (continuous_const.smul (continuous_const.smul
    ((continuous_const.mul hf).smul (continuous_subtype_val.comp hv))))

/-- Precomposing with P gives a continuous extension of the continuation value.
No regularity of f on the boundary of K is needed. -/
private theorem continuous_future (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hp : ∀ y, IsProjection K y (P y)) (hf : ∀ t, ConvexOn ℝ K (f t))
    (H : ℝ) (u : E) (t k : ℕ) :
    Continuous (fun y => scheduledGap μ P H f u t k (P y)) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction k generalizing t with
  | zero => simp only [scheduledGap]; exact continuous_const
  | succ k ih =>
    let r := fun (y : E) (v : Dir) => f t (scheduledQuery t (P y) v) - f t u +
      scheduledGap μ P H f u (t+1) k (P (scheduledStep t H (f t) (P y) v))
    have hpc : Continuous (fun a : E × Dir => P a.1) :=
      (projection_continuous hc hp).comp continuous_fst
    have hv : Continuous (fun a : E × Dir => a.2) := continuous_snd
    have hfq := continuous_cost hc hb (hf t) t hpc hv (fun a => (hp a.1).mem)
    have hr : Continuous (Function.uncurry r) :=
      (hfq.sub continuous_const).add ((ih (t+1)).comp (continuous_step t H hpc hv hfq))
    have h := continuous_parametric_integral_of_continuous (μ := uniformSphere μ)
      hr isCompact_univ
    simp only [Measure.restrict_univ] at h
    convert h using 1
    funext y
    rw [scheduledGap]

/- The expected continuation cost is at most the potential at the current point
plus the unused portion of the time-dependent bound. -/
set_option maxHeartbeats 1200000 in
private theorem scheduled_recursion (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hp : ∀ y, IsProjection K y (P y)) (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hunit : ∀ t, ∀ x ∈ K, |f t x| ≤ 1)
    (t k : ℕ) (hz : z ∈ K) :
    scheduledGap μ P H f u t k z ≤
      H/8 * t * ‖z-u‖^2 + scheduleBudget dimE H (t+k) - scheduleBudget dimE H t := by
  have hcv (i) := (hsc i).convexOn (fun r => mul_nonneg (by positivity) (sq_nonneg r))
  induction k generalizing t z with
  | zero =>
    rw [scheduledGap, Nat.add_zero, add_sub_cancel_right]
    positivity
  | succ k ih =>
    let a := H/8 * ((t : ℝ)+1) * ‖z-u‖^2 + scheduleBudget dimE H (t+(k+1)) -
      scheduleBudget dimE H t - 2*outerRadius t
    let ℓ := InnerProductSpace.toDual ℝ E (z-u)
    have hq : Continuous (fun v : Dir => f t (scheduledQuery t z v)) :=
      continuous_cost hc hb (hcv t) t (p := fun _ : Dir => z) continuous_const
        (v := fun v => v) continuous_id (fun _ => hz)
    have hg : Continuous (scheduledEstimate t (f t) z) := by
      unfold scheduledEstimate estimate
      unfold scheduledQuery at hq
      exact continuous_const.smul ((continuous_const.mul hq).smul continuous_subtype_val)
    have hs : Continuous (scheduledStep t H (f t) z) :=
      continuous_step t H (p := fun _ : Dir => z) continuous_const
        (v := fun v => v) continuous_id hq
    have hi := integrable_direction (uniformSphere μ) hg
    have hj : Integrable (fun v => ℓ (scheduledEstimate t (f t) z v)) (uniformSphere μ) :=
      integrable_direction _ (ℓ.continuous.comp hg)
    have hiq := integrable_direction (uniformSphere μ) hq
    have hif := hiq.sub (integrable_const (f t u))
    have hin := (integrable_const a).sub hj
    have ht := integrable_direction (uniformSphere μ)
      ((continuous_future μ hc hb hp hcv H u (t+1) k).comp hs)
    rw [scheduledGap]
    refine le_trans (integral_mono (hif.add ht) (hif.add hin) ?_) ?_
    · intro v
      have hstep := hp (scheduledStep t H (f t) z v)
      have hnext := ih (t+1) hstep.mem
      rw [show t+1+k = t+(k+1) by omega, Nat.cast_succ] at hnext
      have hg' := scheduledEstimate_bound t (f t) z v
        (hunit t _ (interior_subset (scheduledQuery_mem hc hb t hz v)))
      have hproj := scheduled_projection hH t (hstep.norm_sub_le hc hu) hg'
      apply add_le_add le_rfl
      change scheduledGap μ P H f u (t+1) k (P (scheduledStep t H (f t) z v)) ≤
        a - ℓ (scheduledEstimate t (f t) z v)
      unfold a ℓ
      rw [InnerProductSpace.toDual_apply_apply]
      linarith only [hnext, hproj]
    · simp only [Pi.add_apply]
      rw [integral_add hif hin]
      simp only [Pi.sub_apply]
      rw [integral_sub hiq (integrable_const (f t u)), integral_sub (integrable_const a) hj,
        ℓ.integral_comp_comm hi, integral_const, integral_const, probReal_univ, one_smul, one_smul]
      have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
      have hcomp := two_radius_comparison μ hc hb (innerRadius_pos hn t)
        (innerRadius_lt hn t) (by linarith [outerRadius_le_half t]) (radius_diff hn t)
        (shrink_mem hz (outerRadius t)) hu hH (hsc t) (hunit t)
      have h := scheduled_comparison hH t z u _ hcomp
      unfold scheduledEstimate ℓ scheduledQuery a
      rw [integral_smul, InnerProductSpace.toDual_apply_apply]
      unfold sphereAverage at h
      linarith only [h]

/-- Exercise 6.5. No uniform Lipschitz or boundary continuity hypothesis.
The algorithm does not use the horizon T. For each fixed feasible comparator
the expectation is bounded by 3 ((n+1)²/H + 1) T^(2/3). -/
theorem log_free_one_query_regret (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) (T : ℕ) (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hunit : ∀ t, ∀ x ∈ K, |f t x| ≤ 1) :
    let P := projection (K := K) ⟨0,hb (mem_closedBall_self zero_le_one)⟩ hk.isClosed hc
    scheduledGap μ P H f u 0 T 0 ≤
      3 * ((dimE+1)^2 / H + 1) * ((T : ℝ)^(2/3 : ℝ)) := by
  let P := projection ⟨0,hb (mem_closedBall_self zero_le_one)⟩ hk.isClosed hc
  have hp : ∀ y, IsProjection K y (P y) := projection_spec _ _ _
  have h := scheduled_recursion μ hc hb hp hu hH hsc hunit 0 T
    (hb (mem_closedBall_self zero_le_one))
  rw [Nat.zero_add, Nat.cast_zero, mul_zero, zero_mul, zero_add, scheduleBudget_zero,
    sub_zero] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The midpoint inequality at opposite unit vectors bounds the curvature
of any loss taking values in [-1,1] on a set containing the unit ball. -/
theorem curvature_le_four {F : E → ℝ} (hb : closedBall (0 : E) 1 ⊆ K)
    (hsc : StrongConvexOn K H F) (hunit : ∀ x ∈ K, |F x| ≤ 1) :
    H ≤ 4 := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hp : v ∈ K := hb (by rw [mem_closedBall, dist_zero_right, hv])
  have hm : -v ∈ K := hb (by rw [mem_closedBall, dist_zero_right, norm_neg, hv])
  have hz := hb (mem_closedBall_self zero_le_one)
  have h := (strongConvexOn_iff_convex.mp hsc).2 hp hm
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_neg, add_neg_cancel, norm_zero, norm_neg, hv, smul_eq_mul] at h
  linarith only [h, (abs_le.mp (hunit _ hp)).2, (abs_le.mp (hunit _ hm)).2,
    (abs_le.mp (hunit _ hz)).1]

/-- Exercise 6.5 in the guide's simplified form. -/
theorem log_free_regret (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) (T : ℕ) (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hunit : ∀ t, ∀ x ∈ K, |f t x| ≤ 1) :
    let P := projection (K := K) ⟨0,hb (mem_closedBall_self zero_le_one)⟩ hk.isClosed hc
    scheduledGap μ P H f u 0 T 0 ≤ 24 * dimE^2 / H * ((T : ℝ)^(2/3 : ℝ)) := by
  have hn : 1 ≤ dimE := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hh := curvature_le_four hb (hsc 0) (hunit 0)
  refine (log_free_one_query_regret μ hk hc hb T hu hH hsc hunit).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  field_simp
  nlinarith only [hn, hh, sq_nonneg (dimE-1)]

end
end OCOSolutions.Geometry
