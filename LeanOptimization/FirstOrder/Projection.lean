module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Projection at one point
Convexity suffices for the estimates. Completeness of the set gives existence.
-/

@[expose] public section

namespace LeanOptimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `IsProjection K y x` means that `x` is a nearest point of `K` to `y`. -/
structure IsProjection (K : Set E) (y x : E) : Prop where
  mem : x ∈ K
  minimizes : ∀ z ∈ K, ‖y - x‖ ≤ ‖y - z‖

variable {K : Set E} {x y z : E}

omit [InnerProductSpace ℝ E] in
theorem IsProjection.nearest (hp : IsProjection K y x) :
    ‖y - x‖ = ⨅ w : K, ‖y - (w : E)‖ := by
  let : Nonempty K := ⟨⟨x, hp.mem⟩⟩
  refine le_antisymm (le_ciInf fun w => hp.minimizes w w.property) ?_
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨x, hp.mem⟩ : K)

/-- The residual points outward from the convex feasible set. -/
theorem IsProjection.inner_le_zero (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : inner ℝ (y - x) (z - x) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK hp.mem).mp hp.nearest z hz

/-- Strengthened Pythagorean inequality with the projection residual retained. -/
theorem IsProjection.pythagorean (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖y - x‖ ^ 2 + ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  have hs := norm_sub_sq_real (y - x) (z - x)
  rw [sub_sub_sub_cancel_right, norm_sub_rev z x] at hs
  linarith only [hs, hp.inner_le_zero hK hz]

/-- Projection never increases the distance to a feasible comparator. -/
theorem IsProjection.norm_sub_le (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖x - z‖ ≤ ‖y - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hp.pythagorean hK hz)

/-- The projections of two points are no farther apart than the original points.
This version compares two projected iterates. -/
theorem IsProjection.nonexpansive {w : E} (hp : IsProjection K y x)
    (hq : IsProjection K w z) (hK : Convex ℝ K) : ‖x - z‖ ≤ ‖y - w‖ := by
  by_cases hx : x = z
  · simpa only [hx, sub_self, norm_zero] using norm_nonneg (y - w)
  have ha := hp.inner_le_zero hK hq.mem
  rw [← neg_sub x z, inner_neg_right] at ha
  have hb := hq.inner_le_zero hK hp.mem
  have hpair : ‖x - z‖ ^ 2 ≤ inner ℝ (y - w) (x - z) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left] at ha hb ⊢
    linarith only [ha, hb]
  rw [sq] at hpair
  exact le_of_mul_le_mul_right (hpair.trans (real_inner_le_norm _ _))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hx))

/-- Projections are unique on convex sets, whenever they exist. -/
theorem IsProjection.unique (hp : IsProjection K y x) (hq : IsProjection K y z)
    (hK : Convex ℝ K) : x = z := by
  have h := hp.nonexpansive hq hK
  simpa [sub_eq_zero] using h

/-- Existence on a complete convex subset, by the Hilbert projection theorem. -/
theorem exists_projection (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (y : E) : ∃ x, IsProjection K y x := by
  obtain ⟨x, hx, heq⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hK y
  refine ⟨x, hx, ?_⟩
  intro z hz
  rw [heq]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : K)

/-- Nearest points are unique. -/
theorem existsUnique_projection (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (y : E) : ∃! x, IsProjection K y x := by
  obtain ⟨x, hx⟩ := exists_projection hne hc hK y
  exact ⟨x, hx, fun _ hz => hz.unique hx hK⟩

/-- A gradient update with any real step and any feasible comparator. -/
theorem IsProjection.step {g u : E} {η : ℝ} (hp : IsProjection K (x - η • g) y)
    (hK : Convex ℝ K) (hu : u ∈ K) :
    2 * η * inner ℝ g (x - u) ≤
      ‖x - u‖ ^ 2 - ‖y - u‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
  have h := hp.pythagorean hK hu
  rw [show x - η • g - u = x - u - η • g by abel,
    norm_sub_sq_real (x - u) (η • g), real_inner_smul_right,
    real_inner_comm g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h, sq_nonneg ‖x - η • g - y‖]

end LeanOptimization
