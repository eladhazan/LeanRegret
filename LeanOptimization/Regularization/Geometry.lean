module

public import LeanOptimization.FirstOrder.Projected
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Bregman geometry

The dual vector map is explicit. A Bregman projection can be justified
either by a gradient at the projected point or by continuity of supporting
vectors along the feasible segment. The comparator can lie on the boundary.
-/

@[expose] public section

namespace LeanOptimization

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order remainder based at the second argument. -/
noncomputable def divergence (R : E → ℝ) (v : E → E) (z a : E) :=
  R z - R a - inner ℝ (v a) (z - a)

variable {R : E → ℝ} {v : E → E} {K : Set E} {a b u : E}

@[simp] theorem divergence_self (R : E → ℝ) (v : E → E) (a : E) :
    divergence R v a a = 0 := by simp [divergence]

theorem divergence_nonneg (hs : R a + inner ℝ (v a) (u - a) ≤ R u) :
    0 ≤ divergence R v u a := by
  unfold divergence
  linarith only [hs]

/-- The directed sum used both for a mirror step and its stability estimate. -/
theorem three_point (R : E → ℝ) (v : E → E) (u a b : E) :
    divergence R v u b - divergence R v u a - divergence R v a b =
      inner ℝ (v a - v b) (u - a) := by
  simp only [divergence, inner_sub_left, inner_sub_right]
  ring

theorem projection_pythagorean (h : 0 ≤ inner ℝ (v a - v b) (u - a)) :
    divergence R v u a + divergence R v a b ≤ divergence R v u b := by
  linarith only [three_point R v u a b, h]

/-- A direct bridge to projected gradient steps. The center cancels. -/
theorem divergence_sq (c a b : E) :
    divergence (fun z => ‖z - c‖ ^ 2 / 2) (fun z => z - c) a b = ‖a - b‖ ^ 2 / 2 := by
  dsimp only [divergence]
  rw [show a - c = (b - c) + (a - b) by abel, norm_add_sq_real]
  ring

/-- The Bregman minimizer also minimizes the regularizer minus a linear form. -/
theorem projection_iff :
    (∀ z ∈ K, divergence R v a b ≤ divergence R v z b) ↔
    (∀ z ∈ K, R a - inner ℝ (v b) a ≤ R z - inner ℝ (v b) z) := by
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  simp only [divergence, inner_sub_right]
  constructor <;> intro h <;> linarith only [h]

/-- Differentiability is local to the point returned by the projection. -/
theorem stationary_of_gradient [CompleteSpace E] (hK : Convex ℝ K) (ha : a ∈ K)
    (hd : HasGradientAt R (v a) a)
    (hm : ∀ z ∈ K, divergence R v a b ≤ divergence R v z b) (hu : u ∈ K) :
    0 ≤ inner ℝ (v a - v b) (u - a) := by
  let L := InnerProductSpace.toDual ℝ E (v b)
  have hmin : IsMinOn (fun z => R z - L z) K a := fun z hz => projection_iff.mp hm z hz
  have hder := hd.hasFDerivAt.sub L.hasFDerivAt
  have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hder.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hK.segment_subset ha hu))
  simpa only [sub_apply, L, inner_sub_left, InnerProductSpace.toDual_apply_apply] using h

/-- A one-sided argument for relative supporting vectors. No derivative on
an open neighborhood or completeness of the ambient space is needed. -/
theorem stationary_of_support (hK : Convex ℝ K) (ha : a ∈ K)
    (hc : ContinuousWithinAt v K a)
    (hs : ∀ z ∈ K, R z + inner ℝ (v z) (a - z) ≤ R a)
    (hm : ∀ z ∈ K, divergence R v a b ≤ divergence R v z b) (hu : u ∈ K) :
    0 ≤ inner ℝ (v a - v b) (u - a) := by
  let z (s : ℝ) := a + s • (u - a)
  have feasible : ∀ᶠ s in 𝓝[>] (0 : ℝ), z s ∈ K := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s h
    have he : z s = (1 - s) • a + s • u := by
      unfold z
      rw [sub_smul, smul_sub, one_smul]
      abel
    rw [he]
    exact hK ha hu (sub_nonneg.mpr h.2.le) h.1.le (by ring)
  have hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[K] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, feasible⟩
    have cont : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [show z 0 = a by simp [z]] using
      (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht : Tendsto (fun s => inner ℝ (v (z s) - v b) (u - a)) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (v a - v b) (u - a))) :=
    ((hc.tendsto.comp hlim).sub tendsto_const_nhds).inner tendsto_const_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, feasible] with s hpos hz
  have h1 := projection_iff.mp hm _ hz
  have h2 := hs _ hz
  have h3 : 0 ≤ inner ℝ (v (z s) - v b) (z s - a) := by
    simp only [inner_sub_left, inner_sub_right] at h2 ⊢
    linarith only [h1, h2]
  rw [show z s - a = s • (u - a) by unfold z; abel, real_inner_smul_right] at h3
  exact nonneg_of_mul_nonneg_right h3 hpos

/-- In either the reversed mirror geometry or a regularized leader update,
the previous play witnesses quadratic growth against the movement cost. -/
theorem movement_bound {η d G m : ℝ} (hη : 0 < η) (hp : m ≤ G * d)
    (hg : d ^ 2 / 2 ≤ η * m) : m ≤ 2 * η * G ^ 2 := by
  apply le_of_mul_le_mul_left _ hη
  linarith only [hg, mul_le_mul_of_nonneg_left hp hη.le, sq_nonneg (2 * η * G - d)]

/-- Optimizing the reverse-curvature and leader bounds uses the very same
scalar inequality. Only the total squared dual length must be bounded. -/
theorem regularized_tuning {D G A S : ℝ} {T : ℕ}
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hA : A ≤ D ^ 2) (hS : S ≤ T * G ^ 2) :
    A / (D / (G * Real.sqrt (2 * T))) +
      2 * (D / (G * Real.sqrt (2 * T))) * S ≤ 2 * D * G * Real.sqrt (2 * T) := by
  have hroot : 0 < Real.sqrt (2 * (T : ℝ)) := by positivity
  refine (add_le_add (div_le_div_of_nonneg_right hA (by positivity))
    (mul_le_mul_of_nonneg_left hS (by positivity))).trans ?_
  apply le_of_eq
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2 * (T : ℝ) by positivity)]

/-- Doubling the learning rate and quartering the variance coefficient
halves the tuned regret. -/
theorem forward_tuning {D G A S : ℝ} {T : ℕ}
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hA : A ≤ D ^ 2) (hS : S ≤ T * G ^ 2) :
    A / (2 * D / (G * Real.sqrt (2 * T))) +
      (2 * D / (G * Real.sqrt (2 * T))) / 2 * S ≤ D * G * Real.sqrt (2 * T) := by
  have h := regularized_tuning hD hG hT hA hS
  rw [mul_div_assoc 2 D, mul_comm 2 (D / _), div_mul_eq_div_div]
  linarith only [h]

end LeanOptimization
