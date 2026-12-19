module

public import LeanOptML.Chapter03
public import LeanOptimization.VarianceReduction.Projected
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Variance reduction · pathwise analysis

The inner loop starts at time zero. We retain the displacement term
from the projection and telescope the anchor gradient separately.
Consequently the constrained optimum need not be stationary.
-/

@[expose] public section

namespace LeanOptML.Chapter07

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f : E → ℝ} {grad P : E → E} {c u : E}
    {m T : ℕ} {g : Fin m → E → E} {i : ℕ → Fin m} {x : ℕ → E}
    {α β L D : ℝ}

/-- Theorem 7.1. Exponential convergence for full gradient descent. -/
theorem gd_linear (hl : LowerModel f grad α) (hs : UpperModel f grad β)
    (ha : 0 < α) (hab : α ≤ β) (hm : ∀ a, f u ≤ f a)
    (step : ∀ t < T, x (t+1) = x t - (1/β) • grad (x t)) :
    f (x T) - f u ≤ (f (x 0) - f u) * Real.exp (-(α / β) * T) := by
  have hb := ha.trans_le hab
  induction T with
  | zero => simp
  | succ t ih =>
    have prev := ih (fun s h => step s (Nat.lt_succ_of_lt h))
    have hd := LeanOptML.Chapter03.descent_step hs (by positivity : 0 ≤ 1 / β)
      (x t) (grad (x t))
    rw [sub_self, inner_zero_left, add_zero, ← step t (Nat.lt_succ_self _)] at hd
    field_simp at hd
    have hg := hl.gap_le_gradient ha (x t) u
    rw [le_div_iff₀ (by positivity)] at hg
    have h : f (x (t+1)) - f u ≤ (f (x t) - f u) * (1 - α/β) := by
      field_simp
      linarith only [hd, hg]
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ← mul_assoc]
    have he : 1 - α/β ≤ Real.exp (-(α/β)) := by
      linarith only [Real.add_one_le_exp (-(α/β))]
    exact h.trans ((mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hm _))).trans
      (mul_le_mul_of_nonneg_right prev (Real.exp_pos _).le))

/-- The feasible set for one epoch of Algorithm 11. -/
def epochSet (K : Set E) (c : E) (D : ℝ) : Set E := K ∩ Metric.closedBall c D

noncomputable def estimate (g : Fin m → E → E) (grad : E → E) (c x : E) (j : Fin m) :=
  g j x - g j c + grad c

noncomputable def noise (g : Fin m → E → E) (grad : E → E) (c u x : E) (j : Fin m) :=
  inner ℝ (grad x - estimate g grad c x j) (x - u)

/-- Algorithm 11. Each i t specifies the same sample at the play and the anchor. -/
noncomputable def runEpoch (g : Fin m → E → E) (grad : E → E) (c : E) (α : ℝ)
    (P : E → E) (i : ℕ → Fin m) : ℕ → E :=
  ogd P c (ogdStrongRate α) (fun t x => estimate g grad c x (i t))

/-- The gradient models are required only on K. The normal condition follows
from first-order optimality and allows a nonzero gradient at the minimizer. -/
structure EpochModel (K : Set E) (f : E → ℝ) (g : Fin m → E → E) (grad : E → E)
    (u : E) (α L : ℝ) : Prop where
  convex : ConvexOn ℝ K f
  opt : u ∈ K
  minimum : ∀ x ∈ K, f u ≤ f x
  normal : ∀ x ∈ K, 0 ≤ inner ℝ (grad u) (x - u)
  pos : 0 < α
  le : α ≤ L
  lower : ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (grad x) (y - x) + α/2 * ‖y - x‖^2 ≤ f y
  upper : ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + inner ℝ (grad x) (y - x) + L/2 * ‖y - x‖^2
  lip : ∀ j, ∀ x ∈ K, ∀ y ∈ K, ‖g j x - g j y‖ ≤ L * ‖x - y‖
  gradLip : ∀ x ∈ K, ∀ y ∈ K, ‖grad x - grad y‖ ≤ L * ‖x - y‖

theorem epochSet_convex (hK : Convex ℝ K) (c : E) (D : ℝ) : Convex ℝ (epochSet K c D) :=
  hK.inter (convex_closedBall c D)

omit [InnerProductSpace ℝ E] in
theorem epochSet_center (hD : 0 ≤ D) (hc : c ∈ K) : c ∈ epochSet K c D :=
  ⟨hc, Metric.mem_closedBall.mpr (by simpa using hD)⟩

theorem runEpoch_mem (hD : 0 ≤ D) (hc : c ∈ K)
    (hP : ∀ y, IsProjection (epochSet K c D) y (P y))
    (g : Fin m → E → E) (grad : E → E) (α : ℝ) (i : ℕ → Fin m) (t : ℕ) :
    runEpoch g grad c α P i t ∈ epochSet K c D :=
  (ogd_isRun hP (epochSet_center hD hc) t (ogdStrongRate α)
    (fun s z => estimate g grad c z (i s))).mem t le_rfl

omit [InnerProductSpace ℝ E] in
theorem epochSet_dist {z : E} (hz : z ∈ epochSet K c D) : ‖z - c‖ ≤ D := by
  simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz.2

/-- The extra normal and full-gradient bounds in the model follow from
constrained optimality and the finite-sum representation respectively. -/
theorem EpochModel.of_gradient [CompleteSpace E] (hm : 0 < m)
    (hf : ConvexOn ℝ K f) (hu : u ∈ K) (hmin : ∀ z ∈ K, f u ≤ f z)
    (hd : HasGradientAt f (grad u) u) (ha : 0 < α) (hal : α ≤ L)
    (hlower : ∀ x ∈ K, ∀ y ∈ K,
      f x + inner ℝ (grad x) (y - x) + α/2 * ‖y - x‖^2 ≤ f y)
    (hupper : ∀ x ∈ K, ∀ y ∈ K,
      f y ≤ f x + inner ℝ (grad x) (y - x) + L/2 * ‖y - x‖^2)
    (hlip : ∀ j, ∀ x ∈ K, ∀ y ∈ K, ‖g j x - g j y‖ ≤ L * ‖x - y‖)
    (hg : ∀ x ∈ K, ∑ i, g i x = m • grad x) :
    EpochModel K f g grad u α L := by
  refine ⟨hf, hu, hmin, ?_, ha, hal, hlower, hupper, hlip, ?_⟩
  · intro z hz
    have hm' : IsMinOn f K u := by intro x hx; exact hmin x hx
    exact first_order_optimality hf.1 hu hm' hd hz
  · intro x hx y hy
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by positivity)
    have he : ∑ j, (g j x - g j y) = (m : ℝ) • (grad x - grad y) := by
      rw [sum_sub_distrib, hg x hx, hg y hy, ← smul_sub, Nat.cast_smul_eq_nsmul]
    calc
      _ = ‖∑ j, (g j x - g j y)‖ := by
        rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ j, ‖g j x - g j y‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, L * ‖x - y‖ := sum_le_sum (fun j _ => hlip j x hx y hy)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

namespace EpochModel

variable (h : EpochModel K f g grad u α L)
include h

theorem growth (z : E) (hz : z ∈ K) : α/2 * ‖z-u‖^2 ≤ f z - f u := by
  linarith only [h.lower u h.opt z hz, h.normal z hz]

theorem contains (hD : 0 ≤ D) (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2) :
    u ∈ epochSet K c D := by
  refine ⟨h.opt, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  apply (sq_le_sq₀ (norm_nonneg _) hD).mp
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [h.growth c hc, hgap]

theorem radius (hD : 0 ≤ D) (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2)
    {z : E} (hz : z ∈ epochSet K c D) : ‖z - u‖ ≤ 2 * D := by
  have hu := epochSet_dist (h.contains hD hc hgap)
  rw [norm_sub_rev] at hu
  rw [show z-u = (z-c) + (c-u) by abel, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (epochSet_dist hz) hu)

theorem variation (hc : c ∈ K) {z : E} (hz : z ∈ epochSet K c D) (j : Fin m) :
    ‖g j z - g j c‖ ≤ L * D :=
  (h.lip j z hz.1 c hc).trans
    (mul_le_mul_of_nonneg_left (epochSet_dist hz) (h.pos.le.trans h.le))

theorem noise_bound (hD : 0 ≤ D) (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2)
    {z : E} (hz : z ∈ epochSet K c D) (j : Fin m) :
    |noise g grad c u z j| ≤ 4 * L * D^2 := by
  have hL := h.pos.le.trans h.le
  have hb := (h.gradLip z hz.1 c hc).trans (mul_le_mul_of_nonneg_left (epochSet_dist hz) hL)
  rw [noise, estimate]
  exact (LeanOptimization.VarianceReduction.noise_bound j (by positivity)
    (h.variation hc hz j) hb (h.radius hD hc hgap hz)).trans_eq (by ring)

theorem noise_width (hD : 0 ≤ D) (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2)
    {z : E} (hz : z ∈ epochSet K c D) (j k : Fin m) :
    noise g grad c u z j - noise g grad c u z k ≤ 4 * L * D^2 := by
  have hL := h.pos.le.trans h.le
  exact (LeanOptimization.VarianceReduction.noise_width j k (by positivity)
    (h.variation hc hz) (h.radius hD hc hgap hz) grad).trans_eq (by ring)

end EpochModel

/-- Lemma 7.3 before concentration. The sum uses the pre-update points
and the actual centered errors from the sampled components. -/
theorem epoch_pathwise (h : EpochModel K f g grad u α L) (hD : 0 ≤ D)
    (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2) (hT : 0 < T) (hx : x 0 = c)
    (hr : ∀ t < T, IsProjection (epochSet K c D)
      (x t - ogdStrongRate α t • estimate g grad c (x t) (i t)) (x (t+1))) :
    f (sgdAverage T x) - f u ≤ 2 * L^2 * D^2 * (1 + Real.log T) / (α * T) +
      (∑ t ∈ range T, noise g grad c u (x t) (i t)) / T := by
  have hm : ∀ t ≤ T, x t ∈ epochSet K c D := by
    rintro (_ | t) ht
    · rw [hx]
      exact epochSet_center hD hc
    · exact (hr t ht).mem
  have hlast := hm T le_rfl
  exact LeanOptimization.VarianceReduction.epoch_pathwise (i := i) (g := g) (grad := grad)
    ⟨hm, fun t ht => (hr t ht).minimizes⟩ h.convex (epochSet_convex h.convex.1 c D)
    (fun _ hz => hz.1) (h.contains hD hc hgap) h.pos h.le hT hx hgap
    (h.minimum _ hlast.1) (epochSet_dist hlast) (h.upper c hc _ hlast.1)
    (fun t ht => h.lower _ (hm t ht.le).1 u h.opt)
    (fun t ht => h.variation hc (hm t ht.le) (i t))

/-- Apply the deterministic estimate to the actual trajectory. -/
theorem runEpoch_pathwise (h : EpochModel K f g grad u α L) (hD : 0 ≤ D)
    (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2) (hT : 0 < T)
    (hP : ∀ y, IsProjection (epochSet K c D) y (P y)) (i : ℕ → Fin m) :
    f (sgdAverage T (runEpoch g grad c α P i)) - f u ≤
      2 * L^2 * D^2 * (1 + Real.log T) / (α * T) +
      (∑ t ∈ range T, noise g grad c u (runEpoch g grad c α P i t) (i t)) / T :=
  epoch_pathwise (i := i) h hD hc hgap hT rfl
    (ogd_isRun hP (epochSet_center hD hc) T (ogdStrongRate α)
      (fun t y => estimate g grad c y (i t))).step

end LeanOptML.Chapter07
