module

public import LeanOCO.Chapter03.OGD
public import LeanOCO.Chapter05.MirrorDescent

/-!
# Euclidean mirror descent

Hazan, *Introduction to Online Convex Optimization*, §5.4.1.
For the half squared distance to a center, both versions of Algorithm 14
use the Euclidean projection of Chapter 2. The agile version steps from
the most recent feasible play. The lazy version steps from the previous
unprojected point and therefore projects a cumulative gradient update.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset
open LeanOCO.Chapter02 LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {c : E} {η : ℝ} {T : ℕ} {x y g : ℕ → E}

/-- The Bregman minimizers for the shifted quadratic are exactly the
Euclidean projections, even when there are several minimizing choices. -/
theorem quadratic_min_iff_projection (c a b : E) (ha : a ∈ K) :
    (∀ u ∈ K, bregman (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) a b ≤
      bregman (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) u b) ↔
      IsProjection K b a := by
  rw [bregman_quadratic_projection_iff]
  constructor
  · intro hm
    refine ⟨ha, fun u hu => ?_⟩
    rw [norm_sub_rev b a, norm_sub_rev b u]
    exact hm u hu
  · intro hp u hu
    rw [norm_sub_rev a b, norm_sub_rev u b]
    exact hp.minimizes u hu

/-- The initial play is the projection of the regularizer's center. -/
theorem IsAgileOMDRun.quadratic_initial
    (run : IsAgileOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) η T x y g) :
    IsProjection K c (x 0) := by
  have h := (quadratic_min_iff_projection c _ _ (run.mem 0 (Nat.zero_le T))).mp
    (run.proj 0 (Nat.zero_le T))
  have he : y 0 = c := sub_eq_zero.mp run.start
  rwa [he] at h

/-- If the center is feasible, the first play equals the center. -/
theorem IsAgileOMDRun.quadratic_start
    (run : IsAgileOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) η T x y g)
    (hc : c ∈ K) : x 0 = c := by
  have h := run.quadratic_initial.minimizes c hc
  rw [sub_self, norm_zero] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

/-- Agile Algorithm 14 with the shifted quadratic makes precisely the
projected update of Algorithm 8 in each round. -/
theorem IsAgileOMDRun.quadratic_projection
    (run : IsAgileOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) η T x y g)
    {t : ℕ} (ht : t < T) :
    y (t + 1) = x t - η • g t ∧ IsProjection K (x t - η • g t) (x (t + 1)) := by
  have he : y (t + 1) - c = x t - c - η • g t := run.step t ht
  have hy : y (t + 1) = x t - η • g t := by
    rw [sub_eq_iff_eq_add.mp he]
    abel
  refine ⟨hy, ?_⟩
  rw [← hy]
  exact (quadratic_min_iff_projection c _ _ (run.mem (t+1) ht)).mp (run.proj (t+1) ht)

/-- In the lazy variant, project the step from the center using all past
gradients. The auxiliary point can stay outside the feasible set. -/
theorem IsLazyOMDRun.quadratic_prefix_projection
    (run : IsLazyOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) g x y η T)
    {t : ℕ} (ht : t ≤ T) :
    IsProjection K (c - η • ∑ s ∈ range t, g s) (x t) := by
  rw [← (run.quadratic_projection ht).1]
  exact (quadratic_min_iff_projection c _ _ (run.mem t ht)).mp (run.project t ht)

/-- Every agile quadratic mirror run satisfies the Chapter 3 specification
with a constant learning rate. -/
theorem IsAgileOMDRun.toOGD
    (run : IsAgileOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) η T x y g) :
    IsOGDRun K T (fun _ => η) x g :=
  ⟨run.mem 0 (Nat.zero_le T), fun _ ht => (run.quadratic_projection ht).2⟩

/-- §5.4.1 in both directions. Starting from the feasible center, the
two algorithms admit the same trajectories. The reverse implication
constructs every unprojected point from the previous play. -/
theorem agile_quadratic_iff_ogd (hc : c ∈ K) :
    (∃ y, IsAgileOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) η T x y g) ↔
      x 0 = c ∧ IsOGDRun K T (fun _ => η) x g := by
  constructor
  · rintro ⟨y, run⟩
    exact ⟨run.quadratic_start hc, run.toOGD⟩
  · rintro ⟨h0, run⟩
    let y : ℕ → E := fun t => Nat.casesOn t c (fun s => x s - η • g s)
    refine ⟨y, sub_self c, run.mem, ?_, ?_⟩
    · intro t ht
      apply (quadratic_min_iff_projection c _ _ (run.mem t ht)).mpr
      cases t with
      | zero =>
        change IsProjection K c (x 0)
        rw [h0]
        exact ⟨hc, fun z _ => by rw [sub_self, norm_zero]; exact norm_nonneg _⟩
      | succ t => exact run.step t ht
    · intro t _
      change x t - η • g t - c = x t - c - η • g t
      abel

/-- The recursive Chapter 3 iterates agree with the mirror iterates for
the same gradient oracle. There is no assumption on future oracle calls. -/
theorem IsAgileOMDRun.eq_ogd [CompleteSpace E]
    (run : IsAgileOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) η T x y g)
    (hc : c ∈ K) (hcl : IsClosed K) (hK : Convex ℝ K)
    {grad : ℕ → E → E} (hgrad : ∀ t < T, g t = grad t (x t)) :
    ∀ t ≤ T, x t = ogd (projection ⟨c, hc⟩ hcl hK) c (fun _ => η) grad t := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [ogd]
    exact run.quadratic_start hc
  | succ t ih =>
    intro ht
    have hp := run.toOGD.step t ht
    rw [hgrad t ht, ih (Nat.le_of_succ_le ht)] at hp
    rw [ogd]
    exact hp.unique (projection_spec _ hcl hK _) hK

/-- Constant-rate OGD via the agile mirror descent theorem. This specialization
retains the initial comparator distance and the actual squared gradients. -/
theorem ogd_regret_le_of_agile (run : IsOGDRun K T (fun _ => η) x g)
    (hη : 0 < η) (hK : Convex ℝ K) {u : E} (hu : u ∈ K)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      ‖u - x 0‖ ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  obtain ⟨y, mirror⟩ := (agile_quadratic_iff_ogd run.start).mpr ⟨rfl, run⟩
  have hs : ∀ a ∈ K, ∀ b ∈ K,
      ‖a - x 0‖ ^ 2 / 2 + inner ℝ (a - x 0) (b - a) ≤ ‖b - x 0‖ ^ 2 / 2 := by
    intro a _ b _
    have hb := bregman_quadratic_center (x 0) b a
    unfold bregman at hb
    linarith only [hb, sq_nonneg ‖b - a‖]
  have h := mirror.regret_le hη hK (continuous_id.sub continuous_const).continuousOn
    hs hu hsub (d := fun t => ‖x t - x (t+1)‖) (G := fun t => ‖g t‖)
    (fun t _ => real_inner_le_norm _ _) (by
      intro t _
      rw [bregman_quadratic_center, norm_sub_rev])
  simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    div_mul_eq_div_div] using h

/-- For a known horizon the agile algorithm achieves `G D √T`. Only
the initial point needs to be within distance `D` of the comparator. -/
theorem ogd_regret_le_of_agile_tuned {D G : ℝ}
    (run : IsOGDRun K T (fun _ => D / (G * Real.sqrt T)) x g)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hK : Convex ℝ K) {u : E} (hu : u ∈ K) (hd : ‖u - x 0‖ ≤ D)
    (hg : ∀ t < T, ‖g t‖ ≤ G) {f : ℕ → E → ℝ}
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ G * D * Real.sqrt T := by
  have hs : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 := by
    calc
      _ ≤ ∑ _t ∈ range T, G ^ 2 :=
        sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  refine (ogd_regret_le_of_agile run (by positivity) hK hu hsub).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity))).trans ?_
  apply le_of_eq
  have hroot : 0 < Real.sqrt T := by positivity
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]

end LeanOCO.Chapter05
