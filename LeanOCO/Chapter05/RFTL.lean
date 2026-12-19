module

public import LeanOCO.Basic
public import LeanOptimization.Regularization.Leader

/-!
# Regularized follow the leader

Hazan, *Introduction to Online Convex Optimization*, §§5.1–5.2.
Rounds start at zero. The initial point minimizes the regularizer and the
last update is `x T`. This formulation allows arbitrary minimizing ties.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algorithm 13 uses the gradient vectors from the previous rounds. -/
noncomputable def rftlObjective (R : E → ℝ) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) : ℝ :=
  R z + η * ∑ s ∈ range t, inner ℝ (g s) z

/-- Algorithm 13, including the initial minimization of `R` at time zero. -/
structure IsRFTLRun (K : Set E) (R : E → ℝ) (g x : ℕ → E) (η : ℝ) (T : ℕ) : Prop where
  positive : 0 < η
  mem : ∀ t ≤ T, x t ∈ K
  optimal : ∀ t ≤ T, ∀ u ∈ K, rftlObjective R g η t (x t) ≤ rftlObjective R g η t u

variable {K : Set E} {R : E → ℝ} {g x : ℕ → E} {η : ℝ} {T : ℕ} {u : E}
variable {f : ℕ → E → ℝ} {D G : ℝ}

/-- The shared leader objective records exactly the book's prefix minimizations. -/
theorem IsRFTLRun.leader (run : IsRFTLRun K R g x η T) :
    LeanOptimization.LeaderRun K R g x η T :=
  ⟨run.positive, run.mem, run.optimal⟩

theorem rftlObjective_succ (R : E → ℝ) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) :
    rftlObjective R g η (t + 1) z = rftlObjective R g η t z + η * inner ℝ (g t) z :=
  LeanOptimization.leaderObjective_succ R g η t z

/-- The minimizations in Algorithm 13 are attained on nonempty compact
domains. For a fixed gradient sequence, each objective only uses its past. -/
theorem exists_rftlRun (hc : IsCompact K) (hne : K.Nonempty)
    (hR : ContinuousOn R K) (hη : 0 < η) (g : ℕ → E) (T : ℕ) :
    ∃ x, IsRFTLRun K R g x η T := by
  obtain ⟨x, r⟩ := LeanOptimization.exists_leader hc hne hR hη g T
  exact ⟨x, r.positive, r.mem, r.optimal⟩

/-- Lemma 5.4, multiplied by the positive learning rate. -/
theorem IsRFTLRun.be_the_leader (run : IsRFTLRun K R g x η T) (hu : u ∈ K) :
    R (x 0) + η * ∑ t ∈ range T, inner ℝ (g t) (x (t + 1)) ≤
      R u + η * ∑ t ∈ range T, inner ℝ (g t) u :=
  run.leader.be_the_leader hu

/-- Lemma 5.3 with the comparator-specific regularization term retained.
The supporting inequality is used only at the actual plays. -/
theorem IsRFTLRun.regret_le_stability (run : IsRFTLRun K R g x η T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (∑ t ∈ range T, inner ℝ (g t) (x t - x (t + 1))) + (R u - R (x 0)) / η :=
  run.leader.stability hu hsub

/-- Lemma 5.3 in its stated form, with `D` bounding the regularizer diameter. -/
theorem IsRFTLRun.regret_le_diameter (run : IsRFTLRun K R g x η T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (∑ t ∈ range T, inner ℝ (g t) (x t - x (t + 1))) + D ^ 2 / η :=
  (run.regret_le_stability hu hsub).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (hd u hu _ (run.mem 0 (Nat.zero_le T))) run.positive.le))

/-- Local geometry from §5.1. The derivative of `R` at `x (t+1)` in the
direction of `x t` is the difference of the function values minus half
the squared primal length. This is the book's Bregman identity, expressed
using a one-sided limit to allow boundary points. Only the dual pairing
bound and these directional identities are needed from the local norms. -/
structure LocalGeometry (R : E → ℝ) (x : ℕ → E) (p q : ℕ → E → ℝ) (T : ℕ) : Prop where
  directional : ∀ t < T,
    Tendsto (fun a : ℝ =>
      (R (x (t + 1) + a • (x t - x (t + 1))) - R (x (t + 1))) / a)
      (𝓝[>] 0) (𝓝 (R (x t) - R (x (t + 1)) - p t (x t - x (t + 1)) ^ 2 / 2))
  pairing : ∀ t < T, ∀ v w, inner ℝ v w ≤ q t v * p t w

variable {p q : ℕ → E → ℝ}

/-- At the next minimizer, the derivative towards the current play is
nonnegative by feasible one-sided variation. This proves the lower bound
on the objective gap used in equation (5.2). -/
theorem IsRFTLRun.growth (run : IsRFTLRun K R g x η T) (hK : Convex ℝ K)
    (geom : LocalGeometry R x p q T) {t : ℕ} (ht : t < T) :
    p t (x t - x (t + 1)) ^ 2 / 2 ≤
      rftlObjective R g η (t + 1) (x t) - rftlObjective R g η (t + 1) (x (t + 1)) :=
  LeanOptimization.leader_growth (g := g) (η := η) (n := t+1) hK
    (run.mem _ ht) (run.mem _ ht.le) (run.optimal _ ht) (geom.directional t ht)

/-- Stability is a consequence of two consecutive minimizations, the
directional identity for the regularizer and the generalized Cauchy bound. -/
theorem IsRFTLRun.stability_le (run : IsRFTLRun K R g x η T) (hK : Convex ℝ K)
    (geom : LocalGeometry R x p q T) {t : ℕ} (ht : t < T) :
    inner ℝ (g t) (x t - x (t+1)) ≤ 2 * η * q t (g t) ^ 2 :=
  run.leader.stability_bound ht (geom.pairing t ht _ _) (run.growth hK geom ht)

/-- Theorem 5.2. The local norms can vary from one segment to another. -/
theorem IsRFTLRun.regret_le (run : IsRFTLRun K R g x η T) (hK : Convex ℝ K)
    (geom : LocalGeometry R x p q T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * η * (∑ t ∈ range T, q t (g t) ^ 2) + (R u - R (x 0)) / η :=
  run.leader.regret hu hsub (d := fun t => p t (x t - x (t+1)))
    (G := fun t => q t (g t)) (fun t ht => geom.pairing t ht _ _)
    (fun _ ht => run.growth hK geom ht)

/-- The tuned learning rate in Theorem 5.2. -/
noncomputable def rftlRate (D G : ℝ) (T : ℕ) : ℝ :=
  D / (G * Real.sqrt (2 * T))

/-- Theorem 5.2, second display. Here `D` bounds the diameter relative to
the regularizer and `G` bounds the gradient lengths in the local dual norms. -/
theorem IsRFTLRun.regret_le_tuned (run : IsRFTLRun K R g x (rftlRate D G T) T)
    (hK : Convex ℝ K) (geom : LocalGeometry R x p q T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2)
    (hg : ∀ t < T, 0 ≤ q t (g t) ∧ q t (g t) ≤ G) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * D * G * Real.sqrt (2 * T) := by
  refine (run.regret_le hK geom hu hsub).trans ?_
  rw [add_comm]
  apply LeanOptimization.regularized_tuning hD hG hT (hd _ hu _ (run.mem 0 (Nat.zero_le T)))
  calc
    _ ≤ ∑ _t ∈ range T, G ^ 2 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hl, hh⟩ := hg t (mem_range.mp ht)
      exact pow_le_pow_left₀ hl hh 2
    _ = _ := by simp

/-- Concrete instance of the abstract local geometry. For the half squared
Euclidean distance the primal and dual local norms are both the usual norm. -/
theorem euclideanGeometry (c : E) (x : ℕ → E) (T : ℕ) :
    LocalGeometry (fun z => ‖z - c‖ ^ 2 / 2) x (fun _ z => ‖z‖) (fun _ z => ‖z‖) T := by
  refine ⟨?_, fun _ _ v w => real_inner_le_norm v w⟩
  intro t _
  let y := x (t + 1)
  let z := x t
  change Tendsto (fun a : ℝ => (‖y + a • (z - y) - c‖ ^ 2 / 2 - ‖y - c‖ ^ 2 / 2) / a)
    (𝓝[>] 0) (𝓝 (‖z - c‖ ^ 2 / 2 - ‖y - c‖ ^ 2 / 2 - ‖z - y‖ ^ 2 / 2))
  have hd : ‖z - c‖ ^ 2 / 2 - ‖y - c‖ ^ 2 / 2 - ‖z - y‖ ^ 2 / 2 =
      inner ℝ (y - c) (z - y) := by
    rw [show z - c = (y - c) + (z - y) by abel, norm_add_sq_real]
    ring
  rw [hd]
  have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have htend : Tendsto (fun a : ℝ => inner ℝ (y - c) (z - y) + a * (‖z - y‖ ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (inner ℝ (y - c) (z - y))) := by
    simpa using (tendsto_const_nhds (x := inner ℝ (y - c) (z - y))).add
      (ha0.mul (tendsto_const_nhds (x := ‖z - y‖ ^ 2 / 2)))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  apply (eq_div_iff ha.ne').2
  rw [show y + a • (z - y) - c = (y - c) + a • (z - y) by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  ring

end LeanOCO.Chapter05
