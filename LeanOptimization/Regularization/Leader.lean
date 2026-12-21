module

public import LeanOptimization.Regularization.Geometry

/-!
# Regularized leaders and lazy mirror descent

A leader run tracks a minimizer after each prefix, including the empty
prefix. Lazy updates can be recovered whenever the required dual vectors
are attainable. Quadratic growth is needed only between successive plays.
-/

@[expose] public section

namespace LeanOptimization

open Finset Filter Topology

/-- Be the leader (OCO Lemma 5.4). Treat `R` as the initial cost and let
`x t` minimize the objective after `t` losses. No convexity or linearity
is required, so the same lemma applies to perturbed nonconvex objectives. -/
theorem be_the_leader {α : Type*} {K : Set α} {R : α → ℝ} {f : ℕ → α → ℝ}
    {x : ℕ → α} {T : ℕ} (mem : ∀ t ≤ T, x t ∈ K)
    (optimal : ∀ t ≤ T, ∀ z ∈ K,
      R (x t) + ∑ s ∈ range t, f s (x t) ≤ R z + ∑ s ∈ range t, f s z)
    {u : α} (hu : u ∈ K) :
    R (x 0) + ∑ t ∈ range T, f t (x (t+1)) ≤ R u + ∑ t ∈ range T, f t u := by
  let V (t : ℕ) := R (x t) + ∑ s ∈ range t, f s (x t)
  have h (t : ℕ) (ht : t ∈ range T) : f t (x (t+1)) ≤ V (t+1) - V t := by
    have j := mem_range.mp ht
    unfold V
    rw [sum_range_succ, ← add_assoc, le_sub_iff_add_le, add_comm]
    exact add_le_add (optimal t j.le _ (mem _ j)) le_rfl
  have hs := sum_le_sum h
  rw [sum_range_sub V, le_sub_iff_add_le, add_comm] at hs
  simpa only [V, range_zero, sum_empty, add_zero] using hs.trans (optimal T le_rfl _ hu)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The objective after the first `t` linearized losses. -/
noncomputable def leaderObjective (R : E → ℝ) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) :=
  R z + η * ∑ s ∈ range t, inner ℝ (g s) z

/-- Any minimizer is allowed at a tie, independently at each prefix. -/
structure LeaderRun (K : Set E) (R : E → ℝ) (g x : ℕ → E) (η : ℝ) (T : ℕ) : Prop where
  positive : 0 < η
  mem : ∀ t ≤ T, x t ∈ K
  optimal : ∀ t ≤ T, ∀ z ∈ K, leaderObjective R g η t (x t) ≤ leaderObjective R g η t z

/-- Lazy updates accumulate in the dual coordinates of the auxiliary points. -/
structure LazyRun (K : Set E) (R : E → ℝ) (v : E → E)
    (g x y : ℕ → E) (η : ℝ) (T : ℕ) : Prop where
  positive : 0 < η
  initial : v (y 0) = 0
  step : ∀ s < T, v (y (s+1)) = v (y s) - η • g s
  mem : ∀ t ≤ T, x t ∈ K
  project : ∀ t ≤ T, ∀ z ∈ K, divergence R v (x t) (y t) ≤ divergence R v z (y t)

variable {K : Set E} {R : E → ℝ} {v : E → E} {g x y : ℕ → E} {η : ℝ} {T : ℕ}
    {f : ℕ → E → ℝ} {u : E} {d G : ℕ → ℝ}

/-- Compactness and continuity suffice for the entire trajectory. -/
theorem exists_leader (hc : IsCompact K) (hne : K.Nonempty)
    (hR : ContinuousOn R K) (hη : 0 < η) (g : ℕ → E) (T : ℕ) :
    ∃ x, LeaderRun K R g x η T := by
  have h (t : ℕ) : ∃ z ∈ K, IsMinOn (leaderObjective R g η t) K z := by
    apply hc.exists_isMinOn hne
    exact hR.add (continuous_const.mul
      (continuous_finsetSum _ fun _ _ => continuous_const.inner continuous_id)).continuousOn
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice h
  exact ⟨x, hη, fun t _ => (hx t).1, fun t _ _ hz => (hx t).2 hz⟩

/-- A lazy dual coordinate is exactly a scaled prefix sum. -/
theorem lazy_dual (h0 : v (y 0) = 0)
    (hstep : ∀ s < T, v (y (s+1)) = v (y s) - η • g s)
    (t : ℕ) (ht : t ≤ T) : v (y t) = -(η • ∑ s ∈ range t, g s) := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [hstep t ht, ih (Nat.le_of_succ_le ht), sum_range_succ, smul_add]
    abel

/-- A prefix projection is equivalent to minimizing the leader objective. -/
theorem lazy_min_iff (h0 : v (y 0) = 0)
    (hstep : ∀ s < T, v (y (s+1)) = v (y s) - η • g s)
    {t : ℕ} (ht : t ≤ T) (a : E) :
    (∀ z ∈ K, divergence R v a (y t) ≤ divergence R v z (y t)) ↔
    (∀ z ∈ K, leaderObjective R g η t a ≤ leaderObjective R g η t z) := by
  have dual := lazy_dual h0 hstep t ht
  rw [projection_iff]
  simp only [dual, inner_neg_left, real_inner_smul_left, sum_inner, sub_neg_eq_add,
    leaderObjective]

theorem lazy_iff_leader (h0 : v (y 0) = 0)
    (hstep : ∀ s < T, v (y (s+1)) = v (y s) - η • g s) :
    LazyRun K R v g x y η T ↔ LeaderRun K R g x η T := by
  constructor
  · exact fun r => ⟨r.positive, r.mem, fun t ht =>
      (lazy_min_iff h0 hstep ht (x t)).mp (r.project t ht)⟩
  · exact fun r => ⟨r.positive, h0, hstep, r.mem, fun t ht =>
      (lazy_min_iff h0 hstep ht (x t)).mpr (r.optimal t ht)⟩

/-- Attainability is needed only for the finitely many dual prefix sums. -/
theorem exists_lazy_iff_leader
    (h : ∀ t ≤ T, -(η • ∑ s ∈ range t, g s) ∈ Set.range v) :
    (∃ y, LazyRun K R v g x y η T) ↔ LeaderRun K R g x η T := by
  have he : ∀ t : ℕ, ∃ z, v z = -(η • ∑ s ∈ range (min t T), g s) :=
    fun t => h _ (min_le_right t T)
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice he
  constructor
  · rintro ⟨y', r⟩
    exact (lazy_iff_leader r.initial r.step).mp r
  · intro r
    refine ⟨y, (lazy_iff_leader (by simp [hy] : v (y 0) = 0) ?_).mpr r⟩
    intro s hs
    rw [hy, hy, min_eq_left hs, min_eq_left hs.le, sum_range_succ, smul_add]
    abel

theorem leaderObjective_succ (R : E → ℝ) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) :
    leaderObjective R g η (t+1) z = leaderObjective R g η t z + η * inner ℝ (g t) z := by
  unfold leaderObjective
  rw [sum_range_succ, mul_add, add_assoc]

/-- Apply the general be-the-leader lemma to the scaled linear costs. -/
theorem LeaderRun.be_the_leader (r : LeaderRun K R g x η T) (hu : u ∈ K) :
    R (x 0) + η * ∑ t ∈ range T, inner ℝ (g t) (x (t+1)) ≤ leaderObjective R g η T u := by
  simp only [leaderObjective, mul_sum]
  refine LeanOptimization.be_the_leader (R := R) (f := fun t z => η * inner ℝ (g t) z)
    r.mem ?_ hu
  simpa only [leaderObjective, mul_sum] using r.optimal

/-- A comparator-specific stability decomposition for arbitrary losses. -/
theorem LeaderRun.stability (r : LeaderRun K R g x η T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (∑ t ∈ range T, inner ℝ (g t) (x t - x (t+1))) + (R u - R (x 0)) / η := by
  rw [add_comm _ ((_ - _) / η), ← sub_le_iff_le_add, ← sum_sub_distrib]
  have h (t : ℕ) (ht : t ∈ range T) :
      f t (x t) - f t u - inner ℝ (g t) (x t - x (t+1)) ≤
      inner ℝ (g t) (x (t+1)) - inner ℝ (g t) u := by
    have hs := hsub t (mem_range.mp ht)
    rw [inner_sub_right] at hs ⊢
    linarith only [hs]
  refine (sum_le_sum h).trans ?_
  rw [sum_sub_distrib, le_div_iff₀ r.positive]
  have hl := r.be_the_leader hu
  unfold leaderObjective at hl
  linarith only [hl]

/-- A one-sided directional remainder transfers unchanged to the objective
gap at a constrained minimizer, including on the boundary. -/
theorem leader_growth (hK : Convex ℝ K) {a z : E} (ha : a ∈ K) (hz : z ∈ K)
    {n : ℕ} (hm : ∀ w ∈ K, leaderObjective R g η n a ≤ leaderObjective R g η n w)
    {c : ℝ} (hd : Tendsto (fun s : ℝ => (R (a + s • (z - a)) - R a) / s)
      (𝓝[>] 0) (𝓝 (R z - R a - c))) :
    c ≤ leaderObjective R g η n z - leaderObjective R g η n a := by
  let L (w : E) := η * inner ℝ (∑ t ∈ range n, g t) w
  have h : L a - L z ≤ R z - R a - c := by
    apply ge_of_tendsto hd
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hw := hK ha hz (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
    rw [show (1 - s) • a + s • z = a + s • (z - a) by
      rw [sub_smul, smul_sub, one_smul]
      abel] at hw
    have ho := hm _ hw
    rw [le_div_iff₀ hs.1]
    simp only [leaderObjective, ← sum_inner] at ho
    simp only [inner_add_right, real_inner_smul_right,
      inner_sub_right] at ho
    unfold L
    linarith only [ho]
  simp only [leaderObjective, ← sum_inner]
  unfold L at h
  linarith only [h]

/-- The leader update needs a lower bound on a single objective gap and
an upper bound on a single pairing per round. -/
theorem LeaderRun.stability_bound (r : LeaderRun K R g x η T) {t : ℕ} (ht : t < T)
    {D B : ℝ} (hp : inner ℝ (g t) (x t - x (t+1)) ≤ B * D)
    (hg : D ^ 2 / 2 ≤ leaderObjective R g η (t+1) (x t) -
      leaderObjective R g η (t+1) (x (t+1))) :
    inner ℝ (g t) (x t - x (t+1)) ≤ 2 * η * B ^ 2 := by
  apply movement_bound r.positive hp
  rw [leaderObjective_succ, leaderObjective_succ] at hg
  rw [inner_sub_right]
  linarith only [hg, r.optimal t ht.le _ (r.mem _ ht)]

theorem LeaderRun.regret (r : LeaderRun K R g x η T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hp : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G t * d t)
    (hg : ∀ t < T, d t ^ 2 / 2 ≤ leaderObjective R g η (t+1) (x t) -
      leaderObjective R g η (t+1) (x (t+1))) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * η * (∑ t ∈ range T, G t ^ 2) + (R u - R (x 0)) / η := by
  refine (r.stability hu hsub).trans (add_le_add ?_ le_rfl)
  rw [mul_sum]
  exact sum_le_sum fun t ht => r.stability_bound (mem_range.mp ht)
    (hp _ (mem_range.mp ht)) (hg _ (mem_range.mp ht))

end LeanOptimization
