module

public import LeanOCO.Chapter13.Approach
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# From approachability to online optimization

Hazan, *Introduction to Online Convex Optimization*, §13.3.
A basepoint b permits recentering without changing any linearized loss
difference. With b = 0 the bound uses the radius about zero. With b ∈ K
it uses the diameter. The polar can be unbounded.
-/

@[expose] public section

namespace LeanOCO.Chapter13

open Metric Finset Filter LeanOCO.Chapter02
open scoped Topology

abbrev Lift (E : Type*) := WithLp 2 (ℝ × E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {b u x g : E} {K F : Set E} {D ε : ℝ}

/-- The polar with threshold zero, as in §13.3.1. -/
def polarSet (K : Set E) : Set E := {z | ∀ u ∈ K, inner ℝ z u ≤ 0}

/-- Exercise 13.2. Convexity holds for the polar of any set. -/
theorem polarSet_convex (K : Set E) : Convex ℝ (polarSet K) := by
  intro z hz y hy a c ha hc _ u hu
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hz u hu))
    (mul_nonpos_of_nonneg_of_nonpos hc (hy u hu))

/-- The bipolar identity in §13.3.1 for nonempty closed convex cones. -/
theorem bipolar [CompleteSpace E] (hn : K.Nonempty) (hcl : IsClosed K)
    (hc : Convex ℝ K) (hcone : ∀ u ∈ K, ∀ r : ℝ, 0 ≤ r → r • u ∈ K) :
    polarSet (polarSet K) = K := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp⟩ := exists_projection hn hcl hc x
    have h₀ : (0 : E) ∈ K := by simpa using hcone _ hp.mem 0 le_rfl
    have h₁ := hp.inner_le_zero hc h₀
    have h₂ := hp.inner_le_zero hc (hcone _ hp.mem 2 (by norm_num))
    rw [inner_sub_right,inner_zero_right] at h₁
    rw [inner_sub_right,real_inner_smul_right] at h₂
    have hp₀ : inner ℝ (x-p) p = 0 := by linarith only [h₁,h₂]
    have ht : x-p ∈ polarSet K := by
      intro u hu
      have hh := hp.inner_le_zero hc hu
      rwa [inner_sub_right,hp₀,sub_zero] at hh
    have hx₀ : inner ℝ (x-p) x ≤ 0 := by rw [real_inner_comm]; exact hx _ ht
    have hz : ‖x-p‖^2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_right,hp₀,sub_zero]
      exact hx₀
    have he : x = p := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hz]))
    exact he.symm ▸ hp.mem
  · intro hx z hz
    rw [real_inner_comm]
    exact hz _ hx

/-- The comparator vector in the augmented space. -/
noncomputable def augment (b u : E) : Lift E := WithLp.toLp 2 (1, u - b)

/-- The polar of the augmented set. -/
def polar (b : E) (K : Set E) : Set (Lift E) :=
  {z | ∀ u ∈ K, inner ℝ z (augment b u) ≤ 0}

/-- Algorithm 39, with b = 0 in the uncentered formulation. -/
noncomputable def reward (b x g : E) : Lift E :=
  WithLp.toLp 2 (inner ℝ g (x - b), -g)

theorem reward_pair (b x g u : E) :
    inner ℝ (reward b x g) (augment b u) = inner ℝ g (x-u) := by
  change inner ℝ (inner ℝ g (x-b)) (1 : ℝ) + inner ℝ (-g) (u-b) = _
  rw [Real.inner_apply, mul_one, inner_neg_left, inner_sub_right,
    inner_sub_right, inner_sub_right]
  ring

theorem polar_nonempty (b : E) (K : Set E) : (polar b K).Nonempty :=
  ⟨0,fun _ _ => by rw [inner_zero_left]⟩

theorem polar_closed (b : E) (K : Set E) : IsClosed (polar b K) := by
  have he : polar b K = ⋂ u ∈ K, {z | inner ℝ z (augment b u) ≤ 0} := by
    ext z
    simp [polar]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem polar_convex (b : E) (K : Set E) : Convex ℝ (polar b K) := by
  have he : polar b K = polarSet (augment b '' K) := by
    ext z
    simp [polar, polarSet]
  rw [he]
  exact polarSet_convex _

omit [InnerProductSpace ℝ E] in
theorem augment_norm (b u : E) : ‖augment b u‖ = Real.sqrt (1 + ‖u-b‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change Real.sqrt (‖(1 : ℝ)‖^2 + ‖u-b‖^2) = _
  rw [norm_one,one_pow]

/-- Lemma 13.8 in radius form, retaining the exact comparator norm. -/
theorem polar_distance [CompleteSpace E] {z : Lift E} (hu : u ∈ K)
    (hd : infDist z (polar b K) ≤ ε) :
    inner ℝ z (augment b u) ≤ ε * Real.sqrt (1 + ‖u-b‖^2) := by
  obtain ⟨p,hp⟩ := exists_projection (polar_nonempty b K) (polar_closed b K) (polar_convex b K) z
  rw [projection_distance hp] at hd
  rw [← augment_norm]
  calc
    _ ≤ inner ℝ (z-p) (augment b u) := by
      rw [inner_sub_left]
      linarith only [hp.mem u hu]
    _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- The factor 1+D holds when b is a feasible basepoint and D bounds
the diameter, or when D bounds the distance from u to the chosen b. -/
theorem polar_distance_le [CompleteSpace E] {z : Lift E} (hu : u ∈ K)
    (hd : infDist z (polar b K) ≤ ε) (hr : ‖u-b‖ ≤ D) :
    inner ℝ z (augment b u) ≤ ε * (D + 1) := by
  have hD := (norm_nonneg _).trans hr
  refine (polar_distance hu hd).trans
    (mul_le_mul_of_nonneg_left ?_ (infDist_nonneg.trans hd))
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hr 2]⟩

/-- Theorem 13.9 for linear or convex losses with supporting gradients.
All regret statements are against a fixed comparator chosen in hindsight. -/
theorem regret_of_approach [CompleteSpace E] {T : ℕ} (hT : 0 < T)
    {x g : ℕ → E} {f : ℕ → E → ℝ} (hu : u ∈ K) (hr : ‖u-b‖ ≤ D)
    (hd : infDist (average (fun t => reward b (x t) (g t)) T) (polar b K) ≤ ε)
    (hs : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ T * (D+1) * ε := by
  have h := polar_distance_le hu hd hr
  rw [average, real_inner_smul_left, sum_inner] at h
  simp only [reward_pair] at h
  rw [inv_mul_le_iff₀ (by positivity : 0 < (T : ℝ))] at h
  refine le_trans (sum_le_sum ?_) (h.trans_eq (by ring))
  intro t ht
  have hh := hs t (mem_range.mp ht)
  rw [inner_sub_right] at hh ⊢
  linarith only [hh]

/-- A best response to a linear loss is exactly a linear minimizer. -/
theorem response_iff_min (b : E) : reward b x g ∈ polar b K ↔
    IsMinOn (fun u => inner ℝ g u) K x := by
  simp only [polar, Set.mem_ofPred, reward_pair, inner_sub_right, sub_nonpos, isMinOn_iff]

theorem linear_responsive (b : E) (hne : K.Nonempty) (hk : IsCompact K) (F : Set E) :
    Responsive K F (reward b) (polar b K) := by
  intro g _
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn hne
    (continuous_const.inner continuous_id : Continuous (fun x => inner ℝ g x)).continuousOn
  exact ⟨x,hx,(response_iff_min b).2 hm⟩

/-- §13.3.3 for differentiable losses. The converse uses the supporting
inequality at the candidate optimum. -/
theorem response_iff_optimal [CompleteSpace E] (b : E) (hc : Convex ℝ K)
    (hx : x ∈ K) {f : E → ℝ} (hg : HasGradientAt f g x)
    (hs : ∀ u ∈ K, f x + inner ℝ g (u-x) ≤ f u) :
    reward b x g ∈ polar b K ↔ IsMinOn f K x := by
  rw [response_iff_min]
  constructor
  · intro hm u hu
    have hh := hs u hu
    rw [inner_sub_right] at hh
    have hi : inner ℝ g x ≤ inner ℝ g u := hm hu
    change f x ≤ f u
    linarith only [hh,hi]
  · intro hm u hu
    have hi := first_order_optimality hc hx hm hg hu
    rwa [inner_sub_right, sub_nonneg] at hi

theorem lifted_game (b : E) (hn : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K)
    (hn' : F.Nonempty) (hk' : IsCompact F) (hc' : Convex ℝ F) :
    IsGame K F (reward b) where
  row := hn
  col := hn'
  row_compact := hk
  col_compact := hk'
  row_convex := hc
  col_convex := hc'
  continuous := by
    apply Continuous.continuousOn
    unfold Function.uncurry reward
    fun_prop
  affine_row := by
    intro x _ y _ g _ a c _ _ ha
    apply (WithLp.equiv 2 (ℝ × E)).injective
    change (inner ℝ g (a • x + c • y - b),-g) =
      (a * inner ℝ g (x-b) + c * inner ℝ g (y-b),a • -g + c • -g)
    rw [← add_smul, ha, one_smul]
    congr 1
    rw [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_sub_right, inner_sub_right]
    linarith only [congrArg (fun r : ℝ => r * inner ℝ g b) ha]
  affine_col := by
    intro g _ h _ x _ a c _ _ _
    apply (WithLp.equiv 2 (ℝ × E)).injective
    change (inner ℝ (a • g + c • h) (x-b),-(a • g + c • h)) =
      (a * inner ℝ g (x-b) + c * inner ℝ h (x-b),a • -g + c • -h)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_neg, smul_neg, neg_add]

/-- Truncating a closed convex target to the range bound makes the
compact-target theorem applicable without losing any responses. -/
theorem approach_closed [FiniteDimensional ℝ E] {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {X : Set A} {Y : Set B} {U : A → B → E} {S : Set E}
    (h : IsGame X Y U) (hcl : IsClosed S) (hc : Convex ℝ S) (hr : Responsive X Y U S) :
    Approachable X Y U S := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r,hb⟩ := (h.row_compact.prod h.col_compact).exists_bound_of_continuousOn h.continuous
  let C := S ∩ closedBall (0 : E) r
  have hresp : Responsive X Y U C := by
    intro y hy
    obtain ⟨x,hx,hu⟩ := hr y hy
    refine ⟨x,hx,hu,?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hb (x,y) ⟨hx,hy⟩
  obtain ⟨y,hy⟩ := h.col
  obtain ⟨_,_,hu⟩ := hresp y hy
  have hne : C.Nonempty := ⟨_,hu⟩
  have hk : IsCompact C := (isCompact_closedBall _ _).inter_left hcl
  obtain ⟨a,ha,hr'⟩ := (blackwell h hne hk (hc.inter (convex_closedBall _ _))).2 hresp
  refine ⟨a,ha,fun v hv => ⟨(hr' v hv).1,?_⟩⟩
  exact squeeze_zero (fun _ => infDist_nonneg)
    (fun _ => infDist_le_infDist_of_subset Set.inter_subset_left hne) (hr' v hv).2

/-- The polar used in Algorithm 39 really is approachable, even though
it is generally unbounded. Here the column plays the linear cost vector. -/
theorem polar_approachable [FiniteDimensional ℝ E] (b : E)
    (hn : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K)
    (hn' : F.Nonempty) (hk' : IsCompact F) (hc' : Convex ℝ F) :
    Approachable K F (reward b) (polar b K) :=
  approach_closed (lifted_game b hn hk hc hn' hk' hc') (polar_closed b K) (polar_convex b K)
    (linear_responsive b hn hk F)

section Feedback

variable {B : Type*} {Y : Set B}

/-- Simulate nonlinear losses through observed gradients. This uses
causality, with no minimax hypothesis on the nonlinear payoff. -/
theorem feedback_approachable {S : Set (Lift E)} (hb : b ∈ K)
    (ha : Approachable K F (reward b) S) {d : B → E → E}
    (hd : ∀ y ∈ Y, ∀ x ∈ K, d y x ∈ F) :
    Approachable K Y (fun x y => reward b x (d y x)) S := by
  classical
  let d₀ := fun y x => d y (if x ∈ K then x else b)
  obtain ⟨a,hc,h⟩ := ha
  refine ⟨_,feedback_causal hc d₀,?_⟩
  intro y hy
  let g := feedback a d₀ y
  have hg (t : ℕ) : g t = d₀ (y t) (a g t) := feedback_eq hc d₀ y t
  have hmem : ∀ t, g t ∈ F := by
    intro t
    rw [hg]
    unfold d₀
    apply hd _ (hy t)
    split <;> assumption
  obtain ⟨hm,ht⟩ := h g hmem
  refine ⟨hm,?_⟩
  have he (t : ℕ) : d (y t) (a g t) = g t := by
    simpa only [d₀, ite_eq_left (hm t)] using (hg t).symm
  change Tendsto (fun T => infDist (average (fun t => reward b (a g t) (d (y t) (a g t))) T) S)
    atTop (𝓝 0)
  simp only [he]
  exact ht

/-- Algorithm 39 for differentiable or subdifferentiable losses. The
convergence bound is uniform over all comparators on a fixed path. -/
theorem approach_to_oco [CompleteSpace E] (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (ha : Approachable K F (reward b) (polar b K)) {f : B → E → ℝ} {d : B → E → E}
    (hg : ∀ y ∈ Y, ∀ x ∈ K, d y x ∈ F)
    (hs : ∀ y ∈ Y, ∀ x ∈ K, ∀ u ∈ K, f y x + inner ℝ (d y x) (u - x) ≤ f y u) :
    ∃ a : (ℕ → B) → ℕ → E, Causal a ∧
      ∀ y : ℕ → B, (∀ t, y t ∈ Y) → (∀ t, a y t ∈ K) ∧
        ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧ ∀ T : ℕ, 0 < T → ∀ u ∈ K,
          ∑ t ∈ range T, (f (y t) (a y t) - f (y t) u) ≤ T * R T := by
  obtain ⟨a,hc,h⟩ := feedback_approachable hb ha hg
  refine ⟨a,hc,fun y hy => ?_⟩
  obtain ⟨hm,ht⟩ := h y hy
  let g := fun t => d (y t) (a y t)
  let δ := fun T => infDist (average (fun t => reward b (a y t) (g t)) T) (polar b K)
  refine ⟨hm,fun T => (D+1) * δ T, ?_, ?_⟩
  · simpa only [mul_zero] using ht.const_mul (D+1)
  · intro T hT u hu
    rw [← mul_assoc]
    exact regret_of_approach (x := a y) (g := g) (f := fun t => f (y t))
      hT hu (hd u hu b hb) le_rfl (fun t _ => hs _ (hy t) _ (hm t) u hu)

end Feedback

/-- Theorem 13.9 specialized to linear costs. -/
theorem approach_to_olo [CompleteSpace E] (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (ha : Approachable K F (reward b) (polar b K)) :
    ∃ a : (ℕ → E) → ℕ → E, Causal a ∧
      ∀ g : ℕ → E, (∀ t, g t ∈ F) → (∀ t, a g t ∈ K) ∧
        ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ T : ℕ, 0 < T → ∀ u ∈ K,
          ∑ t ∈ range T, (inner ℝ (g t) (a g t) - inner ℝ (g t) u) ≤ T * B T := by
  exact approach_to_oco (Y := F) (f := fun g x => inner ℝ g x) (d := fun g _ => g)
    hb hd ha (fun _ hg _ _ => hg) (fun _ _ _ _ _ _ => by rw [inner_sub_right]; linarith)

/-- Lemma 13.8 fails for diameter alone if the lift is not centered.
The same example at T=1 gives a linear regret gap larger than the
claimed factor times the distance, as used in Theorem 13.9. -/
theorem uncentered_example :
    (∀ x ∈ Set.Icc (2 : ℝ) 3, ∀ y ∈ Set.Icc (2 : ℝ) 3, ‖x-y‖ ≤ 1) ∧
    infDist (reward (0 : ℝ) 3 1) (polar 0 (Set.Icc 2 3)) ≤ 9/20 ∧
    (9 : ℝ)/20 * (1+1) < inner ℝ (reward (0 : ℝ) 3 1) (augment 0 2) := by
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · let z : Lift ℝ := WithLp.toLp 2 (14/5, -(7/5))
    have hz : z ∈ polar 0 (Set.Icc (2 : ℝ) 3) := by
      intro u hu
      change inner ℝ (14/5 : ℝ) (1 : ℝ) + inner ℝ (-(7/5) : ℝ) (u-0) ≤ 0
      rw [Real.inner_apply,Real.inner_apply]
      linarith only [hu.1]
    refine (infDist_le_dist_of_mem hz).trans ?_
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9/20),
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖inner ℝ (1 : ℝ) (3-0 : ℝ) - 14/5‖ ^2 + ‖(-1 : ℝ) - -(7/5)‖ ^2 ≤ _
    norm_num [Real.norm_eq_abs, Real.inner_apply]
  · rw [reward_pair, Real.inner_apply]
    norm_num

/-- Algorithm 39 and Theorem 13.9 with a uniform distance bound.
The same rate applies to every cost sequence and every comparator,
so taking the worst case over sequences preserves the bound. -/
theorem approach_to_oco_uniform [CompleteSpace E] {B : Type*} {Y : Set B}
    (hb : b ∈ K) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    {a : (ℕ → E) → ℕ → E} (hc : Causal a) {R : ℕ → ℝ}
    (ha : ∀ g : ℕ → E, (∀ t, g t ∈ F) → (∀ t, a g t ∈ K) ∧
      ∀ T : ℕ, 0 < T →
        infDist (average (fun t => reward b (a g t) (g t)) T) (polar b K) ≤ R T)
    {f : B → E → ℝ} {d : B → E → E}
    (hg : ∀ y ∈ Y, ∀ x ∈ K, d y x ∈ F)
    (hs : ∀ y ∈ Y, ∀ x ∈ K, ∀ u ∈ K, f y x + inner ℝ (d y x) (u - x) ≤ f y u) :
    ∃ p : (ℕ → B) → ℕ → E, Causal p ∧
      ∀ y : ℕ → B, (∀ t, y t ∈ Y) → (∀ t, p y t ∈ K) ∧
        ∀ T : ℕ, 0 < T → ∀ u ∈ K,
          ∑ t ∈ range T, (f (y t) (p y t) - f (y t) u) ≤ T * (D+1) * R T := by
  classical
  let d₀ := fun y x => d y (if x ∈ K then x else b)
  refine ⟨_,feedback_causal hc d₀,?_⟩
  intro y hy
  let g := feedback a d₀ y
  have he (t : ℕ) : g t = d₀ (y t) (a g t) := feedback_eq hc d₀ y t
  have hmem : ∀ t, g t ∈ F := by
    intro t
    rw [he]
    unfold d₀
    apply hg _ (hy t)
    split <;> assumption
  obtain ⟨hm,hr⟩ := ha g hmem
  refine ⟨hm,?_⟩
  intro T hT u hu
  refine regret_of_approach (x := a g) (g := g) (f := fun t => f (y t))
    hT hu (hd u hu b hb) (hr T hT) ?_
  intro t _
  have hgrad : d (y t) (a g t) = g t := by
    simpa only [d₀, ite_eq_left (hm t)] using (he t).symm
  simpa only [hgrad] using hs _ (hy t) _ (hm t) u hu

end LeanOCO.Chapter13
