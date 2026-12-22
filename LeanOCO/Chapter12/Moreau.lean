module

public import LeanOCO.Chapter12.Regret
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moreau smoothing for online boosting

Hazan, *Introduction to Online Convex Optimization*, Chapter 12,
Exercises 3 and 4. We assume convexity, as in the main chapter.
A global infimal extension from K preserves the Lipschitz constant
and dominates the cost of projecting back onto K.
-/

@[expose] public section

namespace LeanOCO.Chapter12

open Metric LeanOCO.Chapter02 Finset Filter Topology
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {p : E → E} {G : ℝ≥0} {f : E → ℝ} {τ : ℝ}

/-- The greatest G-Lipschitz extension of f restricted to K. -/
noncomputable def liftLoss (K : Set E) (G : ℝ≥0) (f : E → ℝ) (x : E) : ℝ :=
  sInf ((fun y => f y + G * ‖x - y‖) '' K)

omit [InnerProductSpace ℝ E] in
theorem liftLoss_min (hk : IsCompact K) (hne : K.Nonempty)
    (hl : LipschitzOnWith G f K) (x : E) :
    (∃ z ∈ K, liftLoss K G f x = f z + G * ‖x - z‖) ∧
    ∀ y ∈ K, liftLoss K G f x ≤ f y + G * ‖x - y‖ := by
  have hc : ContinuousOn (fun y => f y + G * ‖x - y‖) K :=
    hl.continuousOn.add (show Continuous (fun y => (G : ℝ) * ‖x - y‖) by fun_prop).continuousOn
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn hne hc
  have he : liftLoss K G f x = f z + G * ‖x - z‖ := by
    refine IsLeast.csInf_eq ⟨⟨z,hz,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  exact ⟨⟨z,hz,he⟩, fun y hy => he.trans_le (hm hy)⟩

omit [InnerProductSpace ℝ E] in
theorem liftLoss_lipschitz (hk : IsCompact K) (hne : K.Nonempty)
    (hl : LipschitzOnWith G f K) : LipschitzWith G (liftLoss K G f) := by
  have aux (x y : E) : liftLoss K G f x - liftLoss K G f y ≤ G * ‖x-y‖ := by
    obtain ⟨z,hz,he⟩ := (liftLoss_min hk hne hl y).1
    have hi := (liftLoss_min hk hne hl x).2 z hz
    linarith only [he, hi, mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub x y z) G.coe_nonneg]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have hh := aux y x
  rw [norm_sub_rev y x] at hh
  exact ⟨by linarith only [hh], aux x y⟩

theorem liftLoss_convex (hk : IsCompact K) (hne : K.Nonempty)
    (hf : ConvexOn ℝ K f) (hl : LipschitzOnWith G f K) : ConvexOn ℝ Set.univ (liftLoss K G f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨u,hu,hu'⟩ := (liftLoss_min hk hne hl x).1
  obtain ⟨v,hv,hv'⟩ := (liftLoss_min hk hne hl y).1
  refine ((liftLoss_min hk hne hl _).2 _ (hf.1 hu hv ha hb hab)).trans ?_
  have h := hf.2 hu hv ha hb hab
  have hh := norm_add_le (a • (x-u)) (b • (y-v))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hh
  rw [hu', hv', smul_eq_mul, smul_eq_mul, add_sub_add_comm, ← smul_sub, ← smul_sub]
  rw [smul_eq_mul, smul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left hh G.coe_nonneg]

theorem projected_le_liftLoss (hk : IsCompact K) (hc : Convex ℝ K)
    (hp : ∀ x, IsProjection K x (p x))
    (hl : LipschitzOnWith G f K) (x : E) : f (p x) ≤ liftLoss K G f x := by
  obtain ⟨z,hz,he⟩ := (liftLoss_min hk ⟨_,(hp x).mem⟩ hl x).1
  have hi := hl.dist_le_mul _ (hp x).mem _ hz
  rw [Real.dist_eq, dist_eq_norm] at hi
  linarith only [he, (abs_le.mp hi).2,
    mul_le_mul_of_nonneg_left ((hp x).norm_sub_le hc hz) G.coe_nonneg]

/-- Minimize the penalized objective over the whole space. -/
noncomputable def proxCost (f : E → ℝ) (τ : ℝ) (x y : E) : ℝ :=
  f y + ‖x-y‖^2 / (2 * τ)

noncomputable def prox (f : E → ℝ) (τ : ℝ) (x : E) : E := by
  classical
  exact if h : ∃ z, ∀ y, proxCost f τ x z ≤ proxCost f τ x y then h.choose else x

noncomputable def moreau (f : E → ℝ) (τ : ℝ) (x : E) : ℝ :=
  proxCost f τ x (prox f τ x)

noncomputable def proxGrad (f : E → ℝ) (τ : ℝ) (x : E) : E :=
  τ⁻¹ • (x - prox f τ x)

variable [FiniteDimensional ℝ E]

/-- Coercivity follows from Lipschitz continuity, even on an unbounded domain. -/
theorem prox_min (hτ : 0 < τ) (hl : LipschitzWith G f) (x : E) :
    ∀ y, moreau f τ x ≤ proxCost f τ x y := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall x (2 * τ * G)
  have hc : Continuous (proxCost f τ x) := by
    have hf := hl.continuous
    unfold proxCost
    fun_prop
  have hx : x ∈ S := mem_closedBall_self (by positivity)
  obtain ⟨z,_,hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨x,hx⟩ hc.continuousOn
  have hex : ∃ z, ∀ y, proxCost f τ x z ≤ proxCost f τ x y := by
    refine ⟨z, fun y => ?_⟩
    by_cases hy : y ∈ S
    · exact hm hy
    refine (hm hx).trans ?_
    have hi := hl.norm_sub_le x y
    rw [Real.norm_eq_abs] at hi
    unfold S at hy
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
    unfold proxCost
    rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero,
      ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hi).2 hτ.le,
      mul_le_mul_of_nonneg_left hy.le (norm_nonneg (x-y))]
  unfold moreau prox
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem moreau_error (hτ : 0 < τ) (hl : LipschitzWith G f) (x : E) :
    moreau f τ x ≤ f x ∧ f x ≤ moreau f τ x + τ * (G : ℝ)^2 / 2 := by
  refine ⟨by simpa [proxCost] using prox_min hτ hl x x, ?_⟩
  let z := prox f τ x
  have hi := hl.norm_sub_le x z
  rw [Real.norm_eq_abs] at hi
  change f x ≤ (f z + ‖x-z‖^2 / (2 * τ)) + _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).2 hτ.le,
    sq_nonneg (‖x-z‖ - τ * G)]

private theorem prox_support (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f)
    (hl : LipschitzWith G f) (x y : E) :
    f (prox f τ x) + inner ℝ (proxGrad f τ x) (y - prox f τ x) ≤ f y := by
  let z := prox f τ x
  have ht : Tendsto (fun t : ℝ => f y + t * (‖y-z‖^2 / (2 * τ))) (𝓝[>] 0) (𝓝 (f y)) := by
    have h : Continuous (fun t : ℝ => f y + t * (‖y-z‖^2 / (2*τ))) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t h
  have hs := hf.2 (Set.mem_univ z) (Set.mem_univ y) (sub_nonneg.mpr h.2.le) h.1.le (by ring)
  rw [show (1-t) • z + t • y = z + t • (y-z) by
        rw [sub_smul, one_smul, smul_sub]; abel, smul_eq_mul, smul_eq_mul] at hs
  have hp := prox_min hτ hl x (z + t • (y-z))
  change f z + ‖x-z‖^2 / (2*τ) ≤ f (z + t • (y-z)) +
    ‖x - (z + t • (y-z))‖^2 / (2*τ) at hp
  rw [← sub_sub, norm_sub_sq_real (x-z) (t • (y-z)), norm_smul, Real.norm_of_nonneg h.1.le,
    real_inner_smul_right] at hp
  change f z + inner ℝ (τ⁻¹ • (x-z)) (y-z) ≤ _
  rw [real_inner_smul_left]
  apply le_of_mul_le_mul_left _ h.1
  field_simp at hp ⊢
  linarith only [hp, mul_le_mul_of_nonneg_right hs hτ.le]

theorem proxGrad_bound (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f)
    (hl : LipschitzWith G f) (x : E) : ‖proxGrad f τ x‖ ≤ G := by
  let z := prox f τ x
  have hs := prox_support hτ hf hl x x
  change f z + inner ℝ (τ⁻¹ • (x-z)) (x-z) ≤ f x at hs
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hs
  have hi := hl.norm_sub_le x z
  rw [Real.norm_eq_abs] at hi
  change ‖τ⁻¹ • (x-z)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ]
  rcases (norm_nonneg (x-z)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; exact G.coe_nonneg
  apply le_of_mul_le_mul_right _ hz
  linarith only [hs,(abs_le.mp hi).2]

theorem moreau_models (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f)
    (hl : LipschitzWith G f) :
    LowerModelOn Set.univ (moreau f τ) (proxGrad f τ) 0 ∧
    UpperModelOn Set.univ (moreau f τ) (proxGrad f τ) (1/τ) := by
  constructor
  · intro x _ y _
    let z := prox f τ x
    let w := prox f τ y
    have hs := prox_support hτ hf hl x w
    change f z + inner ℝ (τ⁻¹ • (x-z)) (w-z) ≤ f w at hs
    change f z + ‖x-z‖^2 / (2*τ) + inner ℝ (τ⁻¹ • (x-z)) (y-x) +
      (0 : ℝ) / 2 * ‖y-x‖^2 ≤ f w + ‖y-w‖^2 / (2*τ)
    have hq := sq_nonneg ‖(x-z) - (y-w)‖
    rw [norm_sub_sq_real] at hq
    have he : inner ℝ (x-z) (y-x) = inner ℝ (x-z) (y-w) + inner ℝ (x-z) (w-z) - ‖x-z‖^2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← inner_sub_right]
      congr 1
      abel
    rw [real_inner_smul_left, he]
    rw [real_inner_smul_left] at hs
    field_simp at hs ⊢
    linarith only [hs,hq]
  · intro x _ y _
    let z := prox f τ x
    refine (prox_min hτ hl y z).trans ?_
    change f z + ‖y-z‖^2 / (2*τ) ≤ f z + ‖x-z‖^2 / (2*τ) +
      inner ℝ (τ⁻¹ • (x-z)) (y-x) + (1/τ)/2 * ‖y-x‖^2
    have he := norm_add_sq_real (x-z) (y-x)
    rw [show (x-z)+(y-x) = y-z by abel] at he
    rw [real_inner_smul_left, he]
    exact le_of_eq (by ring)

theorem moreau_gradient (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f)
    (hl : LipschitzWith G f) (x : E) :
    HasGradientAt (moreau f τ) (proxGrad f τ x) x := by
  obtain ⟨hlow,hupp⟩ := moreau_models hτ hf hl
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun h : E => (1 / τ) / 2 * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E)).const_mul ((1 / τ) / 2)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with h hh
  have hl' := hlow x (Set.mem_univ _) (x+h) (Set.mem_univ _)
  have hu' := hupp x (Set.mem_univ _) (x+h) (Set.mem_univ _)
  unfold LeanOptimization.SmoothAt at hu'
  unfold LeanOptimization.SupportsAt at hl'
  rw [add_sub_cancel_left] at hu' hl'
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply, abs_le]
  have hi : (1 / τ) / 2 * ‖h‖ ≤ ε := hh.le
  constructor
  · linarith only [hl', show 0 ≤ ε * ‖h‖ by positivity]
  · linarith only [hu', mul_le_mul_of_nonneg_right hi (norm_nonneg h)]

theorem moreau_smooth (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f)
    (hl : LipschitzWith G f) (x y : E) :
    ‖∇ (moreau f τ) x - ∇ (moreau f τ) y‖ ≤ (1/τ) * ‖x-y‖ := by
  rw [(moreau_gradient hτ hf hl x).gradient, (moreau_gradient hτ hf hl y).gradient]
  let z := prox f τ x
  let w := prox f τ y
  let g := proxGrad f τ x - proxGrad f τ y
  have hs : inner ℝ g (z-w) ≥ 0 := by
    have hx : f z + inner ℝ (proxGrad f τ x) (w-z) ≤ f w := prox_support hτ hf hl x w
    have hy : f w + inner ℝ (proxGrad f τ y) (z-w) ≤ f z := prox_support hτ hf hl y z
    rw [← neg_sub z w, inner_neg_right] at hx
    unfold g
    rw [inner_sub_left]
    linarith
  have he : x-y = z-w + τ • g := by
    unfold g proxGrad
    rw [smul_sub, smul_inv_smul₀ hτ.ne', smul_inv_smul₀ hτ.ne']
    unfold z w
    abel
  have h := real_inner_le_norm g (x-y)
  rw [he, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← he] at h
  change ‖g‖ ≤ _
  rcases (norm_nonneg g).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ]
  apply le_of_mul_le_mul_left _ hz
  linarith only [hs,h]

/-- Moreau smoothing of a convex loss retains its Lipschitz constant. -/
theorem moreau_lipschitz (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f)
    (hl : LipschitzWith G f) : LipschitzWith G (moreau f τ) := by
  have aux (x y : E) : moreau f τ x - moreau f τ y ≤ G * ‖x-y‖ := by
    have h := (moreau_models hτ hf hl).1 x (Set.mem_univ _) y (Set.mem_univ _)
    have gap := h.linear_gap
    linarith only [gap, (real_inner_le_norm (proxGrad f τ x) (x-y)).trans
      (mul_le_mul_of_nonneg_right (proxGrad_bound hτ hf hl x) (norm_nonneg _))]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have hh := aux y x
  rw [norm_sub_rev y x] at hh
  exact ⟨by linarith only [hh], aux x y⟩

variable {A : Type*} {T N : ℕ} {c : E} {γ D R : ℝ}
variable {H : Set (A → E)} {h : A → E} {W : ℕ → Learner A E}

noncomputable def moreauFeedback (K : Set E) (G : ℝ≥0) (τ : ℝ)
    (f : ℕ → E → ℝ) (t : ℕ) := proxGrad (liftLoss K G (f t)) τ

/-- Exercise 4. A dimension-free bound using only the loss on K,
with a single normalization GD for the weak learners. -/
theorem moreau_boost (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hk : IsCompact K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    {f : ℕ → E → ℝ} (hf : ∀ t < T, ConvexOn ℝ K (f t))
    (hl : ∀ t < T, LipschitzOnWith G (f t) K)
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ p ∈ H, ∀ x, p x ∈ K) :
    let τ := 2 * D / (G * γ * Real.sqrt N)
    let p := projection ⟨c,hc⟩ hk.isClosed hK
    (∑ t ∈ range T, (f t (predict p W a c γ (G*D) (moreauFeedback K G τ f) N t) -
      f t (h (a t)))) ≤ 2 * G * D * T / (γ * Real.sqrt N) + G * D * R / γ := by
  let τ := 2 * D / (G * γ * Real.sqrt N)
  have ht : 0 < τ := by unfold τ; positivity
  have hconv := fun t h => liftLoss_convex hk ⟨c,hc⟩ (hf t h) (hl t h)
  have hlip := fun t h => liftLoss_lipschitz hk ⟨c,hc⟩ (hl t h)
  have hm : Models (fun t => moreau (liftLoss K G (f t)) τ)
      (moreauFeedback K G τ f) G (1/τ) T :=
    ⟨fun t h => (moreau_models ht (hconv t h) (hlip t h)).1,
     fun t h => (moreau_models ht (hconv t h) (hlip t h)).2,
     fun t h => proxGrad_bound ht (hconv t h) (hlip t h)⟩
  have hp := projection_spec ⟨c,hc⟩ hk.isClosed hK
  have hs := proxy_regret hw hK hc hγ (by positivity) hd (by positivity) hm a hN hh hH
    (proj := projection ⟨c,hc⟩ hk.isClosed hK) (f := f) (C₁ := τ * (G : ℝ)^2 / 2) (C₂ := 0)
    (fun t h x => (projected_le_liftLoss hk hK hp (hl t h) x).trans
      (moreau_error ht (hlip t h) x).2)
    (fun t h u hu => (moreau_error ht (hlip t h) u).1.trans (by
      simpa using (liftLoss_min hk ⟨c,hc⟩ (hl t h) u).2 u hu))
  refine hs.trans_eq ?_
  unfold τ
  field_simp
  linear_combination D * (G : ℝ) * (T : ℝ) * Real.sq_sqrt (Nat.cast_nonneg N)

end LeanOCO.Chapter12
