module

public import LeanOCO.Chapter12.Extension
public import LeanOCO.Chapter12.Moreau

/-!
# Boosting with a single weak learner

Algorithm 36 (§12.2.1). The learner sees the current context and past linear
feedback. We invoke its pathwise guarantee on the sequence obtained by
linearizing at its own amplified predictions. The projection and penalty
are the ones used by Algorithm 37, without ball smoothing.
-/

@[expose] public section

namespace LeanOCO.Chapter12.OneCall

open Finset Filter Metric Topology LeanOCO.Chapter02
open scoped NNReal

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : ℕ} {K : Set E} {c : E} {γ D R : ℝ} {G : ℝ≥0}
variable {H : Set (A → E)} {h : A → E} {W : Learner A E}
variable {p : E → E} {f : ℕ → E → ℝ}

/-- A subgradient at a point of the whole space. -/
def Supports (F : E → ℝ) (x g : E) : Prop :=
  ∀ y, F x + inner ℝ g (y - x) ≤ F y

/-- Every subgradient of a globally Lipschitz loss has the required norm bound. -/
theorem Supports.bound {F : E → ℝ} {x g : E} (hs : Supports F x g)
    (hl : LipschitzWith G F) : ‖g‖ ≤ G := by
  have hi := hs (x + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hi
  have hu := hl.norm_sub_le (x + g) x
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hu
  rcases (norm_nonneg g).eq_or_lt with hg | hg
  · rw [← hg]; exact G.coe_nonneg
  apply le_of_mul_le_mul_right _ hg
  linarith only [hi, (abs_le.mp hu).2]

/-- Algorithm 36. Only feedback at strictly earlier indices
enters the call to the learner. The parameter B is the loss scale. -/
noncomputable def scaled (W : Learner A E) (a : ℕ → A) (c : E) (γ B : ℝ)
    (q : ℕ → E → E) (t : ℕ) : E :=
  amplify c γ (W t (fun i => a i.val)
    (fun i => B⁻¹ • q i.val (scaled W a c γ B q i.val)))
termination_by t
decreasing_by exact Fin.isLt _

theorem scaled_eq (W : Learner A E) (a : ℕ → A) (c : E) (γ B : ℝ)
    (q : ℕ → E → E) (t : ℕ) :
    scaled W a c γ B q t =
      amplify c γ (response W a (normalize B (fun s => q s (scaled W a c γ B q s))) t) := by
  unfold response normalize
  rw [scaled]

theorem scaled_causal (W : Learner A E) (c : E) (γ B : ℝ)
    {a b : ℕ → A} {q r : ℕ → E → E} {t : ℕ}
    (ha : ∀ s ≤ t, a s = b s) (hq : ∀ s < t, q s = r s) :
    scaled W a c γ B q t = scaled W b c γ B r t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have h₁ : (fun i : Fin (t+1) => a i.val) = (fun i : Fin (t+1) => b i.val) :=
      funext fun i => ha _ (Nat.le_of_lt_succ i.isLt)
    have h₂ : (fun i : Fin t => B⁻¹ • q i.val (scaled W a c γ B q i.val)) =
        (fun i : Fin t => B⁻¹ • r i.val (scaled W b c γ B r i.val)) := by
      funext i
      rw [hq _ i.isLt, ih _ i.isLt (fun j hj => ha j (hj.trans i.isLt.le))
        (fun j hj => hq j (hj.trans i.isLt))]
    conv_lhs => rw [scaled]
    conv_rhs => rw [scaled]
    rw [h₁, h₂]

/-- The one-call bound for any subgradients selected at the realized points.
The weak inequality is applied to the actual normalized feedback, even
though this sequence was generated using the learner's current responses. -/
theorem regret_of_supports (hw : IsWeak W K c H γ R T)
    (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K)
    (hγ : 0 < γ) (hG : 0 < G) (hD : 0 < D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hl : ∀ t < T, LipschitzWith G (f t)) (a : ℕ → A)
    (hh : h ∈ convexHull ℝ H) (hH : ∀ v ∈ H, ∀ x, v x ∈ K)
    (q : ℕ → E → E) :
    let z := scaled W a c γ (2 * G * D) q
    (∀ t < T, Supports (penalize p G (f t)) (z t) (q t (z t))) →
    (∑ t ∈ range T, (f t (p (z t)) - f t (h (a t)))) ≤ 2 * G * D * R / γ := by
  intro z hs
  let g := fun t => q t (z t)
  have hg : ∀ t < T, ‖g t‖ ≤ 2 * (G : ℝ) := by
    intro t ht
    simpa only [NNReal.coe_add, two_mul] using
      (hs t ht).bound (penalty_lipschitz hp (hl t ht) G)
  refine le_trans ?_ (hw.scaled hγ (by positivity : 0 < 2 * (G : ℝ) * D) hd a g hg hh)
  apply sum_le_sum
  intro t ht
  have ht' := mem_range.mp ht
  have hz : z t = amplify c γ (response W a (normalize (2 * G * D) g) t) :=
    scaled_eq W a c γ _ q t
  rw [← hz]
  have hf := hs t ht' (h (a t))
  have he : penalize p G (f t) (h (a t)) = f t (h (a t)) := by
    rw [penalize, distance_zero hp (hull_mem hK hH hh _), mul_zero, add_zero]
  rw [he, ← neg_sub (z t) (h (a t)), inner_neg_right] at hf
  change _ ≤ inner ℝ (q t (z t)) (z t - h (a t))
  linarith only [hf, projection_penalty p (hl t ht') (z t)]

variable [FiniteDimensional ℝ E]

/-- Existence of a supporting vector without assuming differentiability.
Take a cluster point of the uniformly bounded Moreau gradients. The
Moreau approximation is used only in this existence proof. -/
theorem exists_support {F : E → ℝ} (hf : ConvexOn ℝ Set.univ F)
    (hl : LipschitzWith G F) (x : E) : ∃ g, Supports F x g := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let τ := fun n : ℕ => (1 / 2 : ℝ) ^ n
  have ht (n) : 0 < τ n := by unfold τ; positivity
  have ht₀ : Tendsto τ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) one_half_lt_one
  let v := fun n => proxGrad F (τ n) x
  have hv (n) : v n ∈ closedBall (0 : E) (G : ℝ) := by
    rw [mem_closedBall, dist_zero_right]
    exact proxGrad_bound (ht n) hf hl x
  obtain ⟨g, _, φ, hφ, hg⟩ :=
    (isCompact_closedBall (0 : E) (G : ℝ)).tendsto_subseq hv
  refine ⟨g, fun y => ?_⟩
  have ht' : Tendsto (fun n => τ (φ n)) atTop (𝓝 0) := ht₀.comp hφ.tendsto_atTop
  have hi : Tendsto (fun n => inner ℝ (v (φ n)) (y - x)) atTop (𝓝 (inner ℝ g (y - x))) :=
    hg.inner tendsto_const_nhds
  have hlim := (tendsto_const_nhds (x := F x)).add hi
  have hlim' := (tendsto_const_nhds (x := F y)).add (ht'.mul_const ((G : ℝ)^2 / 2))
  rw [zero_mul, add_zero] at hlim'
  apply le_of_tendsto_of_tendsto' hlim hlim'
  intro n
  have hm := (moreau_models (ht (φ n)) hf hl).1 x (Set.mem_univ _) y (Set.mem_univ _)
  simp only [LeanOptimization.supportsAt_zero] at hm
  change F x + inner ℝ (proxGrad F (τ (φ n)) x) (y - x) ≤ F y + τ (φ n) * ((G : ℝ)^2 / 2)
  linarith only [hm, (moreau_error (ht (φ n)) hl x).2, (moreau_error (ht (φ n)) hl y).1]

noncomputable def subgrad (F : E → ℝ) (x : E) : E := by
  classical
  exact if h : ∃ g, Supports F x g then h.choose else 0

omit [FiniteDimensional ℝ E] in
private theorem subgrad_spec {F : E → ℝ} {x : E}
    (he : ∃ g, Supports F x g) : Supports F x (subgrad F x) := by
  rw [subgrad, dite_eq_left he]
  exact he.choose_spec

/-- Theorem 12.2, with a concrete projection and subgradient
selection. Take c = 0 to obtain the centered algorithm in the text. -/
theorem regret (hw : IsWeak W K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K)
    (hγ : 0 < γ) (hG : 0 < G) (hD : 0 < D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hh : h ∈ convexHull ℝ H) (hH : ∀ v ∈ H, ∀ x, v x ∈ K) :
    let p := projection ⟨c,hc⟩ hcl hK
    let z := scaled W a c γ (2 * G * D) (fun t => subgrad (penalize p G (f t)))
    (∑ t ∈ range T, (f t (p (z t)) - f t (h (a t)))) ≤ 2 * G * D * R / γ := by
  let p := projection ⟨c,hc⟩ hcl hK
  have hp : ∀ x, IsProjection K x (p x) := projection_spec ⟨c,hc⟩ hcl hK
  refine regret_of_supports hw hp hK hγ hG hD hd hl a hh hH
    (fun t => subgrad (penalize p G (f t))) ?_
  intro t ht
  let z := scaled W a c γ (2 * G * D) (fun s => subgrad (penalize p G (f s)))
  have he := exists_support (penalty_convex hp hK (hf t ht) G)
    (penalty_lipschitz hp (hl t ht) G) (z t)
  exact subgrad_spec he

end LeanOCO.Chapter12.OneCall
