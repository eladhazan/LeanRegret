module

public import LeanOCO.Chapter13.Support
public import Mathlib.Topology.Sion

/-!
# The Blackwell characterization

Hazan, *Introduction to Online Convex Optimization*, §§13.1–13.2.
The characterization needs more than closed bounded convex action sets.
Theorem 13.4 and Lemma 13.6 assume continuity and affinity in each action.
Sion applies to the scalar payoff for one fixed direction at a time.
-/

@[expose] public section

namespace LeanOCO.Chapter13

open Metric Finset Filter LeanOCO.Chapter02 LeanOCO.Chapter03
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B : Type*}

/-- Definition 13.3. A strategy reads only the prefix preceding its round. -/
def Causal (a : (ℕ → B) → ℕ → A) : Prop :=
  ∀ y y' t, (∀ s < t, y s = y' s) → a y t = a y' t

def Approachable (X : Set A) (Y : Set B) (U : A → B → E) (S : Set E) : Prop :=
  ∃ a : (ℕ → B) → ℕ → A, Causal a ∧
    ∀ y : ℕ → B, (∀ t, y t ∈ Y) → (∀ t, a y t ∈ X) ∧
      Tendsto (fun T => infDist (average (fun t => U (a y t) (y t)) T) S) atTop (𝓝 0)

/-- Pointwise condition of Theorem 13.4. -/
def Responsive (X : Set A) (Y : Set B) (U : A → B → E) (S : Set E) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, U x y ∈ S

/-- Scalar halfspace condition of Lemma 13.6. -/
def Separable (X : Set A) (Y : Set B) (U : A → B → E) (S : Set E) : Prop :=
  ∀ w ∈ closedBall (0 : E) 1, ∃ x ∈ X, ∀ y ∈ Y, inner ℝ w (U x y) ≤ support S w

/-- Feed the current decision and observation into a feedback map.
A causal policy can use the past feedback padded by zeros. -/
noncomputable def feedback (a : (ℕ → E) → ℕ → E) (d : B → E → E)
    (y : ℕ → B) (t : ℕ) : E :=
  d (y t) (a (fun s => if _h : s < t then feedback a d y s else 0) t)
termination_by t

omit [InnerProductSpace ℝ E] in
theorem feedback_eq {a : (ℕ → E) → ℕ → E} (ha : Causal a) (d : B → E → E)
    (y : ℕ → B) (t : ℕ) :
    feedback a d y t = d (y t) (a (feedback a d y) t) := by
  conv_lhs => rw [feedback]
  congr 1
  apply ha
  intro s hs
  simp only [dite_eq_left hs]

omit [InnerProductSpace ℝ E] in
theorem feedback_causal {a : (ℕ → E) → ℕ → E} (ha : Causal a) (d : B → E → E) :
    Causal (fun y => a (feedback a d y)) := by
  intro y y' t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro he
    apply ha
    intro s hs
    have hh : a (feedback a d y) s = a (feedback a d y') s :=
      ih s hs (fun i hi => he i (lt_trans hi hs))
    rw [feedback_eq ha, feedback_eq ha, he s hs, hh]

/-- Algorithm 38 with an arbitrary causal OCO policy for the dual losses.
The regret hypothesis only needs to hold on feasible reward streams.
A single policy works at every horizon. -/
theorem oco_to_approach [CompleteSpace E] {X : Set A} {Y : Set B}
    {U : A → B → E} {S : Set E} (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S)
    {o : E → A} (ho : ∀ v ∈ closedBall (0 : E) 1, o v ∈ X ∧
      ∀ y ∈ Y, inner ℝ v (U (o v) y) ≤ support S v)
    {w : (ℕ → E) → ℕ → E} (hw : Causal w)
    (hK : ∀ z t, w z t ∈ closedBall (0 : E) 1)
    {R : ℕ → ℝ} (hr : ∀ z : ℕ → E, (∀ t, ∃ x ∈ X, ∃ y ∈ Y, z t = U x y) →
      ∀ T : ℕ, 0 < T → ∀ v ∈ closedBall (0 : E) 1,
        ∑ t ∈ range T, (dualLoss S (z t) (w z t) - dualLoss S (z t) v) ≤ R T) :
    ∃ a : (ℕ → B) → ℕ → A, Causal a ∧ ∀ y : ℕ → B, (∀ t, y t ∈ Y) →
      (∀ t, a y t ∈ X) ∧ ∀ T : ℕ, 0 < T →
        infDist (average (fun t => U (a y t) (y t)) T) S ≤ R T / T := by
  let d := fun y v => U (o v) y
  let a := fun y t => o (w (feedback w d y) t)
  refine ⟨a,fun y y' t he => congrArg o (feedback_causal hw d y y' t he), ?_⟩
  intro y hy
  let z := feedback w d y
  have he (t : ℕ) : z t = U (a y t) (y t) := feedback_eq hw d y t
  have hm (t : ℕ) : a y t ∈ X := (ho _ (hK z t)).1
  refine ⟨hm,?_⟩
  intro T hT
  have hs (t : ℕ) (_ : t < T) : inner ℝ (w z t) (z t) ≤ support S (w z t) := by
    rw [he t]
    exact (ho _ (hK z t)).2 _ (hy t)
  rw [← funext he]
  exact approach_of_regret hne hk hc hT hs
    (hr z (fun t => ⟨_,hm t,_,hy t,he t⟩) T hT)

variable [NormedAddCommGroup A] [NormedSpace ℝ A]
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {X : Set A} {Y : Set B} {U : A → B → E} {S : Set E}

/-- Definition 13.2. The action sets are compact and convex. The payoff is arbitrary. -/
structure GeneralizedGame (X : Set A) (Y : Set B) (_U : A → B → E) : Prop where
  row : X.Nonempty
  col : Y.Nonempty
  row_compact : IsCompact X
  col_compact : IsCompact Y
  row_convex : Convex ℝ X
  col_convex : Convex ℝ Y

/-- The extra payoff hypotheses of Theorem 13.4 and Lemma 13.6. -/
structure IsGame (X : Set A) (Y : Set B) (U : A → B → E) : Prop
    extends GeneralizedGame X Y U where
  continuous : ContinuousOn (Function.uncurry U) (X ×ˢ Y)
  affine_row : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    U (a • x + b • x') y = a • U x y + b • U x' y
  affine_col : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    U x (a • y + b • y') = a • U x y + b • U x y'

theorem IsGame.row_continuous (h : IsGame X Y U) {y : B} (hy : y ∈ Y) :
    ContinuousOn (fun x => U x y) X :=
  h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx,hy⟩)

theorem IsGame.col_continuous (h : IsGame X Y U) {x : A} (hx : x ∈ X) :
    ContinuousOn (fun y => U x y) Y :=
  h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hy => ⟨hx,hy⟩)

/-- Fix the direction w before applying minimax. The resulting row may
depend on w and must work simultaneously against all columns. -/
theorem IsGame.separable (h : IsGame X Y U) (hk : IsCompact S)
    (hr : Responsive X Y U S) : Separable X Y U S := by
  intro w _
  let f := fun x y => inner ℝ w (U x y)
  have hc (y) (hy : y ∈ Y) : ConvexOn ℝ X (fun x => f x y) := by
    refine ⟨h.row_convex, ?_⟩
    intro x hx z hz a b ha hb hab
    dsimp only [f]
    rw [h.affine_row _ hx _ hz _ hy a b ha hb hab, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  have hd (x) (hx : x ∈ X) : ConcaveOn ℝ Y (fun y => f x y) := by
    refine ⟨h.col_convex, ?_⟩
    intro y hy z hz a b ha hb hab
    dsimp only [f]
    rw [h.affine_col _ hy _ hz _ hx a b ha hb hab, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  obtain ⟨x,hx,y,hy,hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    h.row h.row_convex h.row_compact
    (fun _ hy => (continuousOn_const.inner (h.row_continuous hy)).lowerSemicontinuousOn)
    (fun _ hy => (hc _ hy).quasiconvexOn)
    h.col_convex h.col h.col_compact
    (fun _ hx => (continuousOn_const.inner (h.col_continuous hx)).upperSemicontinuousOn)
    (fun _ hx => (hd _ hx).quasiconcaveOn)
  obtain ⟨z,hz,hresp⟩ := hr y hy
  exact ⟨x,hx,fun v hv => (hs z hz v hv).trans (le_support hk hresp w)⟩

/-- Necessity follows by fixing a column forever. Every finite average
belongs to the same compact convex image of the row strategy set. -/
theorem IsGame.necessary (h : IsGame X Y U) (hne : S.Nonempty) (hcl : IsClosed S)
    (ha : Approachable X Y U S) : Responsive X Y U S := by
  intro b hb
  let C := (fun x => U x b) '' X
  have hc : Convex ℝ C := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨x',hx',rfl⟩ a d ha hd had
    exact ⟨_,h.row_convex hx hx' ha hd had,h.affine_row _ hx _ hx' _ hb a d ha hd had⟩
  have hk : IsCompact C := h.row_compact.image_of_continuousOn (h.row_continuous hb)
  obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn (h.row.image _) (continuous_infDist_pt S).continuousOn
  obtain ⟨a,_,hA⟩ := ha
  obtain ⟨hmem,ht⟩ := hA (fun _ => b) (fun _ => hb)
  have hzero : infDist p S ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with T hT
    apply hm
    rw [average, Finset.smul_sum]
    refine hc.sum_mem (fun _ _ => by positivity) ?_ (fun t _ => ⟨_,hmem t,rfl⟩)
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have hs := (hcl.mem_iff_infDist_zero hne).2 (le_antisymm hzero infDist_nonneg)
  obtain ⟨x,hx,rfl⟩ := hp
  exact ⟨x,hx,hs⟩

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- A strategy can be chosen once for all horizons. Its state is the
Chapter 3 recursion, with support point minus payoff as subgradient.
Only the directional oracle and bound are used, even for nonlinear payoffs. -/
theorem ogd_strategy_of_bound [CompleteSpace E] (hrow : X.Nonempty)
    (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S) (hor : Separable X Y U S)
    {G : ℝ} (hG : 0 < G)
    (hbound : ∀ x ∈ X, ∀ y ∈ Y, ∀ p ∈ S, ‖p - U x y‖ ≤ G) :
    ∃ a : (ℕ → B) → ℕ → A, Causal a ∧ ∀ y : ℕ → B, (∀ t, y t ∈ Y) →
      (∀ t, a y t ∈ X) ∧ ∀ T : ℕ, 0 < T →
        infDist (average (fun t => U (a y t) (y t)) T) S ≤ 3 * G / Real.sqrt T := by
  let K := closedBall (0 : E) 1
  have hK : Convex ℝ K := convex_closedBall _ _
  have h₀ : (0 : E) ∈ K := mem_closedBall_self zero_le_one
  have hex (v : E) : ∃ x ∈ X, v ∈ K → ∀ y ∈ Y, inner ℝ v (U x y) ≤ support S v := by
    by_cases hv : v ∈ K
    · obtain ⟨x,hx,ho⟩ := hor v hv
      exact ⟨x,hx,fun _ => ho⟩
    · exact ⟨hrow.choose,hrow.choose_spec,fun hm => (hv hm).elim⟩
  choose o ho hs using hex
  choose p hp hmax using support_max hne hk
  let proj := projection ⟨0,h₀⟩ isClosed_closedBall hK
  let g := fun (y : ℕ → B) (t : ℕ) (v : E) => p v - U (o v) (y t)
  let d := fun y => ogd proj 0 (ogdRate 2 G) (g y)
  let a := fun y t => o (d y t)
  have causal : Causal d := by
    intro y y' t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro he
      have hh := ih (fun s hst => he s (by omega))
      change proj (d y t - ogdRate 2 G t • (p (d y t) - U (o (d y t)) (y t))) =
        proj (d y' t - ogdRate 2 G t • (p (d y' t) - U (o (d y' t)) (y' t)))
      rw [hh, he t (by omega)]
  refine ⟨a,fun y y' t he => congrArg o (causal y y' t he), ?_⟩
  intro y hy
  refine ⟨fun _ => ho _, ?_⟩
  intro T hT
  let z := fun t => U (a y t) (y t)
  have run : IsOGDRun K T (ogdRate 2 G) (d y) (fun t => g y t (d y t)) :=
    ogd_isRun (projection_spec _ _ _) h₀ T _ _
  have hd : ∀ v ∈ K, ∀ w ∈ K, ‖v-w‖ ≤ 2 := by
    intro v hv w hw
    simp only [K, mem_closedBall, dist_zero_right] at hv hw
    exact (norm_sub_le v w).trans (by linarith)
  have hg (t : ℕ) (_ : t < T) : ‖g y t (d y t)‖ ≤ G :=
    hbound _ (ho _) _ (hy t) _ (hp _)
  have hsub (t : ℕ) (_ : t < T) (v : E) (_ : v ∈ K) :
      dualLoss S (z t) (d y t) + inner ℝ (g y t (d y t)) (v - d y t) ≤ dualLoss S (z t) v := by
    change dualLoss S (z t) (d y t) + inner ℝ (p (d y t) - z t) (v - d y t) ≤ _
    unfold dualLoss
    rw [hmax (d y t), real_inner_comm (v - d y t), inner_sub_left,
      inner_sub_right, inner_sub_right]
    linarith only [le_support hk (hp (d y t)) v]
  have hr (v : E) (hv : v ∈ K) :=
    run.regret_le (f := fun t => dualLoss S (z t)) hK (by norm_num) hG hd hg hsub hv
  have ho' (t : ℕ) (ht : t < T) : inner ℝ (d y t) (z t) ≤ support S (d y t) :=
    hs _ (run.mem t ht.le) _ (hy t)
  refine (approach_of_regret hne hk hc hT ho' hr).trans_eq ?_
  have hpos : 0 < Real.sqrt T := by positivity
  field_simp
  nlinarith [congrArg (fun r : ℝ => G * r) (Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ)))]

/-- The OGD bound specialized to games satisfying the Blackwell hypotheses. -/
theorem ogd_strategy [CompleteSpace E] (h : IsGame X Y U)
    (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S) (hor : Separable X Y U S)
    {G : ℝ} (hG : 0 < G)
    (hbound : ∀ x ∈ X, ∀ y ∈ Y, ∀ p ∈ S, ‖p - U x y‖ ≤ G) :
    ∃ a : (ℕ → B) → ℕ → A, Causal a ∧ ∀ y : ℕ → B, (∀ t, y t ∈ Y) →
      (∀ t, a y t ∈ X) ∧ ∀ T : ℕ, 0 < T →
        infDist (average (fun t => U (a y t) (y t)) T) S ≤ 3 * G / Real.sqrt T :=
  ogd_strategy_of_bound h.row hne hk hc hor hG hbound

theorem IsGame.sufficient [CompleteSpace E] (h : IsGame X Y U)
    (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S)
    (hor : Separable X Y U S) : Approachable X Y U S := by
  obtain ⟨B₁,h1⟩ := hk.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id S)
  obtain ⟨B₂,h2⟩ := (h.row_compact.prod h.col_compact).exists_bound_of_continuousOn h.continuous
  let G := |B₁| + |B₂| + 1
  have hG : 0 < G := by unfold G; positivity
  have hg : ∀ x ∈ X, ∀ y ∈ Y, ∀ p ∈ S, ‖p - U x y‖ ≤ G := by
    intro x hx y hy p hp
    refine (norm_sub_le _ _).trans ?_
    have hp' : ‖p‖ ≤ B₁ := h1 p hp
    have hu : ‖U x y‖ ≤ B₂ := h2 (x,y) ⟨hx,hy⟩
    unfold G
    linarith only [hp',hu,le_abs_self B₁,le_abs_self B₂]
  obtain ⟨a,ha,hr⟩ := ogd_strategy h hne hk hc hor hG hg
  refine ⟨a, ha, fun y hy => ⟨(hr y hy).1, ?_⟩⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => infDist_nonneg)
    ((eventually_gt_atTop 0).mono (hr y hy).2)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-- Theorem 13.4, with continuity and separate affinity of the game. -/
theorem blackwell [CompleteSpace E] (h : IsGame X Y U)
    (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S) :
    Approachable X Y U S ↔ Responsive X Y U S :=
  ⟨h.necessary hne hk.isClosed, fun hr => h.sufficient hne hk hc (h.separable hk hr)⟩

/-- Lemma 13.6, converse. Fix the column and apply Lemma 13.5 to
the compact convex set of differences s - U(x,y). The halfspace
condition makes its support nonnegative in every unit direction. -/
theorem IsGame.responsive_of_separable [CompleteSpace E] (h : IsGame X Y U)
    (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S)
    (hor : Separable X Y U S) : Responsive X Y U S := by
  intro y hy
  let d : A × E → E := fun p => p.2 - U p.1 y
  let C := d '' (X ×ˢ S)
  have hn : C.Nonempty := (h.row.prod hne).image d
  have hf : Set.MapsTo (Prod.fst : A × E → A) (X ×ˢ S) X := fun _ hp => hp.1
  have hd : ContinuousOn d (X ×ˢ S) :=
    continuous_snd.continuousOn.sub ((h.row_continuous hy).comp continuous_fst.continuousOn hf)
  have hck : IsCompact C := (h.row_compact.prod hk).image_of_continuousOn hd
  have hcc : Convex ℝ C := by
    rintro _ ⟨⟨x,s⟩,⟨hx,hs⟩,rfl⟩ _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩ a b ha hb hab
    refine ⟨(a • x + b • z, a • s + b • t),
      ⟨h.row_convex hx hz ha hb hab, hc hs ht ha hb hab⟩, ?_⟩
    change a • s + b • t - U (a • x + b • z) y =
      a • (s - U x y) + b • (t - U z y)
    rw [h.affine_row _ hx _ hz _ hy a b ha hb hab, smul_sub, smul_sub, sub_add_sub_comm]
  obtain ⟨w, hw, he⟩ := (distance_duality hn hck hcc (0 : E)).1
  change inner ℝ w (0 : E) - support C w = infDist (0 : E) C at he
  obtain ⟨x, hx, hr⟩ := hor w hw
  obtain ⟨s, hs, hm⟩ := support_max hne hk w
  have hmem : s - U x y ∈ C := ⟨(x,s),⟨hx,hs⟩,rfl⟩
  have hzero : infDist (0 : E) C ≤ 0 := by
    rw [← he, inner_zero_right]
    refine sub_nonpos.mpr (le_trans ?_ (le_support hck hmem w))
    rw [inner_sub_right]
    exact sub_nonneg.mpr ((hr y hy).trans_eq hm)
  have hz := (hck.isClosed.mem_iff_infDist_zero hn).2 (le_antisymm hzero infDist_nonneg)
  obtain ⟨⟨z,t⟩,⟨hz',ht⟩,heq⟩ := hz
  change t - U z y = 0 at heq
  exact ⟨z,hz',sub_eq_zero.mp heq ▸ ht⟩

/-- Lemma 13.6. Each implication is independent of the characterization theorem. -/
theorem response_iff_separable [CompleteSpace E] (h : IsGame X Y U)
    (hne : S.Nonempty) (hk : IsCompact S) (hc : Convex ℝ S) :
    Responsive X Y U S ↔ Separable X Y U S :=
  ⟨h.separable hk, h.responsive_of_separable hne hk hc⟩

end LeanOCO.Chapter13
