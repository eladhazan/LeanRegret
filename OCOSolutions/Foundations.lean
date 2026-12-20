module

public import LeanOptimization.FirstOrder.Simplex
public import LeanOCO.Chapter01.Experts
public import LeanOCO.Chapter02.Descent
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Exercises on portfolios, expert advice, and offline optimization

The statements use real Hilbert spaces where the argument does not need coordinates.
We take gradients in dual form, using the Fréchet derivative, except in the
projection and optimality identities, where the inner product is explicit.
-/

set_option autoImplicit false

namespace OCOSolutions.Foundations
open Finset LeanOCO.Chapter02
open scoped Topology

noncomputable section

/-! ## 1.1. Two risky assets -/

/-- The two assets differ in which member of each pair has the high return. -/
def grossReturn (first : Bool) (t : ℕ) : ℝ :=
  if t % 2 = 0 then (if first then 2 else 1/4) else (if first then 1/4 else 2)

theorem grossReturn_pos (b : Bool) (t : ℕ) : 0 < grossReturn b t := by
  unfold grossReturn
  split <;> split <;> norm_num

theorem stock_even (b : Bool) (k : ℕ) :
    ∏ t ∈ range (2 * k), grossReturn b t = (1/2 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k + 1 + 1 by omega, prod_range_succ, prod_range_succ,
      ih, pow_succ]
    have e : (2*k) % 2 = 0 := by omega
    cases b <;> simp [grossReturn, e] <;> ring

theorem stock_odd (b : Bool) (k : ℕ) :
    ∏ t ∈ range (2 * k + 1), grossReturn b t ≤ (1/2 : ℝ)^k * 2 := by
  rw [prod_range_succ, stock_even]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold grossReturn
  split <;> split <;> norm_num

theorem equal_weight_wealth (T : ℕ) :
    ∏ t ∈ range T, (grossReturn true t + grossReturn false t) / 2 = (9/8 : ℝ)^T := by
  have h (t : ℕ) : (grossReturn true t + grossReturn false t) / 2 = 9/8 := by
    unfold grossReturn
    split <;> norm_num
  simp_rw [h]
  rw [prod_const, card_range]

/-! ## 2.1. Tangent lines characterize differentiable convex functions. -/

theorem supporting_line_iff {f : ℝ → ℝ} (hd : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔ ∀ x y, f x - f y ≤ (x - y) * deriv f x := by
  constructor
  · intro hc x y
    rcases lt_trichotomy x y with h | h | h
    · have hs := hc.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) h (hd x)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      linarith
    · simp [h]
    · have hs := hc.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) h (hd x)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      linarith
  · intro h
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    let z := a*x + b*y
    change f z ≤ a * f x + b * f y
    have hcancel : a * (z - x) + b * (z - y) = 0 := by
      calc
        _ = (a + b) * z - (a*x + b*y) := by ring
        _ = 0 := by rw [hab, one_mul]; exact sub_self _
    have htot : (a+b) * f z = f z := by rw [hab, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (h z x) ha,
      mul_le_mul_of_nonneg_left (h z y) hb, congrArg (· * deriv f z) hcancel, htot]

/-! ## 2.2. Restrict the Hessian to a chord and integrate the inequalities twice. -/

private theorem oriented_mono {g g' : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (g' t) t)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ g' t) : MonotoneOn g (Set.Icc (0:ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(h t (interior_subset ht)).deriv]
  exact hn t (interior_subset ht)

private theorem lower_chord {φ d dd : ℝ → ℝ} {m : ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ (d t) t)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt d (dd t) t)
    (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, m ≤ dd t) :
    φ 0 + d 0 + m / 2 ≤ φ 1 := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0:ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Set.Icc (0:ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have hmono : MonotoneOn (fun t => d t - m*t) (Set.Icc (0:ℝ) 1) := by
    apply oriented_mono (g' := fun t => dd t - m)
    · intro t ht
      simpa using! (hd t ht).sub ((hasDerivAt_id' t).const_mul m)
    · exact fun t ht => sub_nonneg.mpr (hm t ht)
  have hrem : MonotoneOn (fun t => φ t - d 0 * t - m/2*t^2) (Set.Icc (0:ℝ) 1) := by
    apply oriented_mono (g' := fun t => d t - d 0 - m*t)
    · intro t ht
      convert ((h t ht).sub ((hasDerivAt_id' t).const_mul (d 0))).sub
        (((hasDerivAt_id' t).pow 2).const_mul (m/2)) using 1
      norm_num
      ring
    · intro t ht
      have hstep := hmono h₀ ht ht.1
      dsimp at hstep
      linarith
  have hend := hrem h₀ h₁ zero_le_one
  dsimp at hend
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {f g : E → ℝ} {x y : E} {a b : ℝ}

/-- Uniform Fréchet Hessian bounds yield both quadratic models without a continuity
assumption on the second derivative. -/
theorem hessian_models (hK : Convex ℝ K) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f))
    (hb : ∀ w ∈ K, ∀ v : E, a * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ f) w v v ∧
      fderiv ℝ (fderiv ℝ f) w v v ≤ b * ‖v‖^2)
    (hx : x ∈ K) (hy : y ∈ K) :
    f x + fderiv ℝ f x (y-x) + a / 2 * ‖y-x‖^2 ≤ f y ∧
    f y ≤ f x + fderiv ℝ f x (y-x) + b / 2 * ‖y-x‖^2 := by
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let d (t : ℝ) := fderiv ℝ f (L t) (y-x)
  let dd (t : ℝ) := fderiv ℝ (fderiv ℝ f) (L t) (y-x) (y-x)
  have hL (t : ℝ) : HasDerivAt L (y-x) t := AffineMap.hasDerivAt_lineMap
  have h₁ (t : ℝ) : HasDerivAt (f ∘ L) (d t) t :=
    (hf (L t)).hasFDerivAt.comp_hasDerivAt t (hL t)
  have h₂ (t : ℝ) : HasDerivAt d (dd t) t := by
    have h' := (hd (L t)).hasFDerivAt.comp_hasDerivAt t (hL t)
    simpa [d, dd] using h'.clm_apply (hasDerivAt_const t (y-x))
  have lb := lower_chord (fun t _ => h₁ t) (fun t _ => h₂ t)
    (fun t ht => (hb (L t) (hK.lineMap_mem hx hy ht) (y-x)).1)
  have ub := lower_chord (fun t _ => (h₁ t).neg) (fun t _ => (h₂ t).neg)
    (fun t ht => neg_le_neg (hb (L t) (hK.lineMap_mem hx hy ht) (y-x)).2)
  simp [d, L] at lb ub
  rw [map_sub]
  constructor <;> linarith

/-! ## 2.3. Addition rules -/

theorem add_convex (hf : ConvexOn ℝ K f) (hg : ConvexOn ℝ K g) :
    ConvexOn ℝ K (f + g) := hf.add hg

theorem add_strong (hf : StrongConvexOn K a f) (hg : StrongConvexOn K b g) :
    StrongConvexOn K (a+b) (f+g) := by
  unfold StrongConvexOn at *
  rw [show (fun r : ℝ => (a+b)/2 * r^2) = (fun r : ℝ => a/2 * r^2) +
    (fun r : ℝ => b/2 * r^2) by ext; simp; ring]
  exact hf.add hg

def SmoothModel (K : Set E) (f : E → ℝ) (β : ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x ∈ K, ∀ y ∈ K,
    f y ≤ f x + fderiv ℝ f x (y-x) + β/2 * ‖y-x‖^2

theorem add_smooth (hf : SmoothModel K f a) (hg : SmoothModel K g b) :
    SmoothModel K (f+g) (a+b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro x hx y hy
  rw [fderiv_add (hf.1 x) (hg.1 x)]
  simp only [Pi.add_apply, add_apply]
  linarith only [hf.2 x hx y hy, hg.2 x hx y hy]

/-! ## 2.4. A compact Chebyshev set is convex. -/

/-- Without convexity even the two-point set in ℝ has a tie. -/
theorem projection_tie :
    IsProjection ({-1, 1} : Set ℝ) 0 (-1) ∧ IsProjection ({-1, 1} : Set ℝ) 0 1 ∧
    (-1:ℝ) ≠ 1 := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩, by norm_num⟩ <;>
    intro z hz <;> rcases (show z = -1 ∨ z = 1 from hz) with rfl | rfl <;> norm_num

omit [InnerProductSpace ℝ E] in
private theorem continuous_nearest (hK : IsCompact K)
    (hu : ∀ z, ∃! w, IsProjection K z w) :
    ∃ P : E → E, Continuous P ∧ ∀ z, IsProjection K z (P z) := by
  choose P hmem huniq using hu
  let p : E → K := fun z => ⟨P z, (hmem z).mem⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hp : Continuous p := by
    apply continuous_of_isClosed_graph
    have hgraph : Function.graph p =
        ⋂ y : K, {u : E × K | ‖u.1 - (u.2 : E)‖ ≤ ‖u.1 - (y : E)‖} := by
      ext ⟨z,u⟩
      simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro rfl y
        exact (hmem z).minimizes _ y.property
      · intro h
        apply Subtype.ext
        exact (huniq z u ⟨u.property, fun w hw => h ⟨w,hw⟩⟩).symm
    rw [hgraph]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  exact ⟨P,continuous_subtype_val.comp hp,hmem⟩

private def envelope (ε : ℝ) (s w : E) : ℝ :=
  2 * inner ℝ s w - ‖w‖^2 + ε * ‖s‖^2

private theorem envelope_stationary {q : E → E} {ε R : ℝ} {z : E}
    (hq : Continuous q) (hz : ‖z‖ < R)
    (hsup : ∀ s w, envelope ε s (q w) ≤ envelope ε s (q s))
    (hmin : ∀ s, ‖s‖ ≤ R → envelope ε z (q z) ≤ envelope ε s (q s)) :
    q z + ε • z = 0 := by
  let v := q z + ε • z
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : ℝ → E := fun t => z - t • v
  let d : ℝ → ℝ := fun t => 2 * inner ℝ v (q (u t) + ε • z) - ε * t * ‖v‖^2
  have hu : Continuous u := by unfold u; fun_prop
  have hd : Continuous d := by unfold d; fun_prop
  have hd0 : 0 < d 0 := by
    simp only [d, u, zero_smul, sub_zero, mul_zero, zero_mul]
    change 0 < 2 * inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ‖u t‖ < R :=
    hu.norm.continuousAt.eventually_lt continuousAt_const (by simpa [u] using hz)
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < d t :=
    continuousAt_const.eventually_lt hd.continuousAt hd0
  obtain ⟨t,⟨htR,htd⟩,ht⟩ :=
    (((hnear.and hpos).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have step : envelope ε (u t) (q (u t)) = envelope ε z (q (u t)) - t * d t := by
    unfold d
    generalize q (u t) = w
    unfold envelope u
    rw [inner_sub_left, real_inner_smul_left, norm_sub_sq_real, real_inner_smul_right,
      norm_smul_of_nonneg ht.le, inner_add_right v w (ε • z), real_inner_smul_right v z ε,
      real_inner_comm z v]
    ring
  linarith only [step, mul_pos ht htd, hsup z (u t), hmin _ htR.le]

/-- For the converse we minimize the regularized support envelope on a ball
large enough that its optimizer is interior. No differentiability of the
projection map is assumed. -/
theorem convex_of_unique_nearest [ProperSpace E] (hK : IsCompact K)
    (hu : ∀ z, ∃! w, IsProjection K z w) : Convex ℝ K := by
  obtain ⟨P,hP,hproj⟩ := continuous_nearest hK hu
  intro x hx y hy a b ha hb hab
  let p := a • x + b • y
  change p ∈ K
  by_contra out
  let d := ‖p - P p‖
  have dpos : 0 < d := norm_pos_iff.mpr <| sub_ne_zero.mpr (by
    intro h
    exact out (h.symm ▸ (hproj p).mem))
  let C := a * ‖x-p‖^2 + b * ‖y-p‖^2
  have hC : 0 ≤ C := by unfold C; positivity
  let R := (C+1)/d
  have hR : 0 < R := by unfold R; positivity
  let ε := d/R
  have he : 0 < ε := div_pos dpos hR
  have hscale : ε * R = d := div_mul_cancel₀ _ hR.ne'
  have hbig : ε * R^2 = C+1 := by
    rw [sq, ← mul_assoc, hscale]
    exact mul_div_cancel₀ _ dpos.ne'
  let q : E → E := fun s => P (p+s) - p
  have hq : Continuous q := by unfold q; fun_prop
  have hbound (s w : E) (hw : w ∈ K) : envelope ε s (w-p) ≤ envelope ε s (q s) := by
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((hproj (p+s)).minimizes w hw)
    rw [show p+s-P (p+s) = s-q s by unfold q; abel, show p+s-w = s-(w-p) by abel,
      norm_sub_sq_real s (q s), norm_sub_sq_real s (w-p)] at h
    unfold envelope
    linarith only [h]
  have hlo (s : E) : ε * ‖s‖^2 - C ≤ envelope ε s (q s) := by
    have h₁ := mul_le_mul_of_nonneg_left (hbound s x hx) ha
    have h₂ := mul_le_mul_of_nonneg_left (hbound s y hy) hb
    have h₃ : a * inner ℝ s (x-p) + b * inner ℝ s (y-p) = 0 := by
      rw [inner_sub_right, inner_sub_right]
      have hp : inner ℝ s p = a * inner ℝ s x + b * inner ℝ s y := by
        unfold p; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith only [hp, congrArg (· * inner ℝ s p) hab]
    unfold C
    unfold envelope at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃,congrArg (· * (2 * inner ℝ s (q s) - ‖q s‖^2)) hab]
  have hc : Continuous (fun s => envelope ε s (q s)) := by unfold envelope; fun_prop
  obtain ⟨z,_,hm⟩ := (isCompact_closedBall (0:E) R).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self hR.le⟩ hc.continuousOn
  have hmin (s : E) (hs : ‖s‖ ≤ R) : envelope ε z (q z) ≤ envelope ε s (q s) :=
    isMinOn_iff.mp hm s (by simpa [Metric.mem_closedBall] using hs)
  have hz : ‖z‖ < R := by
    have hk := hmin 0 (by simpa using hR.le)
    have h0 : envelope ε 0 (q 0) ≤ 0 := by simp [envelope]
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hn 2) he.le
    linarith only [this, hbig, hk, h0, hlo z]
  have hstat := envelope_stationary hq hz (fun s w => hbound s _ (hproj (p+w)).mem) hmin
  have hdist : d ≤ ‖q z‖ := by
    unfold q
    rw [norm_sub_rev]
    exact (hproj p).minimizes _ (hproj (p+z)).mem
  rw [eq_neg_of_add_eq_zero_left hstat, norm_neg, norm_smul_of_nonneg he.le] at hdist
  exact (not_le.mpr (mul_lt_mul_of_pos_left hz he)) (hscale.trans_le hdist)

theorem nearest_iff_convex [ProperSpace E] (hK : IsCompact K) (hn : K.Nonempty) :
    (∀ z, ∃! w, IsProjection K z w) ↔ Convex ℝ K :=
  ⟨convex_of_unique_nearest hK, fun h => existsUnique_projection hn hK.isClosed h⟩

/-! ## 2.5. Threshold algorithm on a simplex

Sort once in descending order, group equal coordinates and scan the prefix sums.
Each cutoff below is the ratio computed at the end of one group. The use of
sets in the specification makes the argument independent of the sorting routine.
-/
section Simplex
variable {ι : Type*} [Fintype ι]

def upperGroup (u : ι → ℝ) (i : ι) := univ.filter (fun j => u i ≤ u j)

def cutoff (u : ι → ℝ) (i : ι) : ℝ :=
  ((∑ j ∈ upperGroup u i, u j) - 1) / (upperGroup u i).card

def thresholded (u : ι → ℝ) (θ : ℝ) := LeanOptimization.Simplex.threshold u θ

theorem simplex_mass (u : ι → ℝ) (i : ι) (hi : ∀ j, cutoff u j ≤ cutoff u i) :
    ∑ j, thresholded u (cutoff u i) j = 1 := by
  let θ := cutoff u i
  have hp (j : ι) : 0 < ((upperGroup u j).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (show (upperGroup u j).Nonempty by
      exact ⟨j, by simp [upperGroup]⟩))
  have hmass : (∑ j ∈ upperGroup u i, (u j - θ)) = 1 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold θ cutoff
    rw [mul_div_cancel₀ _ (hp i).ne']
    ring
  have hlow : 1 ≤ ∑ j, thresholded u θ j :=
    hmass.symm.le.trans (LeanOptimization.Simplex.partial_mass_le u θ (upperGroup u i))
  refine le_antisymm ?_ hlow
  have hne : (univ.filter (fun j => θ < u j)).Nonempty := by
    by_contra h
    have hn (j : ι) : u j ≤ θ :=
      le_of_not_gt (fun hj => h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
    have hz (j : ι) : thresholded u θ j = 0 :=
      max_eq_right (sub_nonpos.mpr (hn _))
    norm_num [hz] at hlow
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ u hne
  have hact : θ < u j := (mem_filter.mp hj).2
  change (∑ k, thresholded u θ k) ≤ 1
  have hsum : ∑ k, thresholded u θ k = ∑ k ∈ upperGroup u j, (u k - θ) :=
    LeanOptimization.Simplex.mass_eq (upperGroup u j)
      (fun _ hk => hact.le.trans (mem_filter.mp hk).2)
      (fun k hk => le_of_not_gt fun h =>
        hk (mem_filter.mpr ⟨mem_univ _, hmin k (mem_filter.mpr ⟨mem_univ _, h⟩)⟩))
  rw [hsum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hc : (∑ k ∈ upperGroup u j, u k) - 1 ≤ θ * (upperGroup u j).card :=
    (div_le_iff₀ (hp j)).mp (hi j)
  linarith only [hc]

/-- The output has unit mass and minimizes squared Euclidean distance.
The stronger inequality also proves uniqueness. -/
theorem simplex_projection [Nonempty ι] (u : ι → ℝ) :
    ∃ i, (∀ j, cutoff u j ≤ cutoff u i) ∧
      let p := thresholded u (cutoff u i)
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) → ∑ j, v j = 1 →
        (∑ j, (u j - p j)^2) + (∑ j, (v j - p j)^2) ≤ ∑ j, (u j - v j)^2 := by
  obtain ⟨i,_,him⟩ := exists_max_image univ (cutoff u) univ_nonempty
  have hi (j : ι) := him j (mem_univ _)
  let θ := cutoff u i
  let p := thresholded u θ
  have hmass : ∑ j, p j = 1 := simplex_mass u i hi
  exact ⟨i, hi, fun _ => le_max_right _ _, hmass,
    fun _ hv hm => LeanOptimization.Simplex.pythagorean hmass hv hm⟩
end Simplex

/-! ## 2.6. Complete the square before minimizing. -/
theorem projected_step_iff (K : Set E) (x z g : E) {η : ℝ} (hη : 0 < η) :
    IsMinOn (fun w => inner ℝ g (w-x) + ‖w-x‖^2 / (2*η)) K z ↔
    IsMinOn (fun w => ‖w - (x - η • g)‖^2) K z := by
  have h (w : E) : ‖w - (x - η • g)‖^2 =
      2*η * (inner ℝ g (w-x) + ‖w-x‖^2 / (2*η)) + η^2 * ‖g‖^2 := by
    rw [show w - (x - η • g) = η • g + (w-x) by abel, norm_add_sq_real,
      real_inner_smul_left, norm_smul_of_nonneg hη.le, mul_add, mul_div_cancel₀ _
        (show 2 * η ≠ 0 by positivity)]
    ring
  simp only [isMinOn_iff, h, add_le_add_iff_right, mul_le_mul_iff_right₀
    (show 0 < 2 * η by positivity)]

/-! ## 2.7. First-order optimality, including the boundary. -/
theorem optimality_iff [CompleteSpace E] {v : E} (hf : ConvexOn ℝ K f)
    (hx : x ∈ K) (hv : HasGradientAt f v x) :
    IsMinOn f K x ↔ ∀ y ∈ K, 0 ≤ inner ℝ v (y-x) := by
  constructor
  · exact fun hm _ hy => first_order_optimality hf.1 hx hm hv hy
  · intro h
    apply isMinOn_iff.mpr
    intro y hy
    let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
    have hL : HasDerivAt L (y-x) 0 := AffineMap.hasDerivAt_lineMap
    have hd : HasDerivAt (f ∘ L) (inner ℝ v (y-x)) 0 := by
      apply HasFDerivAt.comp_hasDerivAt (l' := (InnerProductSpace.toDual ℝ E) v)
      · simpa [L] using hv.hasFDerivAt
      · exact hL
    have hs := (hf.comp_affineMap L).le_slope_of_hasDerivAt
      (show (0:ℝ) ∈ L ⁻¹' K by simpa [L] using hx)
      (show (1:ℝ) ∈ L ⁻¹' K by simpa [L] using hy) zero_lt_one hd
    simpa [slope_def_field, L] using (h y hy).trans hs

/-! ## 2.8. Accelerating a smooth objective by warm starts -/
section Accelerate

/-- The accelerated method is a black box, as in Exercise 2.8. In particular
the contraction controls the original objective gap of its input. -/
def AcceleratedOracle (K : Set E) (C : ℝ)
    (A : (E → ℝ) → (E → E) → E → ℝ → ℝ → ℕ → E) : Prop :=
  ∀ (F : E → ℝ) (G : E → E) (z : E) (μ L : ℝ) (m : ℕ),
    0 < μ → μ ≤ L → LowerModelOn K F G μ → UpperModelOn K F G L → z ∈ K →
    A F G z μ L m ∈ K ∧ ∃ w ∈ K, IsMinOn F K w ∧
      F (A F G z μ L m) - F w ≤
        C * Real.exp (-(m:ℝ) * Real.sqrt (μ/L)) * (F z - F w)

/-- Use a whole-number constant larger than twice the necessary logarithm. -/
private theorem stage_factor {β C : ℝ} {k : ℕ}
    (hb : 0 < β) (hC : 1 ≤ C) (hk : 2 * Real.log (8*C) ≤ k) (j : ℕ) :
    let μ := β / ((2:ℝ)^j)^2
    C * Real.exp (-((k * 2^j : ℕ):ℝ) * Real.sqrt (μ/(β+μ))) ≤ 1/8 := by
  let r := (2:ℝ)^j
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hrp : 0 < r := by linarith
  have hCp : 0 < C := by linarith
  let μ := β / r^2
  have hm : 0 < μ := by unfold μ; positivity
  have hsq : 1/(2*r) ≤ Real.sqrt (μ/(β+μ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    unfold μ
    field_simp
    nlinarith
  have htime : Real.log (8*C) ≤ ((k * 2^j : ℕ):ℝ) * Real.sqrt (μ/(β+μ)) := by
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq (show 0 ≤ (k:ℝ)*r by positivity))
    rw [show (k:ℝ)*r*(1/(2*r)) = (k:ℝ)/2 by field_simp]
    linarith
  change C * Real.exp (-_ * Real.sqrt (μ/(β+μ))) ≤ _
  rw [neg_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htime)) hCp.le) ?_
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  exact le_of_eq (by field_simp)

def warmStart (A : (E → ℝ) → (E → E) → E → ℝ → ℝ → ℕ → E)
    (proj : E → E) (F : E → ℝ) (G : E → E) (z : E) (β : ℝ) (k : ℕ) : ℕ → E
  | 0 => proj (z - (1/β) • G z)
  | j+1 =>
    let w := warmStart A proj F G z β k j
    let μ := β / ((2:ℝ)^(j+1))^2
    A (ridgeObjective F w μ) (ridgeGradient G w μ) w μ (β+μ) (k * 2^(j+1))

variable {A : (E → ℝ) → (E → E) → E → ℝ → ℝ → ℕ → E}
  {G proj : E → E} {u z : E} {C D β : ℝ} {k : ℕ}

theorem warm_start_bound (hA : AcceleratedOracle K C A) (hC : 1 ≤ C)
    (hk : 2 * Real.log (8*C) ≤ k)
    (hp : ∀ y, IsProjection K y (proj y)) (hK : Convex ℝ K) (hb : 0 < β)
    (hl : LowerModelOn K f G 0) (hs : UpperModelOn K f G β)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hz : z ∈ K) (hu : u ∈ K) (j : ℕ) :
    warmStart A proj f G z β k j ∈ K ∧
    f (warmStart A proj f G z β k j) - f u ≤ β / ((2:ℝ)^j)^2 * D^2 := by
  induction j with
  | zero =>
    rw [warmStart]
    have h := hp (z - (1/β) • G z)
    refine ⟨h.mem, ?_⟩
    simp only [pow_zero, one_pow, div_one]
    have hd' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd u hu z hz) 2) hb.le
    linarith only [h.model_bound hK hb hu, hl z hz u hu, hs z hz _ h.mem, hd',
      mul_nonneg hb.le (sq_nonneg ‖proj (z - (1/β) • G z) - u‖),
      mul_nonneg hb.le (sq_nonneg D)]
  | succ j ih =>
    let w := warmStart A proj f G z β k j
    let μ := β / ((2:ℝ)^(j+1))^2
    let m := k * 2^(j+1)
    let F := ridgeObjective f w μ
    let y := A F (ridgeGradient G w μ) w μ (β+μ) m
    have hm : 0 < μ := by unfold μ; positivity
    obtain ⟨hy,v,_,hmin,hgap⟩ := hA F (ridgeGradient G w μ) w μ (β+μ) m
      hm (by linarith) (hl.ridge w μ) (hs.ridge w μ) ih.1
    have h₁ : F y - F v ≤ (1/8) * (F w - F v) :=
      hgap.trans (mul_le_mul_of_nonneg_right (stage_factor hb hC hk (j+1))
        (sub_nonneg.mpr (hmin ih.1)))
    have h₂ : F v ≤ f u + μ/2 * D^2 := by
      refine (hmin hu).trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hd u hu w ih.1) 2) (by positivity)
    have h₃ : f y ≤ F y := le_add_of_nonneg_right (by positivity)
    have h₄ : F w = f w := by simp [F, ridgeObjective]
    have h₅ : f w - f u ≤ 4 * μ * D^2 := by
      refine ih.2.trans_eq ?_
      unfold μ
      rw [pow_succ]
      field_simp
      ring
    rw [warmStart]
    refine ⟨hy, ?_⟩
    change f y - f u ≤ μ * D^2
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_nonneg hm.le (sq_nonneg D)]

def stageCost (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => stageCost k j + k * 2^(j+1)

/-- Spend one gradient step followed by all stages that fit in the budget.
The prefactor depends only on the fixed oracle constant, with no loss of log T. -/
theorem acceleration_budget (hA : AcceleratedOracle K C A) (hC : 1 ≤ C)
    (hk : 2 * Real.log (8*C) ≤ k) (hkp : 0 < k)
    (hp : ∀ y, IsProjection K y (proj y)) (hK : Convex ℝ K) (hb : 0 < β)
    (hl : LowerModelOn K f G 0) (hs : UpperModelOn K f G β)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hz : z ∈ K) (hu : u ∈ K)
    (T : ℕ) (ht : 0 < T) :
    ∃ j, stageCost k j ≤ T ∧ T < stageCost k (j+1) ∧ warmStart A proj f G z β k j ∈ K ∧
      f (warmStart A proj f G z β k j) - f u ≤
        (4 * (k:ℝ))^2 * β * D^2 / (T:ℝ)^2 := by
  have hc (j : ℕ) : j+1 ≤ stageCost k j ∧ stageCost k j ≤ 2*k*2^j := by
    induction j with
    | zero => simp [stageCost]; omega
    | succ j ih =>
      rw [stageCost]
      have hn : 0 < k * 2^(j+1) := by positivity
      constructor
      · omega
      · refine (Nat.add_le_add_right ih.2 _).trans ?_
        exact le_of_eq (by ring)
  let j := Nat.findGreatest (fun i => stageCost k i ≤ T) T
  have hj : stageCost k j ≤ T := Nat.findGreatest_spec
    (P := fun i => stageCost k i ≤ T) (Nat.zero_le _) (show stageCost k 0 ≤ T by rw [stageCost]; omega)
  have hnext : T < stageCost k (j+1) := by
    apply lt_of_not_ge
    intro h
    have := Nat.le_findGreatest (P := fun i => stageCost k i ≤ T)
      (show j+1 ≤ T by have := (hc (j+1)).1; omega) h
    exact Nat.not_succ_le_self j this
  obtain ⟨hw,he⟩ := warm_start_bound hA hC hk hp hK hb hl hs hd hz hu j
  refine ⟨j,hj,hnext,hw,he.trans ?_⟩
  have hcost : (T:ℝ) ≤ 4 * k * (2:ℝ)^j := by
    exact_mod_cast (show T ≤ 4*k*2^j by
      exact ((hnext.le.trans (hc (j+1)).2)).trans_eq (by ring))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcost 2)
    (by positivity)).trans_eq ?_
  field_simp

/-- The fixed constant k can be chosen before the requested budget is known. -/
theorem stage_constant_exists (C : ℝ) :
    ∃ k : ℕ, 0 < k ∧ 2 * Real.log (8*C) ≤ (k:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2 * Real.log (8*C))
  exact ⟨n+1, Nat.succ_pos _, hn.trans (by exact_mod_cast Nat.le_succ n)⟩

end Accelerate

/-! ## 1.2. A sharp upper bound for multiplicative weights

In the finite-action setting expected loss is the sum of conditional averages.
We use the full-information fixed-table semantics of LeanRegret's Chapter 1.
Our proof of the finite Hoeffding inequality uses the same chord lemma as 2.2.
-/

section Experts
open LeanOCO.Chapter01 LeanOCO.Chapter05 Real
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A finite log-Laplace bound. The radius B is half the range. -/
theorem finite_hoeffding {x p : ι → ℝ} (hp : InSimplex p) (hpos : ∀ i, 0 < p i)
    {c B : ℝ} (hb : ∀ i, (x i - c)^2 ≤ B^2) :
    log (∑ i, p i * exp (x i)) ≤ (∑ i, p i * x i) + B^2 / 2 := by
  let w (i : ι) (t : ℝ) := p i * exp (t * x i)
  let S (t : ℝ) := ∑ i, w i t
  let M (t : ℝ) := ∑ i, w i t * x i
  let V (t : ℝ) := ∑ i, w i t * x i * x i
  have hpos' (i : ι) (t : ℝ) : 0 < w i t := mul_pos (hpos i) (exp_pos _)
  have hs (t : ℝ) : 0 < S t := weight_sum_pos (fun i => hpos' i t)
  have hw (i : ι) (t : ℝ) : HasDerivAt (w i) (w i t * x i) t := by
    simpa [w, mul_assoc] using! (((hasDerivAt_id' t).mul_const (x i)).exp.const_mul (p i))
  have hs' (t : ℝ) : HasDerivAt S (M t) t :=
    HasDerivAt.fun_sum (fun i _ => hw i t)
  have hm' (t : ℝ) : HasDerivAt M (V t) t :=
    HasDerivAt.fun_sum (A := fun i t => w i t * x i) (fun i _ => (hw i t).mul_const _)
  have hvar (t : ℝ) : (V t * S t - M t * M t) / S t ^ 2 ≤ B^2 := by
    have hsum : V t - 2*c * M t + c^2 * S t ≤ B^2 * S t := by
      unfold V M S
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by
        linarith only [mul_le_mul_of_nonneg_left (hb i) (hpos' i t).le]
    rw [div_le_iff₀ (pow_pos (hs t) 2)]
    linarith only [mul_le_mul_of_nonneg_right hsum (hs t).le, sq_nonneg (M t - c * S t)]
  have hh := lower_chord (fun t _ => ((hs' t).log (hs t).ne').neg)
    (fun t _ => ((hm' t).fun_div (hs' t) (hs t).ne').neg)
    (fun t _ => neg_le_neg (hvar t))
  simp [M,S,w,hp.2] at hh
  linarith only [hh]

private theorem hedge_step {p g : ι → ℝ} (hp : InSimplex p) (hpos : ∀ i, 0 < p i)
    {η G : ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ G) (j : ι) :
    η * ((∑ i, p i * g i) - g j) - log (expUpdate η p g j) ≤
      -log (p j) + (η * G)^2 / 8 := by
  have hb (i : ι) : (-η * g i - (-η * G/2))^2 ≤ (η * G/2)^2 := by
    linarith only [mul_nonneg (sq_nonneg η)
      (mul_nonneg (hg i).1 (sub_nonneg.mpr (hg i).2))]
  have hh := finite_hoeffding (x := fun i => -η * g i) hp hpos hb
  have he : (∑ i, p i * (-η * g i)) = -η * ∑ i, p i * g i := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [he] at hh
  unfold expUpdate LeanOCO.Chapter05.normalize
  rw [Real.log_div (multUpdate_pos η g hpos j).ne'
    (weight_sum_pos (multUpdate_pos η g hpos)).ne']
  unfold multUpdate
  rw [Real.log_mul (hpos j).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [hh]

variable {T : ℕ} {G η : ℝ} {ℓ : ℕ → ι → ℝ}

/-- Expected regret against any fixed expert, using the finite sampling law. -/
def regret (p ℓ : ℕ → ι → ℝ) (T : ℕ) (j : ι) :=
  sampledLoss p ℓ T - ∑ t ∈ range T, ℓ t j

omit [Nonempty ι] in
theorem regret_sum (p ℓ : ℕ → ι → ℝ) (hp : ∀ t, InSimplex (p t)) (T : ℕ) (j : ι) :
    regret p ℓ T j = ∑ t ∈ range T, ((∑ i, p t i * ℓ t i) - ℓ t j) := by
  rw [regret, sampledLoss_eq hp, sum_sub_distrib]

theorem sharp_hedge (hg : ∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ G) (η : ℝ) (j : ι) :
    η * regret (egPlay η ℓ) ℓ T j ≤
      log (Fintype.card ι) + T * (η*G)^2 / 8 := by
  have h := sum_potential (p := egPlay η ℓ) (T := T)
    (loss := fun t => η * ((∑ i, egPlay η ℓ t i * ℓ t i) - ℓ t j))
    (charge := fun _ => (η*G)^2 / 8) j (egPlay_initial η ℓ j)
    (fun t ht => by
      rw [egPlay_next]
      exact hedge_step (egPlay_mem η ℓ t) (normalize_pos (egWeights_pos η ℓ t)) (hg t ht) j)
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  rw [regret_sum _ _ (egPlay_mem η ℓ)]
  linarith only [h, log_nonpos_of_simplex (egPlay_mem η ℓ T) j]


omit [Nonempty ι] in
theorem singleton_regret {p ℓ : ℕ → ι → ℝ} (hp : ∀ t, InSimplex (p t))
    (hn : Fintype.card ι ≤ 1) (T : ℕ) (j : ι) : regret p ℓ T j = 0 := by
  rw [regret_sum _ _ hp]
  apply sum_eq_zero
  intro t _
  have h : ℓ t = fun _ => ℓ t j :=
    funext fun i => congrArg (ℓ t) (Fintype.card_le_one_iff.mp hn i j)
  rw [h]
  simp [← sum_mul, (hp t).2]

def scale (N T : ℕ) : ℝ := Real.sqrt (T * Real.log N / 2)
def stepRate (N T : ℕ) : ℝ := 4 * scale N T / T

private theorem rate_eq {N : ℕ} (hn : 1 < N) (ht : 0 < T) :
    0 < stepRate N T ∧
    stepRate N T * scale N T = 2 * log N ∧
    (T:ℝ) * stepRate N T = 4 * scale N T := by
  have hlog : 0 < log N := log_pos (by exact_mod_cast hn)
  have hs : 0 < scale N T := by unfold scale; positivity
  have htp : 0 < (T:ℝ) := by exact_mod_cast ht
  unfold stepRate
  refine ⟨by positivity, ?_, mul_div_cancel₀ _ htp.ne'⟩
  have hs2 : (scale N T)^2 = T * log N / 2 := sq_sqrt (by positivity)
  field_simp
  linarith

/-- The algorithm knows G and the planned horizon T. An adversary may stop early. -/
theorem known_scale_hedge {s : ℕ} (hg : ∀ t < s, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ G)
    (hG : 0 < G) (hs : s ≤ T) (j : ι) :
    regret (egPlay (stepRate (Fintype.card ι) T / G) ℓ) ℓ s j ≤
      G * scale (Fintype.card ι) T := by
  by_cases hn : Fintype.card ι ≤ 1
  · rw [singleton_regret (egPlay_mem _ _) hn]
    unfold scale
    positivity
  by_cases ht : T = 0
  · have : s = 0 := by omega
    simp [regret_sum _ _ (egPlay_mem _ _), this, ht, scale]
  let δ := stepRate (Fintype.card ι) T
  obtain ⟨hδ,h₁,h₂⟩ := rate_eq (not_le.mp hn) (Nat.pos_of_ne_zero ht)
  have hh := sharp_hedge hg (δ/G) j
  rw [div_mul_cancel₀ _ hG.ne'] at hh
  apply le_of_mul_le_mul_left _ (div_pos hδ hG)
  refine hh.trans ?_
  have ht' : (s:ℝ) * δ^2 ≤ T * δ^2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  rw [← mul_assoc, div_mul_cancel₀ _ hG.ne']
  change δ * _ = _ at h₁
  change (T:ℝ) * δ = _ at h₂
  linarith only [ht', h₁, congrArg (· * δ) h₂]

/-! ## 1.3. Signed losses by affine transformation -/
def shifted (ℓ : ℕ → ι → ℝ) (t : ℕ) (i : ι) := (1 + ℓ t i)/2

def signedPlay (T : ℕ) (ℓ : ℕ → ι → ℝ) :=
  egPlay (stepRate (Fintype.card ι) T) (shifted ℓ)

theorem signed_hedge {s : ℕ} (hg : ∀ t < s, ∀ i, -1 ≤ ℓ t i ∧ ℓ t i ≤ 1)
    (hs : s ≤ T) (j : ι) :
    regret (signedPlay T ℓ) ℓ s j ≤ 2 * scale (Fintype.card ι) T := by
  have hg' (t : ℕ) (ht : t < s) (i : ι) : 0 ≤ shifted ℓ t i ∧ shifted ℓ t i ≤ 1 := by
    unfold shifted
    constructor <;> linarith only [(hg t ht i).1, (hg t ht i).2]
  have hh := known_scale_hedge hg' zero_lt_one hs j
  rw [div_one, one_mul] at hh
  let p := signedPlay T ℓ
  have hp (t : ℕ) : InSimplex (p t) := egPlay_mem _ _ _
  have he : regret p ℓ s j = 2 * regret p (shifted ℓ) s j := by
    rw [regret_sum _ _ hp, regret_sum _ _ hp, mul_sum]
    apply sum_congr rfl
    intro t _
    unfold shifted
    simp only [← mul_div_assoc, ← sum_div, mul_add, mul_one, sum_add_distrib, (hp t).2]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)


/-! ## 1.2(b). Scale discovery

The state before a round consists of the current range B and a distribution p.
Before any positive loss we keep B = 0. On a surprise, restart uniformly and
at least double the range. The analysis charges this directly to the increment
of a single potential, with no conversion to a partition of time.
-/
def peak (g : ι → ℝ) : ℝ :=
  g (exists_max_image univ g univ_nonempty).choose

private theorem le_peak (g : ι → ℝ) (i : ι) : g i ≤ peak g :=
  (exists_max_image univ g univ_nonempty).choose_spec.2 i (mem_univ _)

def scaleState (δ : ℝ) (ℓ : ℕ → ι → ℝ) : ℕ → ℝ × (ι → ℝ)
  | 0 => (0, fun _ => 1 / Fintype.card ι)
  | t+1 =>
    let s := scaleState δ ℓ t
    if 0 < s.1 ∧ peak (ℓ t) ≤ s.1 then (s.1, expUpdate (δ/s.1) s.2 (ℓ t))
    else (max (2*s.1) (peak (ℓ t)), fun _ => 1 / Fintype.card ι)

def scalePlay (δ : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) := (scaleState δ ℓ t).2

private theorem uniform_good :
    InSimplex (fun _ : ι => (1:ℝ) / Fintype.card ι) ∧
    ∀ _ : ι, 0 < (1:ℝ) / Fintype.card ι := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨⟨fun _ => by positivity, by simp [nsmul_eq_mul,hN.ne']⟩, fun _ => by positivity⟩

theorem scalePlay_mem (δ : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    InSimplex (scalePlay δ ℓ t) ∧ ∀ i, 0 < scalePlay δ ℓ t i := by
  unfold scalePlay
  induction t with
  | zero => rw [scaleState]; exact uniform_good
  | succ t ih =>
    rw [scaleState]
    split
    · exact ⟨normalize_mem (multUpdate_pos _ _ ih.2),
        normalize_pos (multUpdate_pos _ _ ih.2)⟩
    · exact uniform_good

private theorem scaleState_bound (δ : ℝ) (hG : 0 < G)
    (hg : ∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ G) :
    0 ≤ (scaleState δ ℓ T).1 ∧ (scaleState δ ℓ T).1 ≤ 2*G := by
  induction T with
  | zero => rw [scaleState]; exact ⟨le_rfl,by dsimp; positivity⟩
  | succ t ih =>
    have h₀ := ih fun u hu => hg u (by omega)
    have h₁ : peak (ℓ t) ≤ G := (hg t (by omega) _).2
    rw [scaleState]
    split
    · exact h₀
    · next h =>
      have hB : (scaleState δ ℓ t).1 ≤ G := by
        by_contra! hh
        exact h ⟨hG.trans hh,h₁.trans hh.le⟩
      exact ⟨le_max_of_le_left (by linarith only [h₀.1]), max_le
        (by linarith only [hB]) (by linarith only [hG,h₁])⟩

private def budget (N : ℕ) (δ : ℝ) (t : ℕ) :=
  2 * (δ + log N) + t * δ^2 / 8

private theorem scale_invariant {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ t < T, ∀ i, 0 ≤ ℓ t i) (j : ι) :
    δ * regret (scalePlay δ ℓ) ℓ T j -
        (scaleState δ ℓ T).1 * log (scalePlay δ ℓ T j)
      ≤ (scaleState δ ℓ T).1 * budget (Fintype.card ι) δ T := by
  rw [regret_sum _ _ (fun t => (scalePlay_mem δ ℓ t).1)]
  induction T with
  | zero => simp [scalePlay,scaleState]
  | succ t ih =>
    specialize ih (fun u hu => hg u (by omega))
    let B := (scaleState δ ℓ t).1
    let p := scalePlay δ ℓ t
    let R := ∑ u ∈ range t, ((∑ i, scalePlay δ ℓ u i * ℓ u i) - ℓ u j)
    let r := (∑ i, p i * ℓ t i) - ℓ t j
    let N := Fintype.card ι
    have hp : InSimplex p ∧ ∀ i, 0 < p i := scalePlay_mem δ ℓ t
    change δ * R - B * log (p j) ≤ B * budget N δ t at ih
    rw [sum_range_succ]
    change δ * (R+r) - (scaleState δ ℓ (t+1)).1 * log ((scaleState δ ℓ (t+1)).2 j)
      ≤ (scaleState δ ℓ (t+1)).1 * budget N δ (t+1)
    rw [scaleState]
    split
    · next h =>
      have hB : 0 < B := h.1
      have hstep := hedge_step (η := δ/B) (G := B) hp.1 hp.2
        (fun i => ⟨hg t (by omega) i,(le_peak _ i).trans h.2⟩) j
      rw [div_mul_cancel₀ _ hB.ne'] at hstep
      have hs := mul_le_mul_of_nonneg_left hstep hB.le
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hB.ne'] at hs
      change δ * (R+r) - B * log (expUpdate (δ/B) p (ℓ t) j) ≤ B * budget N δ (t+1)
      change δ * r - B * log (expUpdate (δ/B) p (ℓ t) j) ≤
        B * (-log (p j) + δ^2/8) at hs
      unfold budget at ih ⊢
      push_cast
      linarith only [ih, hs]
    · let M := max (2*B) (peak (ℓ t))
      have hB0 : 0 ≤ B := by
        have hn (u : ℕ) : 0 ≤ (scaleState δ ℓ u).1 := by
          induction u with
          | zero => rw [scaleState]
          | succ u hu =>
            rw [scaleState]; split
            · exact hu
            · exact le_max_of_le_left (mul_nonneg (by norm_num) hu)
        exact hn t
      have hm : 2 * B ≤ M := le_max_left _ _
      have hM : 0 ≤ M := (mul_nonneg (by norm_num) hB0).trans hm
      have hr : r ≤ M := by
        have hts : (∑ i, p i * ℓ t i) ≤ ∑ i, p i * M :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((le_peak _ _).trans (le_max_right _ _)) (hp.1.1 i)
        rw [← sum_mul,hp.1.2,one_mul] at hts
        exact (sub_le_self _ (hg t (by omega) j)).trans hts
      have hN : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N from Fintype.card_pos))
      have hcost : 2*(δ + log N) ≤ budget N δ t := le_add_of_nonneg_right (by positivity)
      have hdebt : B * log (p j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB0 (log_nonpos_of_simplex hp.1 j)
      have hpay := mul_le_mul_of_nonneg_left hcost (show 0 ≤ M-B by linarith only [hm,hB0])
      have hold := mul_le_mul_of_nonneg_right hm (show 0 ≤ δ + log N by positivity)
      change δ * (R+r) - M * log (1 / (N:ℝ)) ≤ M * budget N δ (t+1)
      rw [one_div, log_inv]
      have hgrow : budget N δ t ≤ budget N δ (t+1) := by
        unfold budget
        push_cast
        linarith only [sq_nonneg δ]
      linarith only [ih,hdebt,hpay,hold,mul_le_mul_of_nonneg_left hgrow hM,
        mul_le_mul_of_nonneg_left hr hδ.le]

/-- This learner has no dependence on G. It starts at range zero even when
all positive observed losses are much smaller than one. -/
theorem unknown_scale_hedge (hg : ∀ t < T, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ G)
    (hG : 0 < G) (j : ι) :
    regret (scalePlay (stepRate (Fintype.card ι) T) ℓ) ℓ T j ≤
      4 * G * (1 + scale (Fintype.card ι) T) := by
  by_cases hn : Fintype.card ι ≤ 1
  · rw [singleton_regret (fun t => (scalePlay_mem _ _ t).1) hn]
    unfold scale; positivity
  by_cases ht : T = 0
  · rw [ht,regret_sum _ _ (fun t => (scalePlay_mem _ _ t).1)]
    simp [scale,hG.le]
  let N := Fintype.card ι
  let δ := stepRate N T
  let B := (scaleState δ ℓ T).1
  obtain ⟨hδ,h₁,h₂⟩ := rate_eq (not_le.mp hn) (Nat.pos_of_ne_zero ht)
  have hs := scale_invariant hδ (fun t ht i => (hg t ht i).1) j
  have hB : 0 ≤ B ∧ B ≤ 2*G := scaleState_bound δ hG hg
  have hn' : B * log (scalePlay δ ℓ T j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hB.1
      (log_nonpos_of_simplex (scalePlay_mem _ _ _).1 j)
  have hbudget : budget N δ T ≤ 2*δ*(1+scale N T) := by
    unfold budget
    change δ * scale N T = 2 * log N at h₁
    change (T:ℝ) * δ = 4 * scale N T at h₂
    linarith only [h₁,congrArg (· * δ) h₂,
      show 0 ≤ δ * scale N T by unfold δ stepRate scale; positivity]
  apply le_of_mul_le_mul_left _ hδ
  have bound := mul_le_mul_of_nonneg_left hbudget hB.1
  have last := mul_le_mul_of_nonneg_right hB.2
    (show 0 ≤ 2 * δ * (1+scale N T) by unfold δ stepRate scale; positivity)
  change δ * regret (scalePlay δ ℓ) ℓ T j - B * log (scalePlay δ ℓ T j) ≤ B * budget N δ T at hs
  change δ * regret (scalePlay δ ℓ) ℓ T j ≤ δ * (4 * G * (1+scale N T))
  linarith only [hs,hn',bound,last]


/-! ## 1.3, continued. Remove the horizon by reinitializing after blocks of
length 1, 2, 4, ... . The final block can end early. -/

def anytimePlay (ℓ : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  let j := Nat.log 2 (t+1)
  let offset := 2^j-1
  signedPlay (2^j) (fun u => ℓ (offset+u)) (t-offset)

theorem anytimePlay_mem (ℓ : ℕ → ι → ℝ) (t : ℕ) : InSimplex (anytimePlay ℓ t) :=
  egPlay_mem _ _ _

private theorem anytime_block (j s : ℕ) (hs : s ≤ 2^j)
    (hg : ∀ t < 2^j-1+s, ∀ i, -1 ≤ ℓ t i ∧ ℓ t i ≤ 1) (i : ι) :
    regret (anytimePlay ℓ) ℓ (2^j-1+s) i ≤
      regret (anytimePlay ℓ) ℓ (2^j-1) i + 2 * scale (Fintype.card ι) (2^j) := by
  let L (u : ℕ) := ℓ (2^j-1+u)
  have hplay (u : ℕ) (hu : u < s) :
      anytimePlay ℓ (2^j-1+u) = signedPlay (2^j) L u := by
    have hz : 0 < (2:ℕ)^j := by positivity
    have hlog : Nat.log 2 (2^j-1+u+1) = j :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    unfold anytimePlay
    simp only [hlog, Nat.add_sub_cancel_left]
    rfl
  have hL (u : ℕ) (hu : u < s) (k : ι) : -1 ≤ L u k ∧ L u k ≤ 1 :=
    hg _ (by omega) k
  have hbound := signed_hedge hL hs i
  rw [regret_sum (signedPlay (2^j) L) L (fun t => egPlay_mem _ _ t)] at hbound
  rw [regret_sum _ _ (anytimePlay_mem _), regret_sum _ _ (anytimePlay_mem _), sum_range_add]
  apply add_le_add le_rfl
  refine le_trans (le_of_eq ?_) hbound
  apply sum_congr rfl
  intro u hu
  rw [hplay u (mem_range.mp hu)]

private theorem scale_sq (N t : ℕ) (hN : 0 < N) :
    (scale N t)^2 = t * log N / 2 := by
  have hn : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N from hN))
  exact sq_sqrt (by positivity)

private theorem scale_geometric (N t : ℕ) (hN : 0 < N) :
    8 * scale N t ≤ 6 * scale N (t*2) := by
  apply (sq_le_sq₀ (by unfold scale; positivity) (by unfold scale; positivity)).mp
  rw [mul_pow,mul_pow,scale_sq _ _ hN,scale_sq _ _ hN]
  push_cast
  have hn : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N from hN))
  linarith only [mul_nonneg (show 0 ≤ (t:ℝ) by positivity) hn]

private theorem anytime_prefix (j s : ℕ) (hs : s ≤ 2^j)
    (hg : ∀ t < 2^j-1+s, ∀ i, -1 ≤ ℓ t i ∧ ℓ t i ≤ 1) (i : ι) :
    regret (anytimePlay ℓ) ℓ (2^j-1+s) i ≤ 8 * scale (Fintype.card ι) (2^j) := by
  induction j generalizing s with
  | zero =>
    have h := anytime_block 0 s hs hg i
    have hz : regret (anytimePlay ℓ) ℓ (2^0-1) i = 0 := by simp [regret,sampledLoss]
    linarith only [h,hz,show 0 ≤ scale (Fintype.card ι) (2^0) by unfold scale; positivity]
  | succ j ih =>
    have h := anytime_block (j+1) s hs hg i
    have hp : 0 < (2:ℕ)^j := by positivity
    have he : 2^j-1+2^j = (2:ℕ)^(j+1)-1 := by rw [pow_succ]; omega
    have hi := ih (2^j) le_rfl (fun t ht => hg t (by omega))
    rw [he] at hi
    have hq := scale_geometric (Fintype.card ι) (2^j) Fintype.card_pos
    rw [← pow_succ] at hq
    linarith only [h,hi,hq]

theorem signed_anytime (hg : ∀ t < T, ∀ i, -1 ≤ ℓ t i ∧ ℓ t i ≤ 1)
    (i : ι) : regret (anytimePlay ℓ) ℓ T i ≤ 8 * scale (Fintype.card ι) T := by
  by_cases ht : T = 0
  · simp [ht,regret,sampledLoss,scale]
  let j := Nat.log 2 T
  have hj : 2^j ≤ T := Nat.pow_log_le_self 2 ht
  have hr : T < 2^j*2 := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by omega) _
  let s := T - (2^j-1)
  have hp : 0 < (2:ℕ)^j := by positivity
  have hs : s ≤ 2^j := by unfold s; omega
  have he : 2^j-1+s = T := by unfold s; omega
  have h := anytime_prefix j s hs (he.symm ▸ hg) i
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold scale
  apply Real.sqrt_le_sqrt
  have hn : 0 ≤ log (Fintype.card ι) := log_nonneg
    (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hn) (by norm_num)


/-! ## Information order and comparison with the hindsight minimum -/

/-- An online rule depends only on losses strictly before the current round. -/
def OnlineRule (A : (ℕ → ι → ℝ) → ℕ → ι → ℝ) : Prop :=
  ∀ (ℓ m : ℕ → ι → ℝ) (t : ℕ), (∀ u < t, ℓ u = m u) → A ℓ t = A m t

omit [Nonempty ι] in
theorem eg_online (η : ℝ) : OnlineRule (ι := ι) (egPlay η) := by
  intro ℓ m t h
  have hweights : egWeights η ℓ t = egWeights η m t := by
    induction t with
    | zero => simp [egWeights]
    | succ t ih =>
      rw [egWeights, egWeights, h t (by omega), ih (fun u hu => h u (by omega))]
  rw [egPlay, egPlay, hweights]

theorem adaptive_online (δ : ℝ) : OnlineRule (ι := ι) (scalePlay δ) := by
  intro ℓ m t h
  have hstates : scaleState δ ℓ t = scaleState δ m t := by
    induction t with
    | zero => simp [scaleState]
    | succ t ih =>
      rw [scaleState, scaleState, h t (by omega), ih (fun u hu => h u (by omega))]
  rw [scalePlay, scalePlay, hstates]

omit [Nonempty ι] in
theorem signed_online (T : ℕ) : OnlineRule (ι := ι) (signedPlay T) := by
  intro ℓ m t h
  apply eg_online
  intro u hu
  unfold shifted
  rw [h u hu]

omit [Nonempty ι] in
theorem anytime_online : OnlineRule (ι := ι) anytimePlay := by
  intro ℓ m t h
  unfold anytimePlay
  apply signed_online
  intro u hu
  exact h _ (by omega)

/-- The comparator inequalities imply exactly the displayed bound in Exercise 1.2. -/
theorem versus_best {p : ℕ → ι → ℝ} {B : ℝ} (hr : ∀ j, regret p ℓ T j ≤ B) :
    sampledLoss p ℓ T ≤
    univ.inf' univ_nonempty (fun i => ∑ t ∈ range T, ℓ t i) + B := by
  rw [← sub_le_iff_le_add, Finset.le_inf'_iff]
  intro j _
  linarith only [show sampledLoss p ℓ T - (∑ t ∈ range T, ℓ t j) ≤ B from hr j]

end Experts
end
end OCOSolutions.Foundations

