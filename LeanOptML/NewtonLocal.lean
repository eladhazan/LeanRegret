module

public import LeanOCO.Chapter06.Barrier
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Chapter 10. Self-concordance and the geometry of a Newton step

We write H x w for the local norm, so its square is the Hessian
quadratic form. The chord arguments generalize LeanOCO's barrier
estimates to self-concordant objectives with no barrier parameter.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 10.1. The diagonal third derivative on every line.
The Hessian, convexity and domain requirements are in NewtonModel. -/
def IsSelfConcordant (K : Set E) (H : E → E → ℝ) : Prop :=
  ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    ∃ c : ℝ, HasDerivAt (fun s : ℝ => H (x + s • w) w ^ 2) c t ∧
      |c| ≤ 2 * H (x + t • w) w ^ 3

/-- Definition 10.2. Closed Dikin ellipsoid of radius r. -/
def dikin (H : E → E → ℝ) (x : E) (r : ℝ) : Set E :=
  {y | H x (y - x) ≤ r}

/-- First and second derivatives are specified along chords.
The decrement is used via duality. The support and normal conditions
are the first-order inequalities at x and at the minimizer u. -/
structure NewtonModel (K : Set E) (f : E → ℝ) (g : E → E) (H : E → E → ℝ)
    (l : E → ℝ) (u : E) : Prop where
  convex : Convex ℝ K
  opt : u ∈ K
  minimum : ∀ x ∈ K, f u ≤ f x
  support : ∀ x ∈ K, f x + inner ℝ (g x) (u - x) ≤ f u
  normal : ∀ x ∈ K, 0 ≤ inner ℝ (g u) (x - u)
  norm_nonneg : ∀ x ∈ K, ∀ w, 0 ≤ H x w
  norm_pos : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < H x w
  norm_smul : ∀ x ∈ K, ∀ w, ∀ t : ℝ, H x (t • w) = |t| * H x w
  feasible : ∀ x ∈ K, ∀ w, H x w < 1 → x + w ∈ K
  nonneg : ∀ x ∈ K, 0 ≤ l x
  pos : ∀ x ∈ K, g x ≠ 0 → 0 < l x
  dual : ∀ x ∈ K, ∀ w, |inner ℝ (g x) w| ≤ l x * H x w
  grad : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    HasDerivAt (fun s : ℝ => f (x + s • w)) (inner ℝ (g (x + t • w)) w) t
  hess : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    HasDerivAt (fun s : ℝ => inner ℝ (g (x + s • w)) w) (H (x + t • w) w ^ 2) t
  third : IsSelfConcordant K H

variable {K : Set E} {f : E → ℝ} {g : E → E} {H : E → E → ℝ} {l : E → ℝ}
    {x w u : E} {t : ℝ}

theorem chord_monotone {F : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, HasDerivAt F c t ∧ 0 ≤ c) :
    MonotoneOn F (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro s hs
    obtain ⟨v, hv, hb⟩ := hd s (interior_subset hs)
    rw [hv.deriv]
    exact hb

namespace NewtonModel

theorem stationary (m : NewtonModel K f g H l u) (hx : x ∈ K) (h : g x = 0) :
    f x ≤ f u := by simpa [h] using m.support x hx

theorem norm_zero (m : NewtonModel K f g H l u) (hx : x ∈ K) : H x 0 = 0 := by
  simpa using m.norm_smul x hx (0 : E) 0

private theorem chord (m : NewtonModel K f g H l u) (hx : x ∈ K) (hw : x + w ∈ K)
    (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ K := by
  rw [show x + t • w = (1-t) • x + t • (x + w) by
    rw [sub_smul, one_smul, smul_add]; abel]
  exact m.convex hx hw (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- The reciprocal local length has derivative bounded by one. -/
theorem inverse_length (m : NewtonModel K f g H l u) (hw : w ≠ 0)
    (ht : 0 ≤ t) (hmem : ∀ s ∈ Icc 0 t, x + s • w ∈ K) :
    |(H (x + t • w) w)⁻¹ - (H x w)⁻¹| ≤ t := by
  rcases ht.eq_or_lt with he | ht
  · simp [← he]
  let F : ℝ → ℝ := fun s => (Real.sqrt (H (x + s • w) w ^ 2))⁻¹
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : ∃ c, HasDerivAt F c s ∧ |c| ≤ 1 := by
    have hp := m.norm_pos _ (hmem s hs) w hw
    obtain ⟨c, hc, hb⟩ := m.third x w s (hmem s hs)
    have hsqrt : 0 < Real.sqrt (H (x + s • w) w ^ 2) := by positivity
    refine ⟨_, (hc.sqrt (sq_pos_of_pos hp).ne').inv hsqrt.ne', ?_⟩
    rw [Real.sqrt_sq hp.le]
    rw [abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 <
      2 * H (x + s • w) w), abs_of_pos (by positivity : 0 < H (x + s • w) w ^ 2)]
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact hb.trans_eq (by ring)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) ht
    (fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨v, hv, hb⟩ := hd c (Ioo_subset_Icc_self hc)
  rw [hv.deriv] at he
  rw [he, abs_div, sub_zero, abs_of_pos ht, div_le_iff₀ ht, one_mul] at hb
  have hx : x ∈ K := by simpa using hmem 0 (left_mem_Icc.mpr ht.le)
  have he0 := m.norm_nonneg x hx w
  have he1 := m.norm_nonneg _ (hmem t (right_mem_Icc.mpr ht.le)) w
  simpa [F, Real.sqrt_sq he0, Real.sqrt_sq he1] using hb

/-- Lower secant estimate from the diagonal self-concordance bound.
This uses the same increasing function as LeanOCO's barrier argument. -/
theorem secant (m : NewtonModel K f g H l u) (hx : x ∈ K) {y : E} (hy : y ∈ K) :
    H x (y - x) ^ 2 / (1 + H x (y - x)) ≤
      inner ℝ (g y) (y - x) - inner ℝ (g x) (y - x) := by
  by_cases he : y = x
  · simp [he, m.norm_zero hx]
  let w := y - x
  let a := H x w
  have hw : w ≠ 0 := sub_ne_zero.mpr he
  have ha : 0 < a := m.norm_pos x hx w hw
  have hw' : x + w = y := by unfold w; abel
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ K :=
    m.chord hx (show x + w ∈ K by rw [hw']; exact hy) ht
  let F : ℝ → ℝ := fun t => inner ℝ (g (x + t • w)) w + a / (1 + t * a)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ c, HasDerivAt F c t ∧ 0 ≤ c := by
    have ht0 := ht.1
    have hd0 : 0 < 1 + t * a := by positivity
    have hb := (abs_le.mp (m.inverse_length (x := x) hw ht0
      (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩))).2
    let b := H (x + t • w) w
    have hp : 0 < b := m.norm_pos _ (hm t ht) w hw
    have hl : a / (1 + t * a) ≤ b := by
      change b⁻¹ - a⁻¹ ≤ t at hb
      field_simp at hb ⊢
      linarith only [hb]
    have hs := pow_le_pow_left₀ (by positivity) hl 2
    have hv := (hasDerivAt_const t a).div (((hasDerivAt_id' t).mul_const a).const_add 1)
      hd0.ne'
    refine ⟨_, (m.hess x w t (hm t ht)).add hv, ?_⟩
    rw [div_pow] at hs
    rw [zero_mul, zero_sub, one_mul, ← sq, neg_div, ← sub_eq_add_neg]
    exact sub_nonneg.mpr hs
  have h := chord_monotone hd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F, zero_smul, add_zero, zero_mul, div_one, one_smul, hw', one_mul] at h
  change a ^ 2 / (1 + a) ≤ inner ℝ (g y) w - inner ℝ (g x) w
  rw [show a ^ 2 / (1 + a) = a - a / (1 + a) by field_simp; ring]
  linarith only [h]

/-- Lemma 10.4. The full range of decrements below one. -/
theorem local_distance (m : NewtonModel K f g H l u) (hx : x ∈ K) (hl : l x < 1) :
    H x (u - x) ≤ l x / (1 - l x) := by
  have ha := m.norm_nonneg x hx (u - x)
  have h := m.secant hx m.opt
  have h0 := m.normal x hx
  rw [← neg_sub u x, inner_neg_right] at h0
  have hd := (abs_le.mp (m.dual x hx (u - x))).1
  have hh : H x (u - x) ^ 2 / (1 + H x (u - x)) ≤ l x * H x (u - x) := by
    linarith only [hd, h, h0]
  have hpos := sub_pos.mpr hl
  rcases ha.eq_or_lt with he | hp
  · rw [← he]
    exact div_nonneg (m.nonneg x hx) hpos.le
  rw [div_le_iff₀ (by positivity)] at hh
  rw [le_div_iff₀ hpos]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh]

theorem small_gap (m : NewtonModel K f g H l u) (hx : x ∈ K) (hl : l x ≤ 1/2) :
    f x - f u ≤ 2 * l x ^ 2 := by
  have hn := m.nonneg x hx
  have hh : l x < 1 := by linarith
  have hd := m.local_distance hx hh
  have hb : l x / (1 - l x) ≤ 2 * l x := by
    rw [div_le_iff₀ (sub_pos.mpr hh)]
    linarith only [mul_le_mul_of_nonneg_left hl hn]
  linarith only [m.support x hx, (abs_le.mp (m.dual x hx (u - x))).1,
    mul_le_mul_of_nonneg_left (hd.trans hb) hn]

private theorem ray_upper (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hw : H x w < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    H (x + t • w) w * (1 - t * H x w) ≤ H x w := by
  by_cases hz : w = 0
  · simp [hz, m.norm_zero hx]
  have hm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := m.chord hx (m.feasible x hx w hw) hs
  have hb := (abs_le.mp (m.inverse_length (x := x) hz ht.1
    (fun s hs => hm ⟨hs.1, hs.2.trans ht.2⟩))).1
  have hp := m.norm_pos x hx w hz
  have hq := m.norm_pos _ (hm ht) w hz
  field_simp at hb
  linarith only [hb]

/-- The diagonal case is all the Newton algorithm needs. A short
step gives a quadratic upper model by integrating twice along the ray. -/
theorem short_step (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hw : H x w ≤ 1/4) :
    x + w ∈ K ∧ f (x + w) - f x ≤ inner ℝ (g x) w + H x w ^ 2 := by
  have hw' : H x w < 1 := by linarith
  have hy := m.feasible x hx w hw'
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := m.chord hx hy ht
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      H (x + t • w) w ^ 2 ≤ 2 * H x w ^ 2 := by
    have ha := m.norm_nonneg x hx w
    have hp := m.norm_nonneg _ (hm t ht) w
    have ht' : t * H x w ≤ 1 / 4 :=
      (mul_le_of_le_one_left ha ht.2).trans hw
    have hb : H (x + t • w) w ≤ 4 / 3 * H x w := by
      linarith only [m.ray_upper hx hw' ht, mul_le_mul_of_nonneg_left ht' hp]
    linarith only [pow_le_pow_left₀ hp hb 2, sq_nonneg (H x w)]
  let A (t : ℝ) := t * (2 * H x w ^ 2) - inner ℝ (g (x + t • w)) w
  have hA : MonotoneOn A (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    refine ⟨_, ((hasDerivAt_id' t).mul_const (2 * H x w ^ 2)).sub
      (m.hess x w t (hm t ht)), ?_⟩
    rw [one_mul]
    exact sub_nonneg.mpr (hc t ht)
  let B (t : ℝ) := t * inner ℝ (g x) w + t^2 * H x w ^ 2 - f (x + t • w)
  have hB : MonotoneOn B (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    refine ⟨_, (((hasDerivAt_id' t).mul_const (inner ℝ (g x) w)).add
      (((hasDerivAt_id' t).pow 2).mul_const (H x w ^ 2))).sub (m.grad x w t (hm t ht)), ?_⟩
    have h := hA (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [A, zero_mul, zero_smul, add_zero] at h
    norm_num
    linarith only [h]
  have h := hB (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [B] at h
  exact ⟨hy, by linarith only [h]⟩

theorem local_taylor (m : NewtonModel K f g H l u) (hx : x ∈ K) (v : E) {η : ℝ}
    (hη : 0 ≤ η) (hs : η * H x v ≤ 1/4) :
    x - η • v ∈ K ∧ f (x - η • v) - f x ≤ -η * inner ℝ (g x) v + η^2 * H x v ^ 2 := by
  have he : H x ((-η) • v) = η * H x v := by
    rw [m.norm_smul x hx, abs_neg, abs_of_nonneg hη]
  have h := m.short_step hx (he.trans_le hs)
  rw [he, mul_pow, real_inner_smul_right, neg_smul, ← sub_eq_add_neg] at h
  exact h

end NewtonModel

/-- The mixed differential formulation, used only to compare the
Hessians on arbitrary test vectors. The algorithmic estimates above
require only the diagonal inequality of Definition 10.1. -/
def MixedBound (K : Set E) (H : E → E → ℝ) : Prop :=
  ∀ x w v : E, ∀ t : ℝ, x + t • w ∈ K →
    ∃ c : ℝ, HasDerivAt (fun s : ℝ => H (x + s • w) v ^ 2) c t ∧
      |c| ≤ 2 * H (x + t • w) w * H (x + t • w) v ^ 2

/-- Lemma 10.3, in quadratic form order. Compare a test vector v
along the segment by differentiating a product and a quotient. -/
theorem hessian_comparison (m : NewtonModel K f g H l u) (mixed : MixedBound K H)
    (hx : x ∈ K) (hw : H x w < 1) (v : E) :
    (1 - H x w) ^ 2 * H x v ^ 2 ≤ H (x + w) v ^ 2 ∧
    H (x + w) v ^ 2 ≤ H x v ^ 2 / (1 - H x w) ^ 2 := by
  let B (t : ℝ) := H (x + t • w) v ^ 2
  let D (t : ℝ) := 1 - t * H x w
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < D t :=
    sub_pos.mpr ((mul_le_of_le_one_left (m.norm_nonneg x hx w) ht.2).trans_lt hw)
  have hd (t : ℝ) : HasDerivAt (fun s => D s ^ 2) (-2 * H x w * D t) t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id' t).mul_const (H x w))).pow 2
    convert h using 1
    unfold D
    norm_num
    ring
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ c, HasDerivAt B c t ∧ |c| * D t ≤ 2 * H x w * B t := by
    obtain ⟨c, h, h'⟩ := mixed x w v t (m.chord hx (m.feasible x hx w hw) ht)
    refine ⟨c, h, (mul_le_mul_of_nonneg_right h' (hp t ht).le).trans ?_⟩
    unfold D B
    linarith only [mul_le_mul_of_nonneg_right (m.ray_upper hx hw ht)
      (sq_nonneg (H (x + t • w) v))]
  have hL : MonotoneOn (fun t => B t / D t ^ 2) (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    obtain ⟨c, hc', he⟩ := hc t ht
    have hpos := hp t ht
    refine ⟨_, hc'.div (hd t) (by positivity), div_nonneg ?_ (sq_nonneg _)⟩
    have hz := mul_le_mul_of_nonneg_right (neg_le_abs c) hpos.le
    linarith only [mul_le_mul_of_nonneg_right (hz.trans he) hpos.le]
  have hU : MonotoneOn (fun t => -(B t * D t ^ 2)) (Icc 0 1) := by
    apply chord_monotone
    intro t ht
    obtain ⟨c, hc', he⟩ := hc t ht
    have hpos := hp t ht
    refine ⟨_, (hc'.mul (hd t)).neg, ?_⟩
    have hz := mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le
    linarith only [mul_le_mul_of_nonneg_right (hz.trans he) hpos.le]
  have h1 := hL (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h2 := hU (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [B, D] at h1 h2
  have hp1 := sq_pos_of_pos (sub_pos.mpr hw)
  rw [le_div_iff₀ hp1] at h1
  constructor
  · linarith only [h1]
  · rw [le_div_iff₀ hp1]
    exact h2

end LeanOptML.Chapter10
