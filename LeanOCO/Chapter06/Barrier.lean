module

public import LeanOCO.Chapter05.LocalNorm
public import LeanOCO.Chapter02.Projection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Self-concordance and local stability

Hazan, *Introduction to Online Convex Optimization*, §6.5.
The reciprocal of the directional Hessian norm changes by at most one
per unit of travel in that direction. This yields Lemma 6.12, and also
a constrained version for the iterates of Algorithm 24. A linear tilt
preserves the Hessian and third derivative. It need not preserve the
barrier's original gradient parameter.
-/

@[expose] public section

namespace LeanOCO.Chapter06

open Set LeanOCO.Chapter05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Differential hypotheses of Definition 6.10 and the full-rank
assumption of §6.5. We record third derivatives only along lines.
Closed sublevels inside the domain express divergence at finite
boundary points. All derivatives are taken in the interior. -/
structure IsBarrier (K : Set E) (R : E → ℝ) (dR : E → E) (H : E → E →L[ℝ] E)
    (ν : ℝ) : Prop where
  convex : Convex ℝ K
  param_pos : 0 < ν
  closed_sublevel : ∀ a : ℝ, IsClosed {z ∈ interior K | R z ≤ a}
  grad : ∀ z ∈ interior K, HasGradientAt R (dR z) z
  hess : ∀ z ∈ interior K, HasFDerivAt dR (H z) z
  pos : ∀ z ∈ interior K, ∀ w : E, w ≠ 0 → 0 < inner ℝ (H z w) w
  third : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ interior K →
    ∃ c : ℝ, HasDerivAt (fun s : ℝ => inner ℝ (H (x + s • w) w) w) c t ∧
      |c| ≤ 2 * Real.sqrt (inner ℝ (H (x + t • w) w) w) ^ 3
  parameter : ∀ z ∈ interior K, ∀ w : E,
    inner ℝ (dR z) w ^ 2 ≤ ν * inner ℝ (H z w) w

variable {K : Set E} {R : E → ℝ} {dR : E → E} {H : E → E →L[ℝ] E} {ν : ℝ}
variable {x y w : E} {t : ℝ}

namespace IsBarrier

theorem chord_grad (hB : IsBarrier K R dR H ν) (ht : x + t • w ∈ interior K) :
    HasDerivAt (fun s : ℝ => R (x + s • w)) (inner ℝ (dR (x + t • w)) w) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  exact (hB.grad _ ht).hasFDerivAt.comp_hasDerivAt t hd

theorem chord_hess (hB : IsBarrier K R dR H ν) (ht : x + t • w ∈ interior K) :
    HasDerivAt (fun s : ℝ => inner ℝ (dR (x + s • w)) w)
      (inner ℝ (H (x + t • w) w) w) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  simpa [Function.comp_def] using
    ((hB.hess _ ht).comp_hasDerivAt t hd).inner ℝ (hasDerivAt_const t w)

theorem chord_mem (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K)
    (hy : y ∈ interior K) (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ interior K := by
  rw [show x + t • (y - x) = (1-t) • x + t • y by
    rw [sub_smul, one_smul, smul_sub]; abel]
  exact hB.convex.interior hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- The inverse local length of a fixed nonzero direction is 1-Lipschitz
along that direction. This is the only use of the third derivative. -/
theorem inverse_length (hB : IsBarrier K R dR H ν) (hw : w ≠ 0)
    (ht : 0 ≤ t) (hmem : ∀ s ∈ Icc 0 t, x + s • w ∈ interior K) :
    |(hessianNorm (H (x + t • w)) w)⁻¹ - (hessianNorm (H x) w)⁻¹| ≤ t := by
  rcases ht.eq_or_lt with he | ht
  · simp [← he]
  let F : ℝ → ℝ := fun s => (hessianNorm (H (x + s • w)) w)⁻¹
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : ∃ c, HasDerivAt F c s ∧ |c| ≤ 1 := by
    have hp := hB.pos _ (hmem s hs) w hw
    have hq := Real.sqrt_pos.mpr hp
    obtain ⟨c, hc, hb⟩ := hB.third x w s (hmem s hs)
    refine ⟨_, (hc.sqrt hp.ne').inv hq.ne', ?_⟩
    rw [abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 <
      2 * Real.sqrt (inner ℝ (H (x + s • w) w) w)), abs_of_pos (by positivity :
      0 < Real.sqrt (inner ℝ (H (x + s • w) w) w) ^ 2)]
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact hb.trans_eq (by ring)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F (deriv F) ht
    (fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨v, hv, hb⟩ := hd c (Ioo_subset_Icc_self hc)
  rw [hv.deriv] at he
  rw [he, abs_div, sub_zero, abs_of_pos ht, div_le_iff₀ ht, one_mul] at hb
  simpa [F] using hb

/-- Secant inequality along an entire feasible chord. -/
theorem secant (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K) (hy : y ∈ interior K) :
    (hessianNorm (H x) (y - x)) ^ 2 / (1 + hessianNorm (H x) (y - x)) ≤
      inner ℝ (dR y) (y - x) - inner ℝ (dR x) (y - x) := by
  by_cases he : y = x
  · simp [he, hessianNorm]
  let w := y - x
  let a := hessianNorm (H x) w
  have hw : w ≠ 0 := sub_ne_zero.mpr he
  have ha : 0 < a := Real.sqrt_pos.mpr (hB.pos _ hx w hw)
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ interior K :=
    hB.chord_mem hx hy ht
  let F : ℝ → ℝ := fun t => inner ℝ (dR (x + t • w)) w + a / (1 + t * a)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ c, HasDerivAt F c t ∧ 0 ≤ c := by
    have ht0 := ht.1
    have hd0 : 0 < 1 + t * a := by positivity
    have hb := (abs_le.mp (hB.inverse_length hw ht0
      (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩))).2
    let b := hessianNorm (H (x + t • w)) w
    have hq := hB.pos _ (hm t ht) w hw
    have hp : 0 < b := Real.sqrt_pos.mpr hq
    have hl : a / (1 + t * a) ≤ b := by
      change b⁻¹ - a⁻¹ ≤ t at hb
      field_simp at hb ⊢
      linarith only [hb]
    have hs := pow_le_pow_left₀ (by positivity) hl 2
    rw [show b ^ 2 = inner ℝ (H (x + t • w) w) w from Real.sq_sqrt hq.le] at hs
    have hv := (hasDerivAt_const t a).div (((hasDerivAt_id' t).mul_const a).const_add 1)
      hd0.ne'
    refine ⟨_, (hB.chord_hess (hm t ht)).add hv, ?_⟩
    rw [div_pow] at hs
    rw [zero_mul, zero_sub, one_mul, ← sq, neg_div]
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr hs
  have hmono : MonotoneOn F (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨v, hv, hb⟩ := hd s (interior_subset hs)
      rw [hv.deriv]
      exact hb)
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hw' : x + w = y := by unfold w; abel
  simp only [F, zero_smul, add_zero, zero_mul, div_one, one_smul, hw', one_mul] at h
  change a ^ 2 / (1 + a) ≤ inner ℝ (dR y) w - inner ℝ (dR x) w
  rw [show a ^ 2 / (1 + a) = a - a / (1 + a) by field_simp; ring]
  linarith only [h]

private theorem local_displacement {a s : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4)
    (h : a ^ 2 / (1 + a) ≤ s * a) : a ≤ 2 * s := by
  rw [div_le_iff₀ (by positivity)] at h
  by_cases h0 : a = 0
  · subst a
    positivity
  have hu : a ≤ s * (1 + a) := by
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ha (Ne.symm h0))
    linarith only [h]
  linarith only [hu, mul_le_mul_of_nonneg_right hs ha, ha]

/-- Lemma 6.12. The minimizer needs only satisfy the first-order
condition toward the given point. -/
theorem local_distance (hB : IsBarrier K R dR H ν) {B : E → E}
    (hx : x ∈ interior K) (hy : y ∈ interior K) (hmin : IsMinOn R (interior K) y)
    (hm : IsHessianMetric (H x) B) (hsmall : inverseNorm B (dR x) ≤ 1 / 4) :
    hessianNorm (H x) (x - y) ≤ 2 * inverseNorm B (dR x) := by
  have he : hessianNorm (H x) (x - y) = hessianNorm (H x) (y - x) := by
    rw [← neg_sub y x]
    simp only [hessianNorm, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [he]
  refine local_displacement (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsmall
    ((hB.secant hx hy).trans ?_)
  have h0 := LeanOCO.Chapter02.first_order_optimality hB.convex.interior hy hmin
    (hB.grad y hy) hx
  have h1 := hm.pairing (dR x) (x - y)
  rw [he] at h1
  rw [← neg_sub y x, inner_neg_right] at h0 h1
  linarith only [h0, h1]

/-- Stability of two successive leaders under linear perturbation.
The one-sided conditions at both endpoints suffice, even when the
minimizations are constrained to a smaller convex set. -/
theorem shift_bound (hB : IsBarrier K R dR H ν) {p g : E} {η n : ℝ}
    (hx : x ∈ interior K) (hy : y ∈ interior K)
    (hprev : 0 ≤ inner ℝ (dR x + p) (y - x))
    (hnext : 0 ≤ inner ℝ (dR y + (p + η • g)) (x - y))
    (hg : |inner ℝ g (y - x)| ≤ n * Real.sqrt (inner ℝ (H x (y - x)) (y - x)))
    (hη : 0 < η) (hn : 0 ≤ n) (hsmall : η * n ≤ 1 / 4) :
    inner ℝ g (x - y) ≤ 2 * η * n ^ 2 := by
  let a := hessianNorm (H x) (y - x)
  have hlo : -(n * a) ≤ inner ℝ g (y - x) := (abs_le.mp hg).1
  rw [inner_add_left] at hprev
  rw [← neg_sub y x, inner_neg_right, inner_add_left, inner_add_left, real_inner_smul_left] at hnext
  have hlen : a ≤ 2 * (η * n) := by
    apply local_displacement (Real.sqrt_nonneg _) (mul_nonneg hη.le hn) hsmall
    refine (hB.secant hx hy).trans ?_
    change _ ≤ η * n * a
    linarith only [hprev, hnext, mul_le_mul_of_nonneg_left hlo hη.le]
  rw [← neg_sub y x, inner_neg_right]
  linarith only [hlo, mul_le_mul_of_nonneg_left hlen hn]

/-- Lemma 6.12 for two linear perturbations of the same barrier.
Only the first-order inequalities along the chord between the minimizers
are needed, so neither gradient is required to vanish. -/
theorem constrained_distance (hB : IsBarrier K R dR H ν) {C : Set E} {a b : E} {B : E → E}
    (hC : Convex ℝ C) (hi : C ⊆ interior K) (hx : x ∈ C) (hy : y ∈ C)
    (hminx : IsMinOn (fun z => R z + inner ℝ a z) C x)
    (hminy : IsMinOn (fun z => R z + inner ℝ (a + b) z) C y)
    (hm : IsHessianMetric (H x) B) (hsmall : inverseNorm B b ≤ 1 / 4) :
    hessianNorm (H x) (x - y) ≤ 2 * inverseNorm B b := by
  have hd (z p : E) (hz : z ∈ C) :
      HasGradientAt (fun u => R u + inner ℝ p u) (dR z + p) z := by
    have ht := (hB.grad z (hi hz)).hasFDerivAt.add (InnerProductSpace.toDual ℝ E p).hasFDerivAt
    rw [← map_add] at ht
    exact ht
  have h0 := LeanOCO.Chapter02.first_order_optimality hC hx hminx (hd x a hx) hy
  have h1 := LeanOCO.Chapter02.first_order_optimality hC hy hminy (hd y (a + b) hy) hx
  have he : hessianNorm (H x) (x - y) = hessianNorm (H x) (y - x) := by
    rw [← neg_sub y x]
    simp only [hessianNorm, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hp := hm.pairing b (x - y)
  rw [he] at hp ⊢
  refine local_displacement (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsmall
    ((hB.secant (hi hx) (hi hy)).trans ?_)
  rw [inner_add_left] at h0
  rw [← neg_sub y x, inner_neg_right, inner_add_left, inner_add_left] at h1
  rw [← neg_sub y x, inner_neg_right] at hp
  linarith only [h0, h1, hp]

end IsBarrier

end LeanOCO.Chapter06
