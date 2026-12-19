module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Inexact damped Newton steps

The direction need only satisfy two scalar inequalities at the point
queried. A local Taylor upper model and a gap bound at small decrement
suffice. These are the implications of self-concordance used in OptML
Chapter 10. Keeping the damping policy separate permits two sets of
iteration constants and arbitrary changes of direction along the run.
-/

@[expose] public section

namespace LeanOptimization.Newton

open Real
open scoped Classical

/-- Fixed progress by at least `1/A`, or contraction by a factor
`1 - 1/C` starting from a gap at most one. -/
def Progress (A C h h' : ℝ) : Prop :=
  h' ≤ h - 1/A ∨ (h ≤ 1 ∧ h' ≤ (1 - 1/C)*h)

variable {A C ε : ℝ} {T : ℕ}

/-- Count both kinds of steps. They can alternate arbitrarily. -/
theorem count_steps {h : ℕ → ℝ} (hA : 0 < A) (hC : 0 < C)
    (hn : ∀ t ≤ T, 0 ≤ h t) (hs : ∀ t < T, Progress A C (h t) (h (t+1))) :
    ∃ d s : ℕ, d + s = T ∧ h T ≤ h 0 - (d:ℝ)/A ∧
      (0 < s → h T ≤ exp (-(s:ℝ)/C)) := by
  induction T with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨d, s, hds, hb, he⟩ := ih
      (fun j hj => hn j (Nat.le_succ_of_le hj))
      (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    rcases hs t (Nat.lt_succ_self t) with hd | ⟨hu, hc⟩
    · refine ⟨d+1, s, by omega, ?_, ?_⟩
      · rw [Nat.cast_succ, add_div]
        linarith only [hb, hd]
      · intro hp
        linarith only [he hp, hd, show 0 < 1/A by positivity]
    · have hprev : h t ≤ exp (-(s:ℝ)/C) := by
        rcases Nat.eq_zero_or_pos s with h0 | hp
        · simpa [h0] using hu
        · exact he hp
      have ht := hn t (Nat.le_succ t)
      refine ⟨d, s+1, by omega, ?_, ?_⟩
      · exact hc.trans ((mul_le_of_le_one_left ht (sub_le_self _ (by positivity))).trans hb)
      · intro _
        rw [Nat.cast_succ, show -((s:ℝ)+1)/C = -1/C + -(s:ℝ)/C by ring, Real.exp_add]
        have hr : 1 - 1/C ≤ exp (-1/C) := by
          rw [neg_div, sub_eq_neg_add]
          exact Real.add_one_le_exp _
        exact hc.trans (mul_le_mul hr hprev ht (Real.exp_pos _).le)

/-- A real-valued threshold, with no rounding losses. -/
theorem progress_rate {h : ℕ → ℝ} (hA : 0 < A) (hC : 0 < C)
    (hn : ∀ t ≤ T, 0 ≤ h t) (hs : ∀ t < T, Progress A C (h t) (h (t+1)))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : A * h 0 + C * log (1/ε) ≤ (T:ℝ)) : h T ≤ ε := by
  obtain ⟨d, s, hds, hd, he⟩ := count_steps hA hC hn hs
  have hb : (d:ℝ) ≤ h 0 * A :=
    (div_le_iff₀ hA).mp (by linarith only [hd, hn T le_rfl])
  have hc : (d:ℝ) + (s:ℝ) = (T:ℝ) := by exact_mod_cast hds
  have hlog : 0 ≤ log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr h1)
  rcases Nat.eq_zero_or_pos s with hz | hp
  · rw [hz, Nat.cast_zero] at hc
    have h' : h 0 ≤ (d:ℝ)/A :=
      (le_div_iff₀ hA).mpr (by linarith only [hc, hT, mul_nonneg hC.le hlog])
    linarith only [hd, h', hε]
  refine (he hp).trans ?_
  rw [Real.log_div one_ne_zero hε.ne', Real.log_one] at hT
  exact (Real.exp_le_exp.mpr ((div_le_iff₀ hC).mpr (by
    linarith only [hT, hb, hc]) : -(s:ℝ)/C ≤ log ε)).trans_eq (Real.exp_log hε)

/-- For a nonzero gradient the observable pairing `q` is positive.
The step must stay within the short-step ball and earn enough decrease
for at least one of the two progress bounds. -/
structure Policy (η : ℝ → ℝ) (A C : ℝ) : Prop where
  cost : 0 < A
  scale : 0 < C
  short : ∀ {q r : ℝ}, 0 < q → r^2 ≤ 2*q → 0 < η q ∧ η q * r ≤ 1/4
  gain : ∀ {q : ℝ}, 0 < q → 1/A ≤ η q * (1-2*η q) * q ∨
    (q ≤ 1/8 ∧ 4/C ≤ η q * (1-2*η q))

/-- A short-step test that needs no lower bound on the local norm. -/
theorem short_of_cap {q r a : ℝ} (hq : 0 < q) (hr : r^2 ≤ 2*q)
    (ha : 0 < a) (hc : a * √q ≤ 1/8) : a * r ≤ 1/4 := by
  have h := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, Real.sq_sqrt hq.le] at h
  have hd : (a*r)^2 ≤ 1/32 := by
    rw [mul_pow]
    linarith only [h, mul_le_mul_of_nonneg_left hr (sq_nonneg a)]
  nlinarith only [hd, sq_nonneg (a*r - 1/4)]

/-- OptML Algorithm 14. -/
noncomputable def conservative (q : ℝ) : ℝ := min (1/8) (1/(64 * √q))

/-- Larger damping coefficient with the same observable input. -/
noncomputable def damping (q : ℝ) : ℝ := min (1/4) (1/(8 * √q))

private theorem capped {a b q : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 8 ≤ b) :
    0 < min a (1/(b * √q)) ∧ min a (1/(b * √q)) * √q ≤ 1/8 := by
  have hp : 0 < b := by linarith
  refine ⟨lt_min ha (by positivity), ?_⟩
  calc
    _ ≤ 1/(b * √q) * √q := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = 1/b := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hb

/-- For the original update, improve the fixed-decrease cost from 1024
to 512 by using the full Taylor decrease and splitting at √q = 1/6. -/
theorem conservative_policy : Policy conservative 512 64 where
  cost := by norm_num
  scale := by norm_num
  short := by
    intro q r hq hr
    obtain ⟨ha,hc⟩ := capped (a := 1/8) (b := 64) hq (by norm_num) (by norm_num)
    exact ⟨ha, short_of_cap hq hr ha hc⟩
  gain := by
    intro q hq
    have hcap : conservative q ≤ 1/8 := min_le_left _ _
    have hpos : 0 < conservative q := lt_min (by norm_num) (by positivity)
    have hg : (3/4) * conservative q ≤ conservative q * (1-2*conservative q) := by
      linarith only [mul_le_mul_of_nonneg_left hcap hpos.le]
    rcases le_or_gt (1/6) (√q) with hb | hs
    · left
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hq.le)
      have hu : 1/(64 * √q) ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [conservative, min_eq_right hu, ← Real.sq_sqrt hq.le]
      rw [Real.sqrt_sq (by positivity : 0 ≤ √q)]
      field_simp
      linarith only [hb]
    · have hl : 1/12 ≤ conservative q := by
        exact le_min (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith))
      right
      refine ⟨?_, by linarith only [hl, hg]⟩
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg q) hs.le 2
      rw [Real.sq_sqrt hq.le] at h
      linarith only [h]

/-- A quarter step up to √q = 1/2, followed by inverse-root damping.
The fixed-decrease argument already applies from q = 1/8. -/
theorem damping_policy : Policy damping 64 32 where
  cost := by norm_num
  scale := by norm_num
  short := by
    intro q r hq hr
    obtain ⟨ha,hc⟩ := capped (a := 1/4) (b := 8) hq (by norm_num) (by norm_num)
    exact ⟨ha, short_of_cap hq hr ha hc⟩
  gain := by
    intro q hq
    rcases le_or_gt (1/2) (√q) with hb | hs
    · left
      have hu : 1/(8 * √q) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hg : (1/2) * (1/(8 * √q)) ≤ 1/(8 * √q) * (1-2*(1/(8 * √q))) := by
        linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1/(8 * √q))]
      rw [damping, min_eq_right hu]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hq.le)
      rw [← Real.sq_sqrt hq.le, Real.sqrt_sq (by positivity : 0 ≤ √q)]
      field_simp
      linarith only [hb]
    · have hl : 1/4 ≤ 1/(8 * √q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [damping, min_eq_left hl]
      rcases le_total q (1/8) with h | h
      · exact Or.inr ⟨h, by norm_num⟩
      · exact Or.inl (by linarith only [h])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f l : E → ℝ} {g : E → E} {H : E → E → ℝ}
    {x u w : E} {η : ℝ → ℝ}

/-- Local consequences of self-concordance, separated from the choice of solver.
The bounds are only needed for one fixed minimizer `u`. -/
structure LocalModel (K : Set E) (f : E → ℝ) (g : E → E) (H : E → E → ℝ)
    (l : E → ℝ) (u : E) : Prop where
  minimum : ∀ x ∈ K, f u ≤ f x
  stationary : ∀ x ∈ K, g x = 0 → f x ≤ f u
  positive : ∀ x ∈ K, g x ≠ 0 → 0 < l x
  small : ∀ x ∈ K, l x ≤ 1/2 → f x - f u ≤ 2 * l x ^ 2
  taylor : ∀ x ∈ K, ∀ v : E, ∀ a : ℝ, 0 ≤ a → a * H x v ≤ 1/4 →
    x - a • v ∈ K ∧ f (x - a • v) - f x ≤ -a * inner ℝ (g x) v + a^2 * H x v ^ 2

/-- Two certificates for an approximate solve at the point queried. -/
def GoodDirection (g : E → E) (H : E → E → ℝ) (l : E → ℝ) (x w : E) : Prop :=
  g x ≠ 0 → l x ^ 2 / 2 ≤ inner ℝ (g x) w ∧ H x w ^ 2 ≤ 2 * inner ℝ (g x) w

/-- A half-relative error in the local norm suffices. Here `p` is the exact
direction and `R` may be any factor for the quadratic form. -/
theorem good_of_error {R : E →ₗ[ℝ] E} {p : E} (hn : ∀ a, H x a = ‖R a‖)
    (hgrad : ∀ a, inner ℝ (R p) (R a) = inner ℝ (g x) a)
    (hl : l x = ‖R p‖) (he : ‖R (w-p)‖ ≤ l x / 2) : GoodDirection g H l x w := by
  intro _
  have hd := (abs_le.mp (abs_real_inner_le_norm (R p) (R (w-p)))).1
  have hp := hgrad p
  rw [real_inner_self_eq_norm_sq, ← hl] at hp
  rw [hgrad, inner_sub_right, ← hl] at hd
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [map_sub, norm_sub_sq_real, real_inner_comm (R p), hgrad, ← hl] at hs
  constructor
  · have hl' : 0 ≤ l x := hl.symm ▸ norm_nonneg _
    linarith only [hd, hp, mul_le_mul_of_nonneg_left he hl']
  · rw [hn]
    linarith only [hs, sq_nonneg (l x)]

/-- A symmetric approximate inverse between half and twice the exact
inverse supplies both certificates, with no commutation assumption. -/
theorem good_of_sandwich {P B J : E →ₗ[ℝ] E}
    (hn : ∀ a, H x a ^ 2 = inner ℝ (P a) a)
    (hl : l x ^ 2 = inner ℝ (g x) (J (g x)))
    (hi : ∀ a, J (P a) = a) (hj : ∀ a, P (J a) = a)
    (hs : ∀ a b, inner ℝ a (B b) = inner ℝ (B a) b)
    (hlo : ∀ a, inner ℝ a (J a) / 2 ≤ inner ℝ a (B a))
    (hup : ∀ a, inner ℝ a (B a) ≤ 2 * inner ℝ a (J a)) :
    GoodDirection g H l x (B (g x)) := by
  intro _
  refine ⟨by rw [hl]; exact hlo _, ?_⟩
  let z := P (B (g x))
  have hpos (a : E) : 0 ≤ inner ℝ a (B a) := by
    have h := hn (J a)
    rw [hj] at h
    linarith only [hlo a, h, sq_nonneg (H x (J a))]
  have hh := hpos (z - (2:ℝ) • g x)
  have hc : inner ℝ (g x) (B z) = inner ℝ z (B (g x)) := by
    rw [hs, real_inner_comm]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hc] at hh
  have hz : J z = B (g x) := hi _
  have hu := hup z
  rw [hz] at hu
  rw [hn]
  change inner ℝ z (B (g x)) ≤ _
  linarith only [hh, hu]

/-- Leave a stationary point fixed, even if the oracle returns an arbitrary direction. -/
noncomputable def step (η : ℝ → ℝ) (g : E → E) (x w : E) : E :=
  if g x = 0 then x else x - η (inner ℝ (g x) w) • w

theorem LocalModel.progress (m : LocalModel K f g H l u) (policy : Policy η A C)
    (hx : x ∈ K) (hw : GoodDirection g H l x w) :
    step η g x w ∈ K ∧ Progress A C (f x - f u) (f (step η g x w) - f u) := by
  by_cases hz : g x = 0
  · rw [step, ite_eq_left hz]
    have he := le_antisymm (m.stationary x hx hz) (m.minimum x hx)
    exact ⟨hx, Or.inr (by simp [he])⟩
  obtain ⟨hl, hv⟩ := hw hz
  let q := inner ℝ (g x) w
  have hp := m.positive x hx hz
  have hq : 0 < q := lt_of_lt_of_le (by positivity : 0 < l x ^ 2 / 2) hl
  obtain ⟨hη, hstep⟩ := policy.short hq hv
  obtain ⟨hmem, ht⟩ := m.taylor x hx w _ hη.le hstep
  rw [step, ite_eq_right hz]
  refine ⟨hmem, ?_⟩
  change l x ^ 2 / 2 ≤ q at hl
  change H x w ^ 2 ≤ 2*q at hv
  change f (x - η q • w) - f x ≤ -η q * q + η q ^ 2 * H x w ^ 2 at ht
  change Progress A C (f x - f u) (f (x - η q • w) - f u)
  have hd : f (x - η q • w) - f u ≤ f x - f u - η q * (1-2*η q) * q := by
    linarith only [ht, mul_le_mul_of_nonneg_left hv (sq_nonneg (η q))]
  rcases policy.gain hq with hb | ⟨hs, hg⟩
  · exact Or.inl (hd.trans (sub_le_sub_left hb _))
  · have hl' : l x ≤ 1/2 := by nlinarith only [hl, hs, sq_nonneg (l x - 1/2)]
    have hgap := m.small x hx hl'
    have hc : (1/C) * (f x - f u) ≤ η q * (1-2*η q) * q := by
      have : f x - f u ≤ 4*q := by linarith only [hgap,hl]
      have h' := mul_le_mul_of_nonneg_left this (one_div_pos.mpr policy.scale).le
      rw [show 1/C * (4*q) = 4/C * q by ring] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right hg hq.le)
    exact Or.inr ⟨by linarith only [hgap, hl, hs], by linarith only [hd, hc]⟩

/-- A trajectory theorem. The direction may be selected by any solver, and
only the certificates on the first `T` steps are used. -/
theorem LocalModel.rate (m : LocalModel K f g H l u) (policy : Policy η A C)
    {a v : ℕ → E} (hx : a 0 ∈ K)
    (hs : ∀ t < T, a (t+1) = step η g (a t) (v t))
    (hv : ∀ t < T, a t ∈ K → GoodDirection g H l (a t) (v t))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : A * (f (a 0) - f u) + C * log (1/ε) ≤ (T:ℝ)) :
    f (a T) - f u ≤ ε := by
  have h (t : ℕ) (ht : t < T) (ha : a t ∈ K) :
      a (t+1) ∈ K ∧ Progress A C (f (a t) - f u) (f (a (t+1)) - f u) := by
    rw [hs t ht]
    exact m.progress policy ha (hv t ht ha)
  have mem (t : ℕ) (ht : t ≤ T) : a t ∈ K := by
    induction t with
    | zero => exact hx
    | succ t ih => exact (h t ht (ih (by omega))).1
  exact progress_rate (h := fun t => f (a t) - f u) policy.cost policy.scale
    (fun t ht => sub_nonneg.mpr (m.minimum _ (mem t ht)))
    (fun t ht => (h t ht (mem t ht.le)).2) hε h1 hT

end LeanOptimization.Newton
