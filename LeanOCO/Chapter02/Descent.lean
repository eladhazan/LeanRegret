module

public import LeanOCO.Chapter02.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Constrained gradient descent

Hazan, *Introduction to Online Convex Optimization*, §§2.3–2.4.1.
Algorithm 4 starts at Lean index zero. Index T denotes the point after
T projected updates, the book's x_{T+1}. Only the two first-order models
on the feasible domain are used.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The lower quadratic model on a feasible set. At zero curvature
this is the supporting inequality for convex losses. -/
def LowerModelOn (K : Set E) (f : E → ℝ) (g : E → E) (α : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, f x + inner ℝ (g x) (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- Smoothness in the convention of §2.1. -/
def UpperModelOn (K : Set E) (f : E → ℝ) (g : E → E) (β : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + inner ℝ (g x) (y - x) + β / 2 * ‖y - x‖ ^ 2

/-- Algorithm 4 with a supplied projection and an arbitrary step schedule. -/
noncomputable def basicGD (proj g : E → E) (η : ℕ → ℝ) (a : E) : ℕ → E
  | 0 => a
  | t + 1 =>
    let y := basicGD proj g η a t
    proj (y - η t • g y)

/-- A finite projected gradient trajectory. -/
structure IsGDRun (K : Set E) (g : E → E) (η : ℕ → ℝ) (x : ℕ → E) (T : ℕ) : Prop where
  start : x 0 ∈ K
  step : ∀ t < T, IsProjection K (x t - η t • g (x t)) (x (t + 1))

variable {K : Set E} {f : E → ℝ} {g proj : E → E} {α β D : ℝ} {T : ℕ}
  {x : ℕ → E} {a b u : E} {η : ℕ → ℝ}

theorem basicGD_isRun (hp : ∀ y, IsProjection K y (proj y)) (ha : a ∈ K)
    (g : E → E) (η : ℕ → ℝ) (T : ℕ) : IsGDRun K g η (basicGD proj g η a) T := by
  refine ⟨ha, fun t _ => ?_⟩
  rw [basicGD]
  exact hp _

theorem IsGDRun.mem (run : IsGDRun K g η x T) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t + 1, ht => (run.step t ht).mem

/-- A stronger form of (2.4). The weighted residual is retained. -/
theorem IsProjection.model_bound {v : E}
    (hp : IsProjection K (a - (1 / β) • v) b) (hK : Convex ℝ K)
    (hb : 0 < β) (hu : u ∈ K) :
    inner ℝ v (b - a) + β / 2 * ‖b - a‖ ^ 2 + β / 2 * ‖b - u‖ ^ 2 ≤
      inner ℝ v (u - a) + β / 2 * ‖u - a‖ ^ 2 := by
  have he (z : E) : ‖a - (1 / β) • v - z‖ ^ 2 =
      ‖z - a‖ ^ 2 + 2 * (1 / β) * inner ℝ v (z - a) + ((1 / β) * ‖v‖) ^ 2 := by
    rw [show a - (1 / β) • v - z = -((1 / β) • v + (z - a)) by abel,
      norm_neg, norm_add_sq_real, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / β)]
    ring
  have h := hp.pythagorean hK hu
  rw [he, he] at h
  have hs : ‖b - a‖ ^ 2 + 2 * (1 / β) * inner ℝ v (b - a) + ‖b - u‖ ^ 2 ≤
      ‖u - a‖ ^ 2 + 2 * (1 / β) * inner ℝ v (u - a) := by linarith only [h]
  field_simp at hs
  linarith only [hs]

/-- Choose the feasible chord parameter α/β in the quadratic model.
This also covers α = β and gives the contraction 1 − α/β. -/
theorem projected_contraction (hp : IsProjection K (a - (1 / β) • g a) b)
    (hK : Convex ℝ K) (hα : 0 < α) (hαβ : α ≤ β)
    (hl : LowerModelOn K f g α) (hs : UpperModelOn K f g β) (ha : a ∈ K) (hu : u ∈ K) :
    f b - f u ≤ (1 - α / β) * (f a - f u) := by
  have hb := lt_of_lt_of_le hα hαβ
  let r := α / β
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one hb).mpr hαβ
  have hc : a + r • (u - a) ∈ K := by
    rw [show a + r • (u - a) = (1 - r) • a + r • u by
      rw [sub_smul, one_smul, smul_sub]
      abel]
    exact hK ha hu (sub_nonneg.mpr hr') hr (by ring)
  have hq := hp.model_bound hK hb hc
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr] at hq
  have he : β / 2 * (r * ‖u - a‖) ^ 2 = r * (α / 2 * ‖u - a‖ ^ 2) := by
    unfold r
    field_simp
  rw [he] at hq
  have hn : 0 ≤ β / 2 * ‖b - (a + r • (u - a))‖ ^ 2 := by positivity
  change _ ≤ (1 - r) * _
  linarith only [hs a ha b hp.mem, hq, hn, mul_le_mul_of_nonneg_left (hl a ha u hu) hr]

/-- Stronger geometric form of Theorem 2.6. -/
theorem IsGDRun.geometric (run : IsGDRun K g (fun _ => 1 / β) x T)
    (hK : Convex ℝ K) (hα : 0 < α) (hαβ : α ≤ β)
    (hl : LowerModelOn K f g α) (hs : UpperModelOn K f g β) (hu : u ∈ K) :
    f (x T) - f u ≤ (f (x 0) - f u) * (1 - α / β) ^ T := by
  have hb := lt_of_lt_of_le hα hαβ
  have hn := sub_nonneg.mpr ((div_le_one hb).mpr hαβ)
  suffices ∀ t ≤ T, f (x t) - f u ≤ (f (x 0) - f u) * (1 - α / β) ^ t from this T le_rfl
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have h := projected_contraction (run.step t ht) hK hα hαβ hl hs (run.mem t (by omega)) hu
    exact h.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) hn).trans_eq (by rw [pow_succ]; ring))

/-- Theorem 2.6 with γ = α/β and the weaker exponential rate printed
in the text. -/
theorem IsGDRun.exponential (run : IsGDRun K g (fun _ => 1 / β) x T)
    (hK : Convex ℝ K) (hα : 0 < α) (hαβ : α ≤ β)
    (hl : LowerModelOn K f g α) (hs : UpperModelOn K f g β)
    (hu : u ∈ K) (hmin : IsMinOn f K u) :
    f (x T) - f u ≤ (f (x 0) - f u) * Real.exp (-(α / β) * T / 4) := by
  have hb := lt_of_lt_of_le hα hαβ
  refine (run.geometric hK hα hαβ hl hs hu).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hmin run.start))
  rw [show -(α / β) * (T : ℝ) / 4 = T * (-(α / β) / 4) by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hb).mpr hαβ))
  exact le_trans (by linarith only [show 0 ≤ α / β by positivity])
    (Real.add_one_le_exp (-(α / β) / 4))

/-- Regularized objective in Algorithm 5. -/
noncomputable def ridgeObjective (f : E → ℝ) (c : E) (ρ : ℝ) (z : E) : ℝ :=
  f z + ρ / 2 * ‖z - c‖ ^ 2

/-- Adding the quadratic contributes a linear gradient term. -/
noncomputable def ridgeGradient (g : E → E) (c : E) (ρ : ℝ) (z : E) : E :=
  g z + ρ • (z - c)

/-- Algorithm 5 with the step 1/β printed in its algorithm box. -/
noncomputable def ridgeGD (proj g : E → E) (a : E) (β ρ : ℝ) :=
  basicGD proj (ridgeGradient g a ρ) (fun _ => 1 / β) a

variable {c : E} {ρ : ℝ}

/-- The exact change in the first-order remainder. -/
theorem ridge_remainder (f : E → ℝ) (g : E → E) (a b c : E) (ρ : ℝ) :
    ridgeObjective f c ρ b - ridgeObjective f c ρ a -
      inner ℝ (ridgeGradient g c ρ a) (b - a) =
      f b - f a - inner ℝ (g a) (b - a) + ρ / 2 * ‖b - a‖ ^ 2 := by
  unfold ridgeObjective ridgeGradient
  rw [show b - c = a - c + (b - a) by abel, norm_add_sq_real,
    inner_add_left, real_inner_smul_left]
  ring

theorem LowerModelOn.ridge (hl : LowerModelOn K f g 0) (c : E) (ρ : ℝ) :
    LowerModelOn K (ridgeObjective f c ρ) (ridgeGradient g c ρ) ρ := by
  intro a ha b hb
  linarith only [ridge_remainder f g a b c ρ, hl a ha b hb]

theorem UpperModelOn.ridge (hs : UpperModelOn K f g β) (c : E) (ρ : ℝ) :
    UpperModelOn K (ridgeObjective f c ρ) (ridgeGradient g c ρ) (β + ρ) := by
  intro a ha b hb
  linarith only [ridge_remainder f g a b c ρ, hs a ha b hb]

/-- At step 1/β, allow the smoothness of the regularized objective
to be β + ρ. Keep both terms contributed by the extra curvature. -/
theorem projected_excess (hp : IsProjection K (a - (1 / β) • g a) b)
    (hK : Convex ℝ K) (hb : 0 < β)
    (hl : LowerModelOn K f g ρ) (hs : UpperModelOn K f g (β + ρ))
    (ha : a ∈ K) (hu : u ∈ K) :
    f b - f u ≤ (β - ρ) / 2 * ‖a - u‖ ^ 2 - β / 2 * ‖b - u‖ ^ 2 +
      ρ / 2 * ‖b - a‖ ^ 2 := by
  rw [norm_sub_rev a u]
  linarith only [hp.model_bound hK hb hu, hl a ha u hu, hs a ha b hp.mem]

/-- A direct last-iterate estimate for excess smoothness. When ρ ≤ β
the values decrease, and the distance terms telescope. When ρ > β
the last step alone gives the claimed bound. -/
theorem IsGDRun.excess_le (run : IsGDRun K g (fun _ => 1 / β) x T)
    (hK : Convex ℝ K) (hb : 0 < β) (ha : 0 ≤ ρ) (hT : 0 < T)
    (hl : LowerModelOn K f g ρ) (hs : UpperModelOn K f g (β + ρ))
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hu : u ∈ K) :
    f (x T) - f u ≤ β * D ^ 2 / (2 * T) + ρ / 2 * D ^ 2 := by
  have hstep (t : ℕ) (ht : t < T) (z : E) (hz : z ∈ K) :=
    projected_excess (run.step t ht) hK hb hl hs (run.mem t ht.le) hz
  have hdist (t : ℕ) (ht : t < T) :
      ρ / 2 * ‖x (t+1) - x t‖ ^ 2 ≤ ρ / 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hd _ (run.mem _ ht) _ (run.mem _ ht.le)) 2) (by positivity)
  rcases le_total ρ β with hab | hba
  · have hmono (t : ℕ) (ht : t < T) : f (x (t + 1)) ≤ f (x t) := by
      have hh := hstep t ht _ (run.mem t ht.le)
      rw [sub_self, norm_zero] at hh
      linarith only [hh, mul_le_mul_of_nonneg_right hab (sq_nonneg ‖x (t+1) - x t‖)]
    have hlast (s : ℕ) (hst : s ≤ T) : f (x T) ≤ f (x s) := by
      suffices ∀ n, s ≤ n → n ≤ T → f (x n) ≤ f (x s) from this T hst le_rfl
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n _ ih =>
        intro hnt
        exact (hmono n hnt).trans (ih (Nat.le_of_succ_le hnt))
    let P := fun t => β / 2 * ‖x t - u‖ ^ 2
    have htel (t : ℕ) (ht : t < T) :
        f (x T) - f u - ρ / 2 * D ^ 2 ≤ P t - P (t + 1) := by
      unfold P
      linarith only [hlast (t+1) ht, hstep t ht u hu, hdist t ht,
        mul_nonneg ha (sq_nonneg ‖x t - u‖)]
    have hsum := sum_le_sum (s := range T) fun t ht => htel t (mem_range.mp ht)
    rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub' P] at hsum
    have hstart : P 0 ≤ β / 2 * D ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd _ run.start _ hu) 2) (by positivity)
    have hend : 0 ≤ P T := by unfold P; positivity
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 2 * (T : ℝ))]
    linarith only [hsum, hstart, hend]
  · have ht : T - 1 < T := by omega
    have h := hstep (T-1) ht u hu
    have he := hdist (T-1) ht
    rw [Nat.sub_add_cancel hT] at h he
    linarith only [he, h, mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg ‖x (T-1) - u‖),
      mul_nonneg hb.le (sq_nonneg ‖x T - u‖), show 0 ≤ β * D ^ 2 / (2 * T) by positivity]

/-- Algorithm 5 at arbitrary nonnegative regularization. Taking ρ = 0
also gives the O(1/T) last-iterate rate of ordinary projected descent. -/
theorem ridgeGD_bound (hp : ∀ y, IsProjection K y (proj y))
    (hK : Convex ℝ K) (hb : 0 < β) (hρ : 0 ≤ ρ) (hT : 0 < T)
    (hl : LowerModelOn K f g 0) (hs : UpperModelOn K f g β)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (ha : a ∈ K) (hu : u ∈ K) :
    f (ridgeGD proj g a β ρ T) - f u ≤ β * D ^ 2 / (2 * T) + ρ * D ^ 2 := by
  have run := basicGD_isRun hp ha (ridgeGradient g a ρ) (fun _ => 1 / β) T
  have h := run.excess_le hK hb hρ hT (hl.ridge a ρ) (hs.ridge a ρ) hd hu
  have hd' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd u hu a ha) 2) hρ
  have hn := mul_nonneg hρ (sq_nonneg ‖ridgeGD proj g a β ρ T - a‖)
  unfold ridgeObjective at h
  unfold ridgeGD at hn ⊢
  linarith only [h, hd', hn]

/-- Regularization strength printed in Lemma 2.7. -/
noncomputable def ridgeStrength (β D : ℝ) (T : ℕ) : ℝ :=
  β * Real.log T / (D ^ 2 * T)

/-- Lemma 2.7, with constants displayed. The T-th update gives the
book's x_{T+1}. This estimate uses 1/β, even though the augmented
smoothness constant is larger. -/
theorem ridgeGD_rate (hp : ∀ y, IsProjection K y (proj y))
    (hK : Convex ℝ K) (hb : 0 < β) (hD : 0 < D) (hT : 0 < T)
    (hl : LowerModelOn K f g 0) (hs : UpperModelOn K f g β)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (ha : a ∈ K) (hu : u ∈ K) :
    f (ridgeGD proj g a β (ridgeStrength β D T) T) - f u ≤
      β * (D ^ 2 / 2 + Real.log T) / T := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast hT)
  have hr : 0 ≤ ridgeStrength β D T := by unfold ridgeStrength; positivity
  refine (ridgeGD_bound hp hK hb hr hT hl hs hd ha hu).trans_eq ?_
  unfold ridgeStrength
  field_simp

/-- A uniform constant in the stated O(β log(T)/T) bound for T ≥ 2. -/
theorem ridgeGD_rate_log (hp : ∀ y, IsProjection K y (proj y))
    (hK : Convex ℝ K) (hb : 0 < β) (hD : 0 < D) (hT : 2 ≤ T)
    (hl : LowerModelOn K f g 0) (hs : UpperModelOn K f g β)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (ha : a ∈ K) (hu : u ∈ K) :
    f (ridgeGD proj g a β (ridgeStrength β D T) T) - f u ≤
      (D ^ 2 + 1) * (β * Real.log T / T) := by
  have ht : 0 < T := by omega
  have ht' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hl2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hl2
  have hlog : (1 : ℝ) / 2 ≤ Real.log T := by
    linarith only [hl2, Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht']
  refine (ridgeGD_rate hp hK hb hD ht hl hs hd ha hu).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ β * D ^ 2 by positivity)]

/-- Tune the ridge for a reduction via geometric contraction. -/
noncomputable def contractionRidge (β : ℝ) (T : ℕ) : ℝ :=
  2 * β * Real.log T / T

private theorem contractionRidge_factor (hb : 0 < β) (hT : 2 ≤ T)
    (he : ρ = contractionRidge β T) :
    0 < ρ ∧ (1 - ρ / (β + ρ)) ^ T ≤ 1 / (T : ℝ) := by
  have ht : 1 < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have ht' : 0 < (T : ℝ) := by linarith
  have hlog := Real.log_pos ht
  have hρ : 0 < ρ := by rw [he, contractionRidge]; positivity
  have hbound : 2 * Real.log T ≤ T := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < T / 2 by positivity)
    rw [Real.log_div ht'.ne' (by norm_num)] at hh
    linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hle : ρ ≤ β := by
    rw [he, contractionRidge, div_le_iff₀ ht']
    linarith only [mul_le_mul_of_nonneg_left hbound hb.le]
  have hratio : Real.log T / T ≤ ρ / (β + ρ) := by
    calc
      _ = ρ / (2 * β) := by rw [he, contractionRidge]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hρ.le (by positivity) (by linarith only [hle])
  have hr : ρ / (β + ρ) ≤ 1 :=
    (div_le_one (by positivity : 0 < β + ρ)).mpr (by linarith only [hb])
  refine ⟨hρ, ?_⟩
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hr)
    (show 1 - ρ / (β + ρ) ≤ Real.exp (-(Real.log T / T)) by
      linarith only [hratio, Real.add_one_le_exp (-(Real.log T / T))]) T
  rw [← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ ht'.ne',
    Real.exp_neg, Real.exp_log ht'] at hh
  simpa only [one_div] using hh

/-- An alternative to the excess-smoothness argument for Lemma 2.7.
Use the reciprocal of the smoothness of the regularized objective.
The estimate only requires a bound on the initial distance. -/
theorem ridgeGD_contraction_rate (hp : ∀ y, IsProjection K y (proj y))
    (hK : Convex ℝ K) (hb : 0 < β) (hT : 2 ≤ T)
    (hl : LowerModelOn K f g 0) (hs : UpperModelOn K f g β)
    (ha : a ∈ K) (hu : u ∈ K) (hmin : IsMinOn f K u) (hd : ‖u - a‖ ≤ D) :
    let r := contractionRidge β T
    f (ridgeGD proj g a (β + r) r T) - f u ≤
      (f a - f u) / T + β * D ^ 2 * Real.log T / T := by
  let r := contractionRidge β T
  obtain ⟨hr, hpow⟩ := contractionRidge_factor hb hT (show r = contractionRidge β T from rfl)
  let y := basicGD proj (ridgeGradient g a r) (fun _ => 1 / (β + r)) a
  change f (y T) - f u ≤ _
  have run : IsGDRun K (ridgeGradient g a r) (fun _ => 1 / (β + r)) y T :=
    basicGD_isRun hp ha _ _ T
  have h := run.geometric hK hr (show r ≤ β + r by linarith only [hb])
    (hl.ridge a r) (hs.ridge a r) hu
  have hy : y 0 = a := by unfold y; rw [basicGD]
  rw [hy] at h
  have hinit : ridgeObjective f a r a - ridgeObjective f a r u ≤ f a - f u := by
    unfold ridgeObjective
    rw [sub_self, norm_zero]
    linarith only [mul_nonneg hr.le (sq_nonneg ‖u - a‖)]
  have hn := sub_nonneg.mpr ((div_le_one (show 0 < β + r by positivity)).mpr
    (show r ≤ β + r by linarith only [hb]))
  have hfinal := h.trans (mul_le_mul hinit hpow (pow_nonneg hn T)
    (sub_nonneg.mpr (show f u ≤ f a from hmin ha)))
  have hpen := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (show 0 ≤ r / 2 by positivity)
  have hcost : r / 2 * D ^ 2 = β * D ^ 2 * Real.log T / T := by
    unfold r contractionRidge
    ring
  unfold ridgeObjective at hfinal
  rw [← hcost]
  rw [← mul_div_assoc, mul_one] at hfinal
  linarith only [hfinal, hpen, mul_nonneg hr.le (sq_nonneg ‖y T - a‖)]

end LeanOCO.Chapter02
