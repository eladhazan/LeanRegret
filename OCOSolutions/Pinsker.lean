module

public import OCOSolutions.EntropyCoin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

open MeasureTheory Set Real
open OCOSolutions.Transport (noise)
open OCOSolutions.SimplexBandit (Player unit)
open OCOSolutions.Triangle
open OCOSolutions.EntropyCoin

noncomputable section
set_option autoImplicit false
namespace OCOSolutions.Pinsker

/-- Bernoulli Hoeffding lemma. The second derivative of the log moment
generating function is the variance of a tilted coin, hence at most 1/4. -/
theorem log_affine {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hr : 0 ≤ r) :
    log (1-p+p*exp (-r)) ≤ -r*p+r^2/8 := by
  let A := fun t : ℝ => p * exp (-t)
  let B := fun t => 1-p+A t
  have hb (t : ℝ) : 0 < B t := by
    unfold B A
    by_cases e : p = 0
    · simp [e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2)
      (mul_pos (lt_of_le_of_ne hp.1 (Ne.symm e)) (exp_pos _))
  have da (t : ℝ) : HasDerivAt A (-(A t)) t := by
    simpa [A] using ((hasDerivAt_id' t).neg.exp.const_mul p)
  have db (t : ℝ) : HasDerivAt B (-(A t)) t := (da t).const_add _
  let m := fun t => t/4 + A t / B t
  have dm (t) : HasDerivAt m (1/4 + (-A t * B t - A t * -A t)/B t^2) t :=
    ((hasDerivAt_id' t).div_const 4).add ((da t).div (db t) (hb t).ne')
  have hm : Monotone m := by
    apply monotone_of_deriv_nonneg (fun t => (dm t).differentiableAt)
    intro t
    rw [(dm t).deriv]
    have ht := hb t
    field_simp
    linarith only [sq_nonneg (B t - 2*A t)]
  let f := fun t => -t*p + t^2/8 - log (B t)
  have df (t) : HasDerivAt f (m t - p) t := by
    have h := (((hasDerivAt_id' t).neg.mul_const p).add
      (((hasDerivAt_id' t).pow 2).div_const 8)).sub ((db t).log (hb t).ne')
    convert h using 1
    unfold m
    simp
    ring
  have hf : MonotoneOn f (Ici 0) := by
    have hdiff : Differentiable ℝ f := fun t => (df t).differentiableAt
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro t ht
    rw [(df t).deriv, sub_nonneg]
    have hzero : m 0 = p := by simp [m, A, B]
    exact hzero ▸ hm (show 0 ≤ t from interior_subset ht)
  have h := hf (show (0:ℝ) ∈ Ici 0 by simp) hr hr
  have hzero : f 0 = 0 := by simp [f, A, B]
  rw [hzero] at h
  exact sub_nonneg.mp h

/-- The affine score at test probability p is 2 times the Bernoulli
moment generating function at -r. Its ratio is at most e < 3 for r ≤ 1. -/
def score (r p : ℝ) := 2 * (1 - p + p * exp (-r))

private theorem score_bounds {r p : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hp : 0 ≤ p ∧ p ≤ 1) : 2/3 ≤ score r p ∧ score r p ≤ 2 := by
  have hlo : 1/3 ≤ exp (-r) := by
    rw [exp_neg, one_div, inv_le_inv₀ (by norm_num) (exp_pos _)]
    exact (exp_le_exp.mpr hr.2).trans exp_one_lt_three.le
  have hu : exp (-r) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hr.1)
  unfold score
  constructor <;> linarith [hp.2, mul_le_mul_of_nonneg_left hlo hp.1,
      mul_le_mul_of_nonneg_left hu hp.1]

private theorem chord (r : ℝ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    log 2 - r * p ≤ log (score r p) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show 2*exp (-r) ∈ Set.Ioi (0:ℝ) by rw [Set.mem_Ioi]; positivity)
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1-p)*2 + p*(2*exp (-r)) = score r p by unfold score; ring,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne', log_exp] at h
  linarith only [h]

private theorem log_score_int {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ z, 2/3 ≤ g z ∧ g z ≤ 2) :
    Integrable (fun z => log (g z)) noise := by
  apply Integrable.of_bound hg.log.aestronglyMeasurable 1
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hp : 0 < g z := by linarith [(hb z).1]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hl : (g z)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith [(hb z).1]
  constructor <;> linarith [Real.log_le_sub_one_of_pos hp, (hb z).2]

variable {S : Type*} [MeasurableSpace S] {d : ℕ} {ε r : ℝ}
variable (P : Player S d) (i : Fin d)

private theorem forecast_int (ε : ℝ) (t : ℕ) {v : ℝ → S} (hv : Measurable v) :
    Integrable (fun z => forecast P i ε t (v z)) noise := by
  apply Integrable.of_bound ((forecast_meas P i ε t).comp hv).aestronglyMeasurable 1
  exact ae_of_all _ fun z => by
    rw [Function.comp_apply, Real.norm_of_nonneg (forecast_bounds P i ε t _).1]
    exact (forecast_bounds P i ε t _).2

private theorem score_integral (r : ℝ) {g : ℝ → ℝ} (hg : Integrable g noise) :
    (∫ z, score r (g z) ∂noise) = score r (∫ z, g z ∂noise) := by
  unfold score
  have h : Integrable (fun z => 1 - g z) noise := (integrable_const _).sub hg
  rw [integral_const_mul, integral_add h (hg.mul_const _),
    integral_sub (integrable_const _) hg, integral_mul_const, integral_const, probReal_univ, one_smul]

private theorem score_forecast (he : 0 ≤ ε ∧ ε ≤ 1/2) (hr : r ∈ Icc (0:ℝ) 1) (t : ℕ) (s : S) :
    log 2 - r * forecast P i 0 t s ≤
      log (score r (forecast P i ε t s)) + ε^2 * mass P i 0 t s := by
  induction t generalizing s with
  | zero =>
    simp only [forecast, mass, mul_zero, add_zero]
    exact chord r ⟨P.nonneg s i, unit P i s⟩
  | succ t ih =>
    let a := ε * P.play s i
    have ha : 0 ≤ a ∧ a ≤ 1/2 :=
      ⟨mul_nonneg he.1 (P.nonneg _ _), (mul_le_of_le_one_right he.1 (unit P i s)).trans he.2⟩
    have ha' : a^2 ≤ ε^2 * P.play s i := by
      unfold a
      rw [mul_pow, sq (P.play s i)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (P.nonneg _ _) (unit P i s)) (sq_nonneg ε)
    let g := fun (y : ℝ) => score r (forecast P i ε t (P.update s y))
    have hu : Measurable (P.update s) := P.hu.comp (measurable_const.prodMk measurable_id)
    have hg : Measurable g := by
      have h := (forecast_meas P i ε t).comp hu
      exact measurable_const.mul ((measurable_const.sub h).add (h.mul measurable_const))
    have hb (y : ℝ) : 2/3 ≤ g y ∧ g y ≤ 2 := score_bounds hr (forecast_bounds P i ε t _)
    have hk := coin_variational g hg hb a ha
    have hil := log_score_int hg hb
    have hm : Integrable (fun z => mass P i 0 t (P.update s z)) noise := mass_int P i 0 t hu
    have h0 := forecast_int P i 0 t hu
    have hj := integral_mono
      ((integrable_const (log 2)).sub (h0.const_mul r))
      (hil.add (hm.const_mul (ε^2))) (fun z => ih (P.update s z))
    simp only [Pi.add_apply, Pi.sub_apply] at hj
    rw [integral_sub (integrable_const _) (h0.const_mul _),
      integral_add hil (hm.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hj
    have hv : Measurable (follow P i ε s) :=
      (follow_meas P i ε).comp (measurable_const.prodMk measurable_id)
    change (∫ y, log (g y) ∂noise) ≤
      log (∫ z, score r (forecast P i ε t (follow P i ε s z)) ∂noise) + a^2 at hk
    rw [score_integral r (forecast_int P i ε t hv)] at hk
    rw [forecast, forecast, mass]
    simp only [follow, zero_mul, sub_zero] at hk ⊢
    linarith only [hj, hk, ha']

/-- The tilted test bounds the change in expected mass for any tilt up to one. -/
theorem tilted_mass (he : 0 ≤ ε ∧ ε ≤ 1/2) (hr : r ∈ Icc (0:ℝ) 1) (t : ℕ) (s : S) :
    r * (mass P i ε t s - mass P i 0 t s) ≤
      t * (r^2 / 8 + ε^2 * mass P i 0 t s) := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    have h := score_forecast P i he hr t s
    have hx := log_affine (forecast_bounds P i ε t s) hr.1
    have hb := (score_bounds hr (forecast_bounds P i ε t s)).1
    unfold score at h hb
    rw [log_mul (by norm_num) (ne_of_gt (by linarith only [hb]))] at h
    simp only [mass_last, Nat.cast_succ]
    linarith only [ih, h, hx, mul_nonneg
      (show 0 ≤ ((t:ℝ) + 1) * ε^2 by positivity) (forecast_bounds P i 0 t s).1]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Pinsker's square-root bound for a mass test in the triangular model.
D is any upper bound on the sum of the one-step information charges.
The range D≤1/8 ensures that the optimal tilt is at most one. -/
theorem mass_shift (he : 0 ≤ ε ∧ ε ≤ 1/2) (t : ℕ) (s : Ω → S) (hs : Measurable s)
    {D : ℝ} (hD : 0 < D) (hsmall : D ≤ 1/8)
    (hcost : ε^2 * (∫ ω, mass P i 0 t (s ω) ∂μ) ≤ D) :
    (∫ ω, mass P i ε t (s ω) ∂μ) ≤
      (∫ ω, mass P i 0 t (s ω) ∂μ) + t * Real.sqrt (D/2) := by
  let c := Real.sqrt (D/2)
  have hc : 0 < c := by unfold c; positivity
  have hsqr : c^2 = D/2 := Real.sq_sqrt (by positivity)
  have hr : 4*c ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · nlinarith
  have h₀ := mass_int P i 0 t (μ := μ) hs
  have h₁ := mass_int P i ε t (μ := μ) hs
  have hu : Integrable (fun ω => mass P i ε t (s ω) - mass P i 0 t (s ω)) μ := h₁.sub h₀
  have hv : Integrable (fun ω => (4*c)^2/8 + ε^2 * mass P i 0 t (s ω)) μ :=
    (integrable_const _).add (h₀.const_mul _)
  have h := integral_mono (hu.const_mul (4*c)) (hv.const_mul (t:ℝ))
    (fun ω => tilted_mass P i he hr t (s ω))
  rw [integral_const_mul, integral_sub h₁ h₀, integral_const_mul,
    integral_add (integrable_const _) (h₀.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  apply le_of_mul_le_mul_left _ hc
  change c * _ ≤ c * (_ + (t:ℝ) * c)
  have ht : (0:ℝ) ≤ t := by positivity
  linarith only [h, mul_le_mul_of_nonneg_left hcost ht, congrArg (fun u : ℝ => (t:ℝ)*u) hsqr]

/-- The null-light arm comparison in the guide, including the square root. -/
theorem arm_bound (he : 0 ≤ ε ∧ ε ≤ 1/2) (hd : 2 ≤ d)
    (t : ℕ) (htune : 9 * ε^2 * t ≤ d) (s : Ω → S) (hs : Measurable s) :
    ∃ j, (∫ ω, mass P j ε t (s ω) ∂μ) ≤ (1/2 + Real.sqrt (1/18)) * t := by
  obtain ⟨j, hj⟩ := null_light_arm P μ hd t s hs
  have hn : 0 ≤ ∫ ω, mass P j 0 t (s ω) ∂μ := integral_nonneg fun ω => (mass_bounds P j 0 t _).1
  have hb := (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ d by exact_mod_cast hd) hn).trans hj
  have hc : ε^2 * (∫ ω, mass P j 0 t (s ω) ∂μ) ≤ 1/9 := by
    have hd' : (0:ℝ) < d := by positivity
    apply le_of_mul_le_mul_left _ hd'
    linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg ε), htune]
  have h := mass_shift P j μ he t s hs (by norm_num) (by norm_num) hc
  rw [show (1:ℝ)/9/2 = 1/18 by norm_num] at h
  exact ⟨j, by linarith only [hb, h]⟩

end OCOSolutions.Pinsker
