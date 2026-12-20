module

public import OCOSolutions.Triangle

@[expose] public section

/-!
# Exercise 6.2. Sequential information from triangular discounts

The two intervals in the scalar observation have identical conditional laws
in both environments. Their relative entropy is therefore a coin entropy.
We use its variational inequality for a binary test: sample one coordinate
from a future play and give it score 2/3 if it is arm i, 2 otherwise.
The proof iterates the inequality over adaptive observations, avoiding any
need to construct a density for the learner's initial random seed.
-/

open MeasureTheory Set Finset
open OCOSolutions.Transport (noise)
open OCOSolutions.SimplexBandit (Player unit)
open OCOSolutions.Triangle

noncomputable section
set_option autoImplicit false
namespace OCOSolutions.EntropyCoin

private theorem interval_bound {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ B) (l r : ℝ) : IntervalIntegrable f volume l r := by
  rw [intervalIntegrable_iff, IntegrableOn, uIoc]
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

private theorem variational_half (f : ℝ → ℝ) {l r C p : ℝ} (h : r-l = 1/2)
    (hC : 0 < C) (hp : 0 < p) (hf : ∀ z, 0 < f z)
    (hi : IntervalIntegrable f volume l r)
    (hj : IntervalIntegrable (fun z => Real.log (f z)) volume l r) :
    p * (∫ z in l..r, Real.log (f z)) ≤
      (∫ z in l..r, f z) / C + p/2 * (Real.log p + Real.log C - 1) := by
  have hconst : IntervalIntegrable
      (fun _ => p * (Real.log p + Real.log C - 1)) volume l r :=
    intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on (by linarith : l ≤ r) (hj.const_mul p)
    ((hi.div_const C).add hconst) (fun z _ => by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hf z) (mul_pos hp hC))
      rw [Real.log_div (hf z).ne' (mul_pos hp hC).ne', Real.log_mul hp.ne' hC.ne'] at hlog
      have he : p * (f z / (p*C)) = f z / C := by field_simp
      linarith only [he, mul_le_mul_of_nonneg_left hlog hp.le])
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi.div_const C) hconst,
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, h] at hm
  linarith only [hm]

private theorem score_log_bound {z : ℝ} (hz : 2/3 ≤ z ∧ z ≤ 2) :
    |Real.log z| ≤ 1 := by
  have hp : 0 < z := by linarith [hz.1]
  apply abs_le.mpr
  constructor
  · have h₀ : z⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      linarith [hz.1]
    have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h₁
    linarith
  · linarith only [Real.log_le_sub_one_of_pos hp, hz.2]

/-- The variational relative-entropy inequality for one observation. -/
theorem coin_variational (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ z, 2/3 ≤ f z ∧ f z ≤ 2) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1/2) :
    (∫ y, Real.log (f y) ∂noise) ≤
      Real.log (∫ z, f (z - a * min z (1-z)) ∂noise) + a^2 := by
  let h := fun z : ℝ => z - a * min z (1-z)
  let g := f ∘ h
  have hg : Measurable g := hf.comp (show Continuous h by unfold h; fun_prop).measurable
  have hpos (z) : 0 < f z := by linarith [(hb z).1]
  have hlog (z) := score_log_bound (hb z)
  have ig := interval_bound hg (B := 2) (fun z => by
    change |f (h z)| ≤ 2
    rw [abs_of_pos (hpos _)]; exact (hb _).2)
  have il := interval_bound hf.log hlog
  have ij := interval_bound hg.log (fun z => hlog (h z))
  let C := ∫ z, g z ∂noise
  have hC : 0 < C := by
    have hle : (∫ _ : ℝ, (2:ℝ)/3 ∂noise) ≤ C :=
      integral_mono (integrable_const _) (ig 0 1).1 (fun z => (hb (h z)).1)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (by norm_num) hle
  have hl := variational_half g (l := 0) (r := 1/2) (by norm_num) hC
    (show 0 < 1-a by linarith [ha.2]) (fun z => hpos (h z)) (ig _ _) (ij _ _)
  have hr := variational_half g (l := 1/2) (r := 1) (by norm_num) hC
    (show 0 < 1+a by linarith [ha.1]) (fun z => hpos (h z)) (ig _ _) (ij _ _)
  have hsum : (∫ z in (0:ℝ)..1/2, g z) / C + (∫ z in (1/2:ℝ)..1, g z) / C = 1 := by
    rw [← add_div, intervalIntegral.integral_add_adjacent_intervals (ig _ _) (ig _ _),
        intervalIntegral.integral_of_le zero_le_one]
    exact div_self hC.ne'
  have hs : (∫ y, Real.log (f y) ∂noise) =
      (1-a) * (∫ z in (0:ℝ)..1/2, Real.log (g z)) +
      (1+a) * (∫ z in (1/2:ℝ)..1, Real.log (g z)) := by
    rw [noise, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals
          (il 0 ((1-a)/2)) (il _ _)]
    exact congrArg₂ (· + ·) (Coin.coin_left (fun z => Real.log (f z)) a).symm
      (Coin.coin_right (fun z => Real.log (f z)) a).symm
  rw [hs]
  change _ ≤ Real.log C + a^2
  linarith only [hl, hr, hsum, Coin.coin_kl a ha]

private theorem score_chord {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    Real.log 2 - Real.log 3 * p ≤ Real.log (2 - 4/3 * p) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num) (show (2:ℝ)/3 ∈ Set.Ioi (0:ℝ) by norm_num)
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1-p)*2 + p*(2/3) = 2 - 4/3*p by ring,
      Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)] at h
  linarith only [h]

variable {S : Type*} [MeasurableSpace S] {d : ℕ}
variable (P : Player S d) (i : Fin d) (ε : ℝ)

/-- For the binary test at round r+1, the expected log score under the null
is at most the log of the expected score under the alternative, plus the
accumulated information budget before that round. Conditional evidence
is charged to the null play and hence does not depend on the hidden arm
through previous observations. -/
theorem entropy_forecast (he : 0 ≤ ε ∧ ε ≤ 1/2) (r : ℕ) (s : S) :
    Real.log 2 - Real.log 3 * forecast P i 0 r s ≤
      Real.log (2 - 4/3 * forecast P i ε r s) + ε^2 * mass P i 0 r s := by
  induction r generalizing s with
  | zero =>
    simp only [forecast, mass, mul_zero, add_zero]
    exact score_chord ⟨P.nonneg s i, unit P i s⟩
  | succ r ih =>
    let a := ε * P.play s i
    have ha : 0 ≤ a ∧ a ≤ 1/2 :=
      ⟨mul_nonneg he.1 (P.nonneg _ _), (mul_le_of_le_one_right he.1 (unit P i s)).trans he.2⟩
    have ha' : a^2 ≤ ε^2 * P.play s i := by
      unfold a
      rw [mul_pow]
      rw [sq (P.play s i)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (P.nonneg _ _) (unit P i s)) (sq_nonneg ε)
    let g := fun (y : ℝ) => 2 - 4/3 * forecast P i ε r (P.update s y)
    have hu : Measurable (P.update s) :=
      P.hu.comp (measurable_const.prodMk measurable_id)
    have hg : Measurable g := measurable_const.sub
      (measurable_const.mul ((forecast_meas P i ε r).comp hu))
    have hb (y : ℝ) : 2/3 ≤ g y ∧ g y ≤ 2 := by
      unfold g
      obtain ⟨h₀,h₁⟩ := forecast_bounds P i ε r (P.update s y)
      constructor <;> linarith
    have hk := coin_variational g hg hb a ha
    have hil : Integrable (fun y => Real.log (g y)) noise :=
      Integrable.of_bound hg.log.aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact score_log_bound (hb z))
    have hi (η : ℝ) : Integrable (fun z => forecast P i η r (follow P i η s z)) noise := by
      have hm : Measurable (follow P i η s) :=
        (follow_meas P i η).comp (measurable_const.prodMk measurable_id)
      apply Integrable.of_bound ((forecast_meas P i η r).comp hm).aestronglyMeasurable 1
      exact ae_of_all _ fun z => by
        rw [Function.comp_apply, Real.norm_of_nonneg (forecast_bounds P i η r _).1]
        exact (forecast_bounds P i η r _).2
    have h0 := hi 0
    simp only [follow, zero_mul, sub_zero] at h0
    have hm : Integrable (fun z => mass P i 0 r (P.update s z)) noise := mass_int P i 0 r hu
    have hj := integral_mono
      ((integrable_const (Real.log 2)).sub (h0.const_mul (Real.log 3)))
      (hil.add (hm.const_mul (ε^2))) (fun z => ih (P.update s z))
    simp only [Pi.add_apply, Pi.sub_apply] at hj
    rw [integral_sub (integrable_const _) (h0.const_mul _),
      integral_add hil (hm.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul] at hj
    change (∫ y, Real.log (g y) ∂noise) ≤
      Real.log (∫ z, 2 - 4/3 * forecast P i ε r (follow P i ε s z) ∂noise) + a^2 at hk
    rw [integral_sub (integrable_const _) ((hi ε).const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hk
    rw [forecast, forecast, mass]
    simp only [follow, zero_mul, sub_zero] at hk ⊢
    linarith only [hj, hk, ha']

/-- Sum over test rounds. The same total null mass bounds each prefix,
giving the information term T ε² times expected total null mass. -/
theorem entropy_mass (he : 0 ≤ ε ∧ ε ≤ 1/2) (t : ℕ) (s : S) :
    (t:ℝ) * Real.log 2 - Real.log 3 * mass P i 0 t s ≤
      (t:ℝ) - 4/3 * mass P i ε t s + t * ε^2 * mass P i 0 t s := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    have hb := forecast_bounds P i ε t s
    have h₀ := (forecast_bounds P i 0 t s).1
    have hx := Real.log_le_sub_one_of_pos
      (show 0 < 2 - 4/3 * forecast P i ε t s by linarith [hb.2])
    have h := entropy_forecast P i ε he t s
    simp only [mass_last, Nat.cast_succ]
    linarith only [ih, hx, h, mul_nonneg
      (show 0 ≤ ((t:ℝ) + 1) * ε^2 by positivity) h₀]

theorem null_total (t : ℕ) (s : S) : ∑ j, mass P j 0 t s = t := by
  induction t generalizing s with
  | zero => simp [mass]
  | succ t ih =>
    simp only [mass, follow, zero_mul, sub_zero, sum_add_distrib, P.total]
    have hm : Measurable (P.update s) :=
      P.hu.comp (measurable_const.prodMk measurable_id)
    rw [← integral_finsetSum _ (fun j _ => mass_int P j 0 t hm)]
    simp only [ih, integral_const, probReal_univ, one_smul, Nat.cast_succ, add_comm]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Some coordinate is visited at most t/d in expectation under the null. -/
theorem null_light_arm (hd : 2 ≤ d) (t : ℕ) (s : Ω → S) (hs : Measurable s) :
    ∃ j, (d:ℝ) * (∫ ω, mass P j 0 t (s ω) ∂μ) ≤ t := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hne (fun j _ => h j)
  rw [← mul_sum, ← integral_finsetSum _ (fun j _ => mass_int P j 0 t hs)] at hh
  simp [null_total] at hh

private theorem log_separation : 1/8 ≤ Real.log 2 - Real.log 3 / 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 / (2 * 2) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
  linarith only [h]

/-- Seed averaging with an arm chosen in the null experiment. The binary
test forces an entropy cost at least 1/8 at 3/4 alternative mass, whereas
the total available entropy is at most 1/9. -/
theorem entropy_light_arm (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t)
    (he : 0 ≤ ε ∧ ε ≤ 1/2) (htune : 9 * ε^2 * t ≤ d)
    (s : Ω → S) (hs : Measurable s) :
    ∃ j, (∫ ω, mass P j ε t (s ω) ∂μ) < 3/4 * t := by
  obtain ⟨j, hj⟩ := null_light_arm P μ hd t s hs
  refine ⟨j, ?_⟩
  have h₀ := mass_int P j 0 t (μ := μ) hs
  have h₁ := mass_int P j ε t (μ := μ) hs
  have hsub : Integrable (fun ω => (t:ℝ) - 4/3 * mass P j ε t (s ω)) μ :=
    (integrable_const _).sub (h₁.const_mul _)
  have h : (∫ ω, (t:ℝ) * Real.log 2 - Real.log 3 * mass P j 0 t (s ω) ∂μ) ≤
      ∫ ω, (t:ℝ) - 4/3 * mass P j ε t (s ω) + t * ε^2 * mass P j 0 t (s ω) ∂μ :=
    integral_mono ((integrable_const _).sub (h₀.const_mul _))
      (((integrable_const _).sub (h₁.const_mul _)).add (h₀.const_mul _))
      (fun ω => entropy_mass P j ε he t (s ω))
  rw [integral_sub (integrable_const _) (h₀.const_mul _),
    integral_add hsub (h₀.const_mul _),
    integral_sub (integrable_const _) (h₁.const_mul _)] at h
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have hn : 0 ≤ ∫ ω, mass P j 0 t (s ω) ∂μ :=
    integral_nonneg fun ω => (mass_bounds P j 0 t _).1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hb := (mul_le_mul_of_nonneg_right hd' hn).trans hj
  have hc := (mul_le_mul_of_nonneg_right htune hn).trans hj
  have ht' : (0:ℝ) < t := by positivity
  linarith only [h, ht', hc, mul_le_mul_of_nonneg_left hb (Real.log_nonneg (show 1 ≤ (3:ℝ) by norm_num)),
    mul_le_mul_of_nonneg_left log_separation ht'.le]

/-- One oblivious sequence forces the stated regret against arm i, which
minimizes every loss separately. The bound becomes √(dT)/48 for T ≥ d. -/
theorem entropy_lower_bound (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t)
    (s : Ω → S) (hs : Measurable s) :
    ∃ (j : Fin d) (η : ℝ) (zs : List ℝ), zs.length = t ∧
      (∀ z ∈ zs, ∀ k, 0 ≤ loss j η z j ∧ loss j η z j ≤ loss j η z k ∧ loss j η z k ≤ 1) ∧
      Real.sqrt ((min t d : ℕ) * (t:ℝ)) / 48 <
        ∫ ω, regret P j η zs (s ω) ∂μ := by
  let n : ℝ := ↑(min t d : ℕ)
  have hn : 0 < n := by unfold n; positivity
  have hnt : n ≤ (t:ℝ) := by unfold n; exact_mod_cast min_le_left t d
  have hnd : n ≤ (d:ℝ) := by unfold n; exact_mod_cast min_le_right t d
  have ht' : (0:ℝ) < t := by positivity
  let η := Real.sqrt n / (3 * Real.sqrt t)
  have hpos : 0 < η := by unfold η; positivity
  have he : 0 ≤ η ∧ η ≤ 1/2 := by
    refine ⟨hpos.le, ?_⟩
    unfold η
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.sqrt_nonneg (t:ℝ), Real.sqrt_le_sqrt hnt]
  have htune : 9 * η^2 * t ≤ d := by
    unfold η
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt ht'.le]
    field_simp
    linarith
  obtain ⟨j, hM⟩ := entropy_light_arm P η μ hd t ht he htune s hs
  have hx : Real.sqrt (n*t) / 48 = η * t / 16 := by
    rw [Real.sqrt_mul hn.le]
    unfold η
    field_simp
    nlinarith [Real.sq_sqrt ht'.le]
  by_contra! h
  have hb := average_le P j η μ t s hs (Real.sqrt (n*t) / 48) (fun zs hlen hz =>
    h j η zs hlen (fun z hm => admissible j η he (hz z hm)))
  rw [hx] at hb
  nlinarith only [mul_lt_mul_of_pos_left hM hpos, hb]

end OCOSolutions.EntropyCoin
