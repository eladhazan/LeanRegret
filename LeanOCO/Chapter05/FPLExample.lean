module

public import LeanOCO.Chapter05.FPLSharp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Translation sensitivity and the optimized FPL bound

Two checks on §5.5, pp. 84–85. The unit interval already needs L = 2.
Uniform noise on [-100, 0) has sensitivity 1/50 and forces first-round
regret 1 on the unit interval. The optimized display in Theorem 5.8
would bound this by at most 2/5, for every choice of learning rate.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory Set Filter

/-- An interval indicator of constant height. -/
noncomputable def box (a b c : ℝ) : ℝ → ℝ := (Ico a b).indicator (fun _ => c)

private theorem box_integrable (a b c : ℝ) : Integrable (box a b c) volume :=
  (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)

private theorem box_integral (a b c : ℝ) :
    (∫ x, box a b c x) = max (b - a) 0 * c := by
  rw [box, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    smul_eq_mul]

/-- The L¹ translation distance counts the two uncovered pieces of
the original and the shifted interval. -/
theorem box_translate {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (v : ℝ) :
    (∫ x, |box a b c x - box a b c (x - v)|) = 2 * c * min (b - a) |v| := by
  let l := max a (a + v)
  let r := min b (b + v)
  have he (x : ℝ) : |box a b c x - box a b c (x - v)| =
      box a b c x + box (a+v) (b+v) c x - 2 * box l r c x := by
    have hs : x - v ∈ Ico a b ↔ x ∈ Ico (a+v) (b+v) := by
      simp only [mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]
    have hi : x ∈ Ico l r ↔ x ∈ Ico a b ∧ x ∈ Ico (a+v) (b+v) := by
      simp only [l, r, mem_Ico, max_le_iff, lt_min_iff]
      tauto
    simp only [box, indicator, hs, hi]
    by_cases h₁ : x ∈ Ico a b <;> by_cases h₂ : x ∈ Ico (a+v) (b+v) <;>
      simp [h₁, h₂, abs_of_nonneg hc]
    ring
  simp_rw [he]
  have hsum : Integrable (fun z => box a b c z + box (a+v) (b+v) c z) volume :=
    (box_integrable _ _ _).add (box_integrable _ _ _)
  rw [integral_sub hsum
        ((box_integrable _ _ _).const_mul 2),
    integral_add (box_integrable _ _ _) (box_integrable _ _ _), integral_const_mul,
    box_integral, box_integral, box_integral, add_sub_add_right_eq_sub,
    max_eq_left (sub_nonneg.mpr hab)]
  have hw : r - l = b - a - |v| := by
    dsimp [l, r]
    rcases le_total 0 v with hv | hv
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hv]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hv]
      ring
  rw [hw]
  rcases le_total (b - a) |v| with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- For the one-dimensional unit cube, translation by one has L¹ distance
two. This also applies to the closed interval up to endpoints of mass zero. -/
theorem unit_interval_sensitivity {L : ℝ}
    (h : ∀ v, (∫ x, |box 0 1 1 x - box 0 1 1 (x - v)|) ≤ L * |v|) :
    2 ≤ L := by
  have hh := h 1
  rw [box_translate zero_le_one zero_le_one] at hh
  norm_num at hh
  exact hh

/-- Uniform density on [-100,0). -/
noncomputable def wide : ℝ → ℝ := box (-100) 0 (1/100)

/-- The actual first absolute moment, as in the book's definition. -/
noncomputable def wideMoment : ℝ := ∫ z, |z| ∂law volume wide

private theorem wide_nonneg (z : ℝ) : 0 ≤ wide z := by
  unfold wide box
  exact indicator_nonneg (fun _ _ => by norm_num) _

private theorem wide_mass : ∫ z, wide z = 1 := by
  rw [wide, box_integral]
  norm_num

private theorem wide_support (z : ℝ) : wide z * |z| ≤ wide z * 100 := by
  by_cases hz : z ∈ Ico (-100 : ℝ) 0
  · exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩) (wide_nonneg z)
  · simp [wide, box, indicator_of_notMem hz]

private theorem wide_integrable : Integrable wide volume := box_integrable _ _ _

private theorem wide_moment_integrable : Integrable (fun z : ℝ => |z|) (law volume wide) := by
  apply (integrable_withDensity_iff_integrable_smul₀'
    wide_integrable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  simp only [ENNReal.toReal_ofReal (wide_nonneg _), smul_eq_mul]
  refine (wide_integrable.mul_const 100).mono'
    (wide_integrable.aestronglyMeasurable.mul continuous_abs.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wide_nonneg z) (abs_nonneg z))]
  exact wide_support z

theorem wide_stable :
    StableDensity volume wide (fun z => |z|) wideMoment (1/50) where
  nonneg := wide_nonneg
  integrable := wide_integrable
  mass := wide_mass
  moment_integrable := wide_moment_integrable
  moment := le_rfl
  sensitivity := by
    intro v
    rw [wide, box_translate (by norm_num) (by norm_num)]
    rw [show (2 : ℝ) * (1 / 100) = 1 / 50 by norm_num]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  L_nonneg := by norm_num

theorem wideMoment_le : wideMoment ≤ 100 := by
  rw [wideMoment, wide_stable.integral_eq]
  have hi := (integrable_withDensity_iff_integrable_smul₀'
    wide_integrable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp wide_moment_integrable
  simp only [ENNReal.toReal_ofReal (wide_nonneg _), smul_eq_mul] at hi
  refine (integral_mono hi (wide_integrable.mul_const 100) wide_support).trans_eq ?_
  rw [integral_mul_const, wide_mass, one_mul]

/-- For nonnegative costs choose zero, otherwise one. -/
noncomputable def intervalMin (z : ℝ) : ℝ := if z < 0 then 1 else 0

theorem interval_oracle : Oracle (Icc 0 1) intervalMin where
  measurable := Measurable.ite measurableSet_Iio measurable_const measurable_const
  bounded := isCompact_Icc.isBounded
  mem := by
    intro z
    unfold intervalMin
    split <;> simp
  optimal := by
    intro z u hu
    rw [Real.inner_apply, Real.inner_apply]
    unfold intervalMin
    split
    · next hz => exact mul_le_mul_of_nonpos_left hu.2 hz.le
    · next hz => exact mul_le_mul_of_nonneg_left hu.1 (le_of_not_gt hz)

theorem interval_geometry : Geometry (Icc (0 : ℝ) 1) (fun z => |z|) 1 where
  nonneg := zero_le_one
  dual_nonneg := abs_nonneg
  homogeneous := by
    intro a ha z
    rw [smul_eq_mul, abs_mul, abs_of_nonneg ha]
  diameter := by
    intro z x hx y hy
    rw [Real.inner_apply, one_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z)
      (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)

/-- The first prediction is one independently of the learning rate. -/
theorem wide_first_play (η : ℝ) :
    mean volume wide intervalMin (fun _ => 1) η 0 = 1 := by
  rw [mean, wide_stable.integral_eq]
  refine Eq.trans (integral_congr_ae (g := wide) (Eventually.of_forall fun z => ?_)) wide_mass
  by_cases hz : z ∈ Ico (-100 : ℝ) 0
  · simp [play, intervalMin, hz.2]
  · simp [wide, box, indicator_of_notMem hz]

/-- At T = D = G = 1, use f₁(x) = x and comparator zero. The first
moment is the actual expectation in §5.5. Every choice of
learning rate violates the optimized display of Theorem 5.8. -/
theorem tuned_counterexample (η : ℝ) :
    StableDensity volume wide (fun z => |z|) wideMoment (1/50) ∧
    Oracle (Icc 0 1) intervalMin ∧
    Geometry (Icc (0 : ℝ) 1) (fun z => |z|) 1 ∧
    2 * (1/50) * 1 * 1 * √(wideMoment * 1) <
      mean volume wide intervalMin (fun _ => 1) η 0 - 0 := by
  refine ⟨wide_stable, interval_oracle, interval_geometry, ?_⟩
  rw [wide_first_play, mul_one wideMoment]
  have h : √wideMoment ≤ 10 :=
    (Real.sqrt_le_sqrt wideMoment_le).trans_eq (by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  linarith only [h]

/-- Reflection about -50 exchanges the two halves of the interval. -/
theorem wideMoment_eq : wideMoment = 50 := by
  let f := fun z : ℝ => wide z * |z|
  have hi : Integrable f volume := by
    have hh := (integrable_withDensity_iff_integrable_smul₀'
      wide_integrable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp wide_moment_integrable
    simpa only [ENNReal.toReal_ofReal (wide_nonneg _), smul_eq_mul] using hh
  have : (volume : Measure ℝ).IsNegInvariant := by
    constructor
    change Measure.map (fun x : ℝ => -x) volume = volume
    simpa using Real.smul_map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
  have hp := (volume : Measure ℝ).measurePreserving_sub_left (-100 : ℝ)
  have he : (∫ z, f z + f (-100 - z)) = ∫ z, wide z * 100 := by
    apply integral_congr_ae
    filter_upwards [Ico_ae_eq_Ioc (μ := volume) (a := (-100 : ℝ)) (b := 0)] with z hz
    have hz' : -100 - z ∈ Ico (-100 : ℝ) 0 ↔ z ∈ Ioc (-100 : ℝ) 0 := by
      simp only [mem_Ico, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hw : wide (-100 - z) = wide z := by
      simp only [wide, box, indicator, hz', show (z ∈ Ico (-100 : ℝ) 0) = (z ∈ Ioc (-100 : ℝ) 0) from hz]
    unfold f
    rw [hw]
    by_cases h : z ∈ Ico (-100 : ℝ) 0
    · rw [abs_of_neg h.2, abs_of_nonpos (by linarith [h.1] : -100 - z ≤ 0)]
      ring
    · simp [wide, box, indicator_of_notMem h]
  have hi' : Integrable (fun z => f (-100 - z)) volume := hp.integrable_comp_of_integrable hi
  rw [integral_add hi hi', hp.integral_comp (MeasurableEquiv.subLeft _).measurableEmbedding f,
    integral_mul_const, wide_mass] at he
  rw [wideMoment, wide_stable.integral_eq]
  change (∫ z, f z) = 50
  linarith only [he]

/-- At T = D = G = 1, the tuned bound is attained for every learning
rate, so no smaller uniform coefficient is possible. At η = 100 this
also saturates the fixed-rate bound, with equal contributions from
the two terms. -/
theorem sharp_example (η : ℝ) :
    mean volume wide intervalMin (fun _ => 1) η 0 - 0 = 1 * 1 * √((1/50) * wideMoment * 1) ∧
    optimalRate wideMoment (1/50) 1 1 = 100 ∧
    mean volume wide intervalMin (fun _ => 1) 100 0 - 0 =
      100 * (1/50) * 1 * 1^2 / 4 + wideMoment * 1 / 100 := by
  rw [wide_first_play, wide_first_play, wideMoment_eq]
  norm_num [optimalRate]

/-- For any cumulative shift in [0,100] the expected prediction equals
one minus the fraction of the interval shifted to nonnegative costs. -/
theorem wide_mean {g : ℕ → ℝ} {η : ℝ} {t : ℕ} {a : ℝ}
    (ha : η * ∑ s ∈ Finset.range t, g s = a) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 100) :
    mean volume wide intervalMin g η t = 1 - a / 100 := by
  rw [mean, wide_stable.integral_eq]
  have he (z : ℝ) : wide z * play intervalMin g η t z = box (-100) (-a) (1/100) z := by
    simp only [play, intervalMin, smul_eq_mul, ha]
    by_cases hz : z ∈ Ico (-100 : ℝ) (-a)
    · have h₁ : z ∈ Ico (-100 : ℝ) 0 := ⟨hz.1, by linarith [hz.2]⟩
      simp [wide, box, indicator_of_mem hz, indicator_of_mem h₁, show z + a < 0 by linarith [hz.2]]
    · rw [box, indicator_of_notMem hz]
      split
      · next h =>
          have h₁ : z ∉ Ico (-100 : ℝ) 0 := fun hy => hz ⟨hy.1, by linarith⟩
          simp [wide, box, indicator_of_notMem h₁]
      · simp
  simp_rw [he]
  rw [box_integral, max_eq_left (by linarith)]
  ring

open Finset

/-- Prefix costs before the last n rounds alternate between 0 and 1.
The final n gradients are all +1. -/
def prefixCost (n t : ℕ) : ℕ :=
  if t ≤ n ^ 2 - n then t % 2 else t - (n ^ 2 - n)

noncomputable def slope (n t : ℕ) : ℝ := (prefixCost n (t+1) : ℝ) - prefixCost n t

private theorem prefix_start (n : ℕ) : prefixCost n 0 = 0 := by simp [prefixCost]

private theorem prefix_end {n : ℕ} (hn : 0 < n) : prefixCost n (n^2) = n := by
  have hh : n ≤ n ^ 2 := by nlinarith
  unfold prefixCost
  split <;> omega

private theorem prefix_le {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) : prefixCost n t ≤ n := by
  unfold prefixCost
  split <;> omega

theorem slope_unit (n t : ℕ) : |slope n t| = 1 := by
  have h : (n ^ 2 - n) % 2 = 0 := by
    have hh : n ≤ n ^ 2 := by nlinarith
    have hh' : n ^ 2 % 2 = n % 2 := by
      rw [pow_two, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    omega
  have hs : prefixCost n (t+1) = prefixCost n t + 1 ∨ prefixCost n t = prefixCost n (t+1) + 1 := by
    unfold prefixCost
    split <;> split <;> omega
  unfold slope
  rcases hs with hs | hs
  · rw [hs, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one]
  · rw [hs, Nat.cast_add, Nat.cast_one, sub_add_cancel_left, abs_neg, abs_one]

private theorem slope_sum (n t : ℕ) :
    (∑ i ∈ range t, slope n i) = (prefixCost n t : ℝ) := by
  unfold slope
  rw [sum_range_sub (fun i => (prefixCost n i : ℝ)), prefix_start, Nat.cast_zero, sub_zero]

theorem square_rate {n : ℕ} (hn : 0 < n) :
    optimalRate wideMoment (1/50) 1 (n^2) = 100 / (n : ℝ) := by
  rw [optimalRate, wideMoment_eq, Nat.cast_pow, show (1 : ℝ) / 50 * 50 = 1 by norm_num,
    one_mul, one_mul, Real.sqrt_sq (by positivity)]
  norm_num

private theorem square_mean {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    mean volume wide intervalMin (slope n) (100 / n) t = 1 - (prefixCost n t : ℝ) / n := by
  have hp : (prefixCost n t : ℝ) ≤ n := by exact_mod_cast prefix_le hn ht
  have h : (100 : ℝ) / n * prefixCost n t ≤ 100 := by
    calc
      _ ≤ (100 : ℝ) / n * n := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 100 := div_mul_cancel₀ _ (by positivity)
  have he := wide_mean (g := slope n) (η := 100 / n) (t := t)
    (congrArg (fun x : ℝ => 100 / n * x) (slope_sum n t)) (by positivity) h
  refine he.trans ?_
  ring

/-- Equality in the tuned bound for every positive square horizon T = n².
The full slope sequence is fixed in advance and comparator zero is optimal. -/
theorem square_example {n : ℕ} (hn : 0 < n) :
    (∀ t, |slope n t| = 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ∑ t ∈ range (n^2), slope n t * u) ∧
    (∑ t ∈ range (n^2), slope n t *
      mean volume wide intervalMin (slope n) (optimalRate wideMoment (1/50) 1 (n^2)) t)
      = √((1/50) * wideMoment * (↑(n ^ 2 : ℕ) : ℝ)) := by
  refine ⟨slope_unit n, ?_, ?_⟩
  · intro u hu
    rw [← sum_mul, slope_sum, prefix_end hn]
    exact mul_nonneg (by positivity) hu.1
  let V (t : ℕ) : ℝ := prefixCost n t - (prefixCost n t : ℝ)^2 / (2 * n)
  rw [square_rate hn, wideMoment_eq, Nat.cast_pow,
    show (1 : ℝ) / 50 * 50 = 1 by norm_num, one_mul, Real.sqrt_sq (by positivity)]
  calc
    _ = ∑ t ∈ range (n^2), (V (t+1) - V t + 1 / (2 * n : ℝ)) := by
      apply sum_congr rfl
      intro t ht
      rw [square_mean hn (mem_range.mp ht)]
      have hs : slope n t ^ 2 = 1 := by rw [← sq_abs, slope_unit, one_pow]
      unfold slope at hs ⊢
      unfold V
      field_simp
      linarith only [hs]
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
      unfold V
      rw [prefix_start, prefix_end hn, Nat.cast_zero]
      field_simp
      ring

private theorem wide_clip {g : ℕ → ℝ} {η : ℝ} {t : ℕ}
    (ha : 100 ≤ η * ∑ s ∈ range t, g s) :
    mean volume wide intervalMin g η t = 0 := by
  rw [mean, wide_stable.integral_eq]
  have he (z : ℝ) : wide z * play intervalMin g η t z = 0 := by
    by_cases hz : z ∈ Ico (-100 : ℝ) 0
    · have h : ¬z + η * ∑ s ∈ range t, g s < 0 := by linarith [hz.1]
      simp [play, intervalMin, h]
    · simp [wide, box, indicator_of_notMem hz]
  simp_rw [he]
  exact integral_zero _ _

private theorem slope_lower (n t : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    slope n t * (1 - min (η / 100) 1 * prefixCost n t) ≤
      slope n t * mean volume wide intervalMin (slope n) η t := by
  let b := prefixCost n t
  have he : η * ∑ s ∈ range t, slope n s = η * b :=
    congrArg (fun x : ℝ => η * x) (slope_sum n t)
  have h₀ : 0 ≤ η * b := by positivity
  have hm : mean volume wide intervalMin (slope n) η t =
      max (1 - η / 100 * b) 0 := by
    rcases le_total (η * b) 100 with hb | hb
    · rw [wide_mean he h₀ hb, max_eq_left (by linarith)]
      ring
    · rw [wide_clip (hb.trans_eq he.symm), max_eq_right (by linarith)]
  rw [hm]
  rcases le_total (η / 100) 1 with h | h
  · rw [min_eq_left h]
    rcases le_total 0 (slope n t) with hs | hs
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hs
    have hh : prefixCost n (t+1) ≤ prefixCost n t := by
      unfold slope at hs
      exact_mod_cast sub_nonpos.mp hs
    have hb : b ≤ 1 := by
      unfold b
      unfold prefixCost at hh ⊢
      split_ifs at hh ⊢ <;> omega
    have h₁ : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    rw [max_eq_left (by nlinarith : 0 ≤ 1 - η / 100 * b)]
  · rw [min_eq_right h, one_mul]
    by_cases hb : b = 0
    · change slope n t * (1 - (b : ℝ)) ≤ _
      simp [hb]
    have h₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    rw [max_eq_right (by nlinarith : 1 - η / 100 * b ≤ 0), mul_zero]
    rcases le_total 0 (slope n t) with hs | hs
    · exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h₁)
    have hh : prefixCost n (t+1) ≤ prefixCost n t := by
      unfold slope at hs
      exact_mod_cast sub_nonpos.mp hs
    have hb' : b = 1 := by
      unfold b at hb ⊢
      unfold prefixCost at hh hb ⊢
      split_ifs at hh hb ⊢ <;> omega
    change slope n t * (1 - (b : ℝ)) ≤ 0
    simp [hb']

/-- The same fixed loss sequence forces regret at least √T for
*every* fixed nonnegative step size. Equality holds for the optimized
step, so the coefficient cannot improve by retuning the algorithm. -/
theorem square_lower_bound {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) :
    √((1/50) * wideMoment * (↑(n ^ 2 : ℕ) : ℝ)) ≤
      ∑ t ∈ range (n^2), slope n t * mean volume wide intervalMin (slope n) η t := by
  rw [wideMoment_eq, Nat.cast_pow, show (1 : ℝ) / 50 * 50 = 1 by norm_num,
    one_mul, Real.sqrt_sq (by positivity)]
  let r := min (η / 100) 1
  let V (t : ℕ) : ℝ := prefixCost n t - r * (prefixCost n t : ℝ)^2 / 2
  calc
    _ = ∑ t ∈ range (n^2), (V (t+1) - V t + r / 2) := by
      rw [sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]
      unfold V
      rw [prefix_start, prefix_end hn, Nat.cast_zero]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun t _ => le_trans ?_ (slope_lower n t hη)
      have hs : slope n t ^ 2 = 1 := by rw [← sq_abs, slope_unit, one_pow]
      have he := congrArg (fun x : ℝ => r * x) hs
      change V (t+1) - V t + r / 2 ≤ slope n t * (1 - r * prefixCost n t)
      unfold V slope
      unfold slope at he
      linarith only [he]

/-- Linearity transfers the entire example, at every step size, to
Algorithm 17 with a single perturbation reused throughout. -/
theorem square_sampled_eq (n : ℕ) (η : ℝ) :
    (∫ z, ∑ t ∈ range (n^2), slope n t * play intervalMin (slope n) η t z ∂law volume wide) =
      ∑ t ∈ range (n^2), slope n t * mean volume wide intervalMin (slope n) η t := by
  have hi (t : ℕ) (_ : t ∈ range (n^2)) :
      Integrable (fun z => slope n t * play intervalMin (slope n) η t z) (law volume wide) :=
    (interval_oracle.integrable_play wide_stable (slope n) η t).const_mul _
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun t _ => integral_const_mul _ _

end LeanOCO.Chapter05.FPL
