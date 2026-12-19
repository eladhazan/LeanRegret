import LeanOptimization.Reductions.Bounded
import LeanOptML.Chapter04
import LeanOCO.Chapter09.MeasureBatch
import Lean.Util.CollectAxioms

/-!
# Online-to-batch compatibility

Each signature is checked against an original book declaration. The OCO
tests derive concentration and the learning guarantee independently.
-/

namespace BookTests.OnlineToBatch

open LeanOptimization.OnlineToBatch LeanOCO.Chapter09 Finset MeasureTheory Real

universe v w z

theorem fresh : type_of% (@LeanOptML.Chapter04.fresh_example.{v,w,z}) := by
  intro Ω H Z _ _ _ P _ ν _ X Y loss hx hy hlaw hfresh hi
  exact (fresh_example hx hy hlaw hfresh hi).2

theorem optml41 : type_of% (@LeanOptML.Chapter04.random_iterate.{v,w,z}) := by
  intro Ω H Z _ _ _ P _ ν _ T hT loss X Y u R hx hy hlaw hfresh hi hu hr
  have hpos : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simpa using hT
  have h := random_iterate loss X Y u (fun _ _ => zero_le_one) hpos
    hx hy hlaw hfresh hi hu (integrable_const R) (by
      filter_upwards [hr] with ω hω
      simp only [one_mul, sum_sub_distrib]
      exact sub_le_iff_le_add'.mpr hω)
  simpa using h

theorem sampling : type_of% (@SamplingGap.of_conditional_risk.{v}) := by
  intro Ω m P _ F r y hr hy ir iy er br by'
  have h (t : ℕ) := BoundedNoise.of_conditional_risk (T := t+1)
    (r := r) (y := y) (F := F) (fun i _ => hr i) (fun i _ => hy i)
    (fun i _ => ir i) (fun i _ => iy i) (fun i _ => er i)
    (fun i _ => br i) (fun i _ => by' i)
  exact ⟨fun t => (h t).observed t (by omega), fun t => (h t).integrable t (by omega),
    fun t => (h t).centered t (by omega), fun t => (h t).bounded t (by omega)⟩

theorem noise {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℕ m} {T : ℕ} {g : ℕ → Ω → ℝ} (h : SamplingGap P F g) :
    BoundedNoise P F T g :=
  ⟨fun t _ => h.observed t, fun t _ => h.integrable t,
    fun t _ => h.centered t, fun t _ => h.bounded t⟩

theorem mgf : type_of% (@LeanOCO.Chapter09.martingale_mgf.{v}) := by
  intro Ω m P _ F X T h hd a
  have hp := LeanOptimization.OnlineToBatch.martingale_mgf h hd
  refine ⟨hp.integrable_exp_mul a, (hp.mgf_le a).trans_eq ?_⟩
  rw [NNReal.coe_natCast, mul_div_assoc]

theorem oco97 : type_of% (@LeanOCO.Chapter09.martingale_upper.{v}) := by
  intro Ω m P _ F X T h hd _ c hc
  have hp := (LeanOptimization.OnlineToBatch.martingale_mgf h hd).measure_ge_le hc
  rw [NNReal.coe_natCast, neg_div] at hp
  refine le_trans (measureReal_mono ?_) hp
  exact fun ω hω => (show c < X T ω - X 0 ω from hω).le

theorem two_gaps : type_of% (@LeanOCO.Chapter09.two_gap_tail.{v}) := by
  intro Ω m P _ F T g d h he hT a ha
  have hb := (noise (T := T) h).two_gap_tail (noise he) (fun _ => 1)
    (mul_nonneg (Nat.cast_nonneg T) ha)
  simp only [one_mul, one_pow, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one] at hb
  refine hb.trans ?_
  rw [show -((T : ℝ)*a)^2 / (8*T) = -(T*a^2/8) by field_simp]
  linarith only [exp_pos (-(T*a^2/8))]

theorem oco95 : type_of% (@LeanOCO.Chapter09.measure_online_to_batch.{v,w}) := by
  intro Ω m μ _ F T E _ _ K L hc x u obs hm hx hu R hr hT δ hd hd'
  have hpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hw : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simpa using hT
  have hl := log_nonneg (show 1 ≤ 2/δ from (le_div_iff₀ hd).2 (by linarith))
  have h := bounded_confidence (u := u) (B := fun _ => R) (obs := obs)
    (P := μ) (x := x) hc (fun _ _ => zero_le_one) hw (Filter.Eventually.of_forall hm)
    (noise hx) (noise hu) (Filter.Eventually.of_forall fun ω => by simpa using hr ω) hd hd'
  simp only [centerMass, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_smul] at h
  have hb : √(8 * T * log (1/δ)) / T ≤ √(8 * log (2/δ) / T) := by
    rw [div_le_iff₀ hpos, Real.sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
    have hl' := log_le_log (show 0 < 1/δ by positivity)
      (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hd.le)
    refine ⟨by positivity, ?_⟩
    field_simp
    exact hl'
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  exact lt_of_le_of_lt (add_le_add le_rfl hb) hω

theorem oco95_confidence : type_of% (@LeanOCO.Chapter09.measure_online_confidence.{v,w}) := by
  intro Ω m μ _ F T E _ _ K L hc x u obs hm hx hu R hr hT δ ε hd hd' he hR hs
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hb : √(8 * log (2/δ) / T) ≤ ε/2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ ht).mpr ?_⟩
    rw [div_le_iff₀ (by positivity)] at hs
    linarith only [hs]
  refine le_trans (measureReal_mono ?_) (oco95 hc x u obs hm hx hu hr hT hd hd')
  intro ω hω
  exact lt_of_le_of_lt (by linarith only [hR, hb] :
    L u + R/T + √(8 * log (2/δ) / T) ≤ L u + ε) hω

open Lean in
run_cmd do
  let results := [``fresh, ``optml41, ``sampling, ``mgf, ``oco97, ``two_gaps, ``oco95, ``oco95_confidence]
  for name in results ++ [``expected_average, ``mean_of_conditional, ``subgaussian] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} online-to-batch book signatures."

end BookTests.OnlineToBatch
