module

public import LeanOptimization.Reductions.Bounded
public import LeanOCO.Chapter09.MeasureAzuma
public import LeanOCO.Chapter03.SGD

/-!
# Online-to-batch conversion with a general filtration

We use the two sampling gaps of Theorem 9.5. The information available
before round t is F t. Each new gap has conditional mean zero given this
information. The two gaps may depend on the very same observation.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset MeasureTheory Real Filter
open scoped MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ m} {T : ℕ}

/-- A bounded sampling gap revealed at the end of each round. -/
structure SamplingGap (μ : Measure Ω) (F : Filtration ℕ m) (g : ℕ → Ω → ℝ) : Prop where
  observed : ∀ t, StronglyMeasurable[F (t+1)] (g t)
  integrable : ∀ t, Integrable (g t) μ
  centered : ∀ t, μ[g t | F t] =ᵐ[μ] 0
  bounded : ∀ t, ∀ᵐ ω ∂μ, |g t ω| ≤ 1

/-- The population risk is known just before the fresh draw. The observed
loss has this risk as its conditional mean, allowing adaptive decisions. -/
theorem SamplingGap.of_conditional_risk {r y : ℕ → Ω → ℝ}
    (hr : ∀ t, StronglyMeasurable[F t] (r t))
    (hy : ∀ t, StronglyMeasurable[F (t+1)] (y t))
    (ir : ∀ t, Integrable (r t) μ) (iy : ∀ t, Integrable (y t) μ)
    (er : ∀ t, μ[y t | F t] =ᵐ[μ] r t)
    (br : ∀ t, ∀ᵐ ω ∂μ, r t ω ∈ Set.Icc (0 : ℝ) 1)
    (by' : ∀ t, ∀ᵐ ω ∂μ, y t ω ∈ Set.Icc (0 : ℝ) 1) :
    SamplingGap μ F (fun t ω => r t ω - y t ω) where
  observed t := ((hr t).mono (F.mono (Nat.le_succ t))).sub (hy t)
  integrable t := (ir t).sub (iy t)
  centered t := by
    refine (condExp_sub (ir t) (iy t) (F t)).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le t) (hr t) (ir t)]
    filter_upwards [er t] with ω hw
    simp only [Pi.sub_apply, hw, sub_self, Pi.zero_apply]
  bounded t := by
    filter_upwards [br t, by' t] with ω h₁ h₂
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

variable {g : ℕ → Ω → ℝ}

/-- The process starts at zero and the conditioning uses the full history. -/
theorem SamplingGap.partialSums (h : SamplingGap μ F g) :
    MeasureTheory.Martingale (fun n ω => ∑ i ∈ range n, g i ω) F μ := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    refine Finset.stronglyMeasurable_fun_sum (f := g) (range n) fun i hi => ?_
    exact (h.observed i).mono (F.mono (Nat.succ_le_of_lt (mem_range.mp hi)))
  · intro n
    exact integrable_finsetSum _ (fun i _ => h.integrable i)
  · intro n
    have eq : (fun ω => ∑ i ∈ range (n+1), g i ω) -
        (fun ω => ∑ i ∈ range n, g i ω) = g n := by
      funext ω
      simp only [Pi.sub_apply, sum_range_succ, add_sub_cancel_left]
    rw [eq]
    exact h.centered n

omit [IsProbabilityMeasure μ] in
private theorem SamplingGap.noise (h : SamplingGap μ F g) :
    LeanOptimization.OnlineToBatch.BoundedNoise μ F T g :=
  ⟨fun t _ => h.observed t, fun t _ => h.integrable t,
    fun t _ => h.centered t, fun t _ => h.bounded t⟩

/-- The shared weighted inequality for the difference of two possibly
dependent gaps gives the book's bound for unit weights. -/
theorem two_gap_tail {d : ℕ → Ω → ℝ} (h : SamplingGap μ F g) (hd : SamplingGap μ F d)
    (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | T * a < (∑ i ∈ range T, g i ω) - ∑ i ∈ range T, d i ω} ≤
      2 * exp (-(T * a^2 / 8)) := by
  have hb := (h.noise (T := T)).two_gap_tail (hd.noise) (fun _ => 1)
    (mul_nonneg (Nat.cast_nonneg T) ha)
  simp only [one_mul, one_pow, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one] at hb
  refine hb.trans ?_
  rw [show -((T : ℝ)*a)^2 / (8*T) = -(T*a^2/8) by field_simp]
  linarith only [exp_pos (-(T*a^2/8))]

/-- Theorem 9.5 for general sample spaces. The losses along the run and
at the comparator have the respective population risks as conditional
means, as expressed by the two sampling gaps. -/
theorem measure_online_to_batch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → ℝ} (hc : ConvexOn ℝ K L) (x : Ω → ℕ → E) (u : E)
    (obs : ℕ → Ω → E → ℝ) (hm : ∀ ω t, t < T → x ω t ∈ K)
    (hx : SamplingGap μ F (fun t ω => L (x ω t) - obs t ω (x ω t)))
    (hu : SamplingGap μ F (fun t ω => L u - obs t ω u))
    {R : ℝ} (hr : ∀ ω, (∑ t ∈ range T, (obs t ω (x ω t) - obs t ω u)) ≤ R)
    (hT : 0 < T) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    μ.real {ω | L u + R/T + √(8 * log (2/δ) / T) <
      L (Chapter03.sgdAverage T (x ω))} ≤ δ := by
  have hpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hw : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simpa using hT
  have hl := log_nonneg (show 1 ≤ 2/δ from (le_div_iff₀ hd).2 (by linarith))
  have h := LeanOptimization.OnlineToBatch.bounded_confidence (u := u) (B := fun _ => R) (obs := obs)
    (P := μ) (x := x) hc (fun _ _ => zero_le_one) hw (Filter.Eventually.of_forall hm)
    hx.noise hu.noise (Filter.Eventually.of_forall fun ω => by simpa using hr ω) hd hd'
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

/-- The accuracy form of Theorem 9.5. Both the regret and the sampling
term are at most half the allowed error. -/
theorem measure_online_confidence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → ℝ} (hc : ConvexOn ℝ K L) (x : Ω → ℕ → E) (u : E)
    (obs : ℕ → Ω → E → ℝ) (hm : ∀ ω t, t < T → x ω t ∈ K)
    (hx : SamplingGap μ F (fun t ω => L (x ω t) - obs t ω (x ω t)))
    (hu : SamplingGap μ F (fun t ω => L u - obs t ω u))
    {R : ℝ} (hr : ∀ ω, (∑ t ∈ range T, (obs t ω (x ω t) - obs t ω u)) ≤ R)
    (hT : 0 < T) {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε)
    (hR : R/T ≤ ε/2) (hs : 32 * log (2/δ) / ε^2 ≤ T) :
    μ.real {ω | L u + ε < L (Chapter03.sgdAverage T (x ω))} ≤ δ := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hb : √(8 * log (2/δ) / T) ≤ ε/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ ht).mpr ?_⟩
    rw [div_le_iff₀ (by positivity)] at hs
    linarith only [hs]
  refine le_trans (measureReal_mono ?_) (measure_online_to_batch hc x u obs hm hx hu hr hT hd hd')
  intro ω hω
  exact lt_of_le_of_lt (by linarith only [hR, hb] :
    L u + R/T + √(8 * log (2/δ) / T) ≤ L u + ε) hω

end LeanOCO.Chapter09
