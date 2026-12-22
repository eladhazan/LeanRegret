module

public import LeanOptimization.FirstOrder.Uniform
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Stochastic gradient descent with a filtration

The query is known before drawing the direction at each step. The conditional
mean is a supporting direction. The second-moment bound is unconditional.
-/

@[expose] public section

namespace LeanOptimization
open MeasureTheory Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional unbiasedness implies zero mean error against any predictable
test for which the pairing is integrable. The test need not be bounded. -/
theorem integral_inner_sub_condExp_eq_zero {m : MeasurableSpace Ω} {Y d z : Ω → E}
    (hm : m ≤ mΩ) (hz : StronglyMeasurable[m] z) (hi : Integrable Y P)
    (hc : P[Y | m] =ᵐ[P] d)
    (he : Integrable (fun ω => inner ℝ (Y ω - d ω) (z ω)) P) :
    (∫ ω, inner ℝ (Y ω - d ω) (z ω) ∂P) = 0 := by
  have hd := integrable_condExp.congr hc
  have hd' : P[d | m] =ᵐ[P] P[Y | m] :=
    (condExp_congr_ae hc.symm).trans (condExp_condExp_of_le le_rfl hm)
  have hzero : P[Y - d | m] =ᵐ[P] 0 := by
    refine (condExp_sub hi hd m).trans ?_
    filter_upwards [hd'] with ω h
    simp only [Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have pull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hz he (hi.sub hd)
  rw [← integral_condExp (μ := P) hm]
  refine (integral_congr_ae pull).trans ?_
  have h : (fun ω => inner ℝ (P[Y - d | m] ω) (z ω)) =ᵐ[P] 0 := by
    filter_upwards [hzero] with ω hω
    simp only [hω, Pi.zero_apply, inner_zero_left]
  exact (integral_congr_ae h).trans (by simp)

variable {K : Set E} {T : ℕ} {u : E} {f : E → ℝ} {D G : ℝ}
variable {grad : E → E} {x g : Ω → ℕ → E}

omit [CompleteSpace E] [IsProbabilityMeasure P] in
/-- The direction may depend on the current query and a fresh observation.
At step `t`, use measurability of the query for `ℱ t` to prove measurability of
the direction for `ℱ (t+1)`. Projection preserves measurability by continuity. -/
theorem IsProjectedRun.stronglyMeasurable_of_step {η : ℕ → ℝ} (ℱ : Filtration ℕ mΩ)
    (run : ∀ ω, IsProjectedRun K T η (x ω) (g ω))
    (hne : K.Nonempty) (hK : Convex ℝ K) (hc : IsComplete K)
    (h0 : StronglyMeasurable[ℱ 0] (fun ω => x ω 0))
    (hg : ∀ t < T, StronglyMeasurable[ℱ t] (fun ω => x ω t) →
       StronglyMeasurable[ℱ (t+1)] (fun ω => g ω t)) :
    ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω => x ω t) := by
  choose proj hp using exists_projection hne hc hK
  have hl : LipschitzWith 1 proj := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [dist_eq_norm] using (hp a).nonexpansive (hp b) hK
  intro t ht
  induction t with
  | zero => exact h0
  | succ t ih =>
    have he : (fun ω => x ω (t+1)) = proj ∘ (fun ω => x ω t - η t • g ω t) :=
      funext fun ω => ((run ω).project t ht).unique (hp _) hK
    have hx := ih (Nat.le_of_succ_le ht)
    rw [he]
    exact hl.continuous.comp_stronglyMeasurable
      ((hx.mono (ℱ.mono (Nat.le_succ t))).sub ((hg t ht hx).const_smul (η t)))

omit [CompleteSpace E] [IsProbabilityMeasure P] in
/-- A measurable initial point and directions revealed after each query
give measurable queries. Projection is continuous by nonexpansiveness. -/
theorem IsProjectedRun.stronglyMeasurable {η : ℕ → ℝ} (ℱ : Filtration ℕ mΩ)
    (run : ∀ ω, IsProjectedRun K T η (x ω) (g ω))
    (hne : K.Nonempty) (hK : Convex ℝ K) (hc : IsComplete K)
    (h0 : StronglyMeasurable[ℱ 0] (fun ω => x ω 0))
    (hg : ∀ t < T, StronglyMeasurable[ℱ (t+1)] (fun ω => g ω t)) :
    ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω => x ω t) :=
  IsProjectedRun.stronglyMeasurable_of_step ℱ run hne hK hc h0 (fun t ht _ => hg t ht)

variable [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
/-- Jensen bounds the objective from above by an integrable sum. A supporting
plane at the comparator bounds it from below. No compactness is needed. -/
private theorem integrable_average
    (run : ∀ᵐ ω ∂P, IsProjectedRun K T (convexRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hfm : Measurable f) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hx : ∀ t < T, StronglyMeasurable (fun ω => x ω t))
    (hi : ∀ t < T, Integrable (fun ω => grad (x ω t)) P) (hu : u ∈ K) :
    Integrable (fun ω => f (uniformAverage T (x ω))) P := by
  have hm : StronglyMeasurable (fun ω => uniformAverage T (x ω)) :=
    ((range T).stronglyMeasurable_fun_sum (f := fun t ω => x ω t)
      (fun t ht => hx t (mem_range.mp ht))).const_smul (T : ℝ)⁻¹
  have bound (a b : E) (ha : a ∈ K) (hb : b ∈ K) : f a - f b ≤ ‖grad a‖ * D := by
    have h : SupportsAt f 0 a (grad a) b := supportsAt_zero.mpr (hsub a ha b hb)
    exact h.linear_gap.trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hd a ha b hb) (norm_nonneg _)))
  let cost (t : ℕ) (ω : Ω) := ‖grad (x ω t)‖ * D
  have ic (t : ℕ) (ht : t ∈ range T) : Integrable (cost t) P :=
    (hi t (mem_range.mp ht)).norm.mul_const _
  refine integrable_of_le_of_le (hfm.comp hm.measurable).aestronglyMeasurable ?_ ?_
    (integrable_const (f u - ‖grad u‖ * D))
    ((integrable_const (f u)).add ((integrable_finsetSum _ ic).div_const (T : ℝ)))
  · filter_upwards [run] with ω hr
    have hmem := uniformAverage_mem hf.1 hT (x := x ω) (fun t ht => hr.mem t ht.le)
    exact sub_le_comm.mp (bound _ _ hu hmem)
  · filter_upwards [run] with ω hr
    have h := uniformAverage_gap hf hT (x := x ω) (fun t ht => hr.mem t ht.le) u
    change f _ ≤ f u + (∑ t ∈ range T, cost t ω) / (T : ℝ)
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < (T : ℝ)), mul_comm]
    exact h.trans (sum_le_sum fun t ht => bound _ _ (hr.mem t (mem_range.mp ht).le) hu)

/-- Projected stochastic gradient descent under the usual conditional-mean
and second-moment assumptions. The query is measurable before sampling. -/
theorem uniformAverage_conditional_bound (ℱ : Filtration ℕ mΩ)
    (run : ∀ᵐ ω ∂P, IsProjectedRun K T (convexRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hfm : Measurable f)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hx : ∀ t < T, StronglyMeasurable[ℱ t] (fun ω => x ω t))
    (h2 : ∀ t < T, MemLp (fun ω => g ω t) 2 P)
    (hc : ∀ t < T, P[fun ω => g ω t | ℱ t] =ᵐ[P] fun ω => grad (x ω t))
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) (hu : u ∈ K) :
    (∫ ω, f (uniformAverage T (x ω)) ∂P) ≤ f u + 3 * G * D / (2 * Real.sqrt T) := by
  have hi (t) (ht : t < T) := integrable_condExp.congr (hc t ht)
  have hy (t) (ht : t < T) := (h2 t ht).integrable (by norm_num)
  have hz (t) (ht : t < T) : StronglyMeasurable[ℱ t] (fun ω => x ω t - u) :=
    (hx t ht).sub stronglyMeasurable_const
  have he (t) (ht : t < T) :
      Integrable (fun ω => inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P := by
    have h := (hy t ht).sub (hi t ht)
    refine (h.norm.mul_const D).mono'
      (h.aestronglyMeasurable.inner ((hz t ht).mono (ℱ.le t)).aestronglyMeasurable) ?_
    filter_upwards [run] with ω hr
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hd _ (hr.mem t ht.le) u hu) (norm_nonneg _))
  refine uniformAverage_expected_bound run hf hD hG hT hd hsub ?_ ?_ he ?_ hg hu
  · exact fun t ht => integral_inner_sub_condExp_eq_zero (ℱ.le t) (hz t ht)
      (hy t ht) (hc t ht) (he t ht)
  · exact integrable_average run hf hfm hT hd hsub
      (fun t ht => (hx t ht).mono (ℱ.le t)) hi hu
  · intro t ht
    exact MemLp.integrable_norm_pow (p := 2) (by simpa using h2 t ht) (by decide)

end LeanOptimization
