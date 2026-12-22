import LeanOptimization.FirstOrder.Conditional
import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.UniformOn

/-!
# Projected least squares with independent binary responses

Fit a scalar intercept in the closed unit ball using half the squared error.
At each round a fresh independent response is drawn uniformly from `{-2, 2}`.
The population minimizer is zero. Starting at one, we project each gradient step
back to the interval by clipping. The feasible diameter is two and the sampled
gradients have norm at most three. The theorem `expected_excess` bounds the
expected excess risk of the mean of the first `T` queried points by `9 / √T`.
-/

noncomputable section

namespace BinaryLeastSquares

open LeanOptimization MeasureTheory ProbabilityTheory

/-- Uniform binary responses, independently sampled at each of `T` rounds. -/
abbrev law (T : ℕ) : Measure (Fin T → Bool) :=
  Measure.pi fun _ => uniformOn Set.univ

/-- A response is either 2 or −2. -/
def label (b : Bool) : ℝ := if b then 2 else -2

/-- The expected half squared error. -/
def risk (x : ℝ) : ℝ := x ^ 2 / 2 + 2

private theorem coin_mean (f : Bool → ℝ) :
    (∫ b, f b ∂uniformOn Set.univ) = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, measureReal_def, uniformOn_univ, Measure.count_singleton]
  norm_num [ENNReal.toReal_div]
  ring

/-- The population risk is the expectation under one fresh draw. -/
theorem risk_eq (x : ℝ) :
    risk x = ∫ b, (x - label b) ^ 2 / 2 ∂uniformOn Set.univ := by
  rw [coin_mean]
  simp [label, risk]
  ring

theorem risk_convex : ConvexOn ℝ (Metric.closedBall 0 1) risk := by
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).smul (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
  unfold risk
  simpa [Pi.add_def, div_eq_inv_mul] using
    ((h.add_const 2).subset (Set.subset_univ _) (convex_closedBall (0 : ℝ) 1))

theorem risk_derivative (x : ℝ) : HasDerivAt risk x x := by
  unfold risk
  simpa using ((((hasDerivAt_id' x).pow 2).div_const 2).add_const 2)

theorem risk_supports (x y : ℝ) : risk x + inner ℝ x (y - x) ≤ risk y := by
  rw [Real.inner_apply]
  unfold risk
  nlinarith [sq_nonneg (y - x)]

theorem risk_min (x : ℝ) : risk 0 ≤ risk x := by
  simpa using risk_supports 0 x

variable {T : ℕ}

/-- The information available just before observing response `t`. -/
def past (T : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)) where
  seq t := ⨆ i : Fin T, ⨆ (_ : i.val < t), MeasurableSpace.comap (Function.eval i) inferInstance
  mono' := by
    intro s t h
    exact iSup_mono fun i => iSup_mono' fun hi => ⟨lt_of_lt_of_le hi h, le_rfl⟩
  le' _ := iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le

/-- Outside the sampling horizon, extend the response by zero. -/
def response (t : ℕ) (ω : Fin T → Bool) : ℝ :=
  if h : t < T then label (ω ⟨t, h⟩) else 0

/-- The current coordinate is independent of the strictly earlier coordinates. -/
private theorem response_mean {t : ℕ} (h : t < T) :
    (law T)[response t | past T t] =ᵐ[law T] fun _ => 0 := by
  let i : Fin T := ⟨t, h⟩
  have hind : iIndepFun (fun j : Fin T => (Function.eval j : (Fin T → Bool) → Bool)) (law T) :=
    iIndepFun_pi (X := fun _ b => b) (fun _ => measurable_id.aemeasurable)
  have hdis : Disjoint ({i} : Set (Fin T)) {j | j.val < t} := by simp [i]
  have hi := indep_iSup_of_disjoint (fun j : Fin T =>
    (measurable_pi_apply (X := fun _ => Bool) j).comap_le) hind hdis
  rw [iSup_singleton] at hi
  have hlabel : Measurable label := measurable_of_countable _
  have heq : (response t : (Fin T → Bool) → ℝ) = label ∘ Function.eval i := by
    funext ω
    simp [response, h, i]
  rw [heq]
  refine (condExp_indep_eq (measurable_pi_apply i).comap_le ((past T).le t)
    (hlabel.comp (comap_measurable (Function.eval i : (Fin T → Bool) → Bool))).stronglyMeasurable
    hi).trans ?_
  have hp := measurePreserving_eval (fun _ : Fin T => uniformOn (Set.univ : Set Bool)) i
  rw [Function.comp_def, ← integral_map hp.measurable.aemeasurable hlabel.aestronglyMeasurable,
    hp.map_eq, coin_mean]
  simp [label]

/-- Clip to the closed unit ball. -/
def clip (y : ℝ) : ℝ := max (-1) (min y 1)

private theorem clip_projection (y : ℝ) :
    IsProjection (Metric.closedBall 0 1) y (clip y) := by
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  unfold clip
  by_cases h : y ≤ 1
  · rw [min_eq_left h]
    rcases le_total (-1 : ℝ) y with a | a
    · simp [max_eq_right a]
    rw [max_eq_left a, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  rw [min_eq_right (le_of_not_ge h), max_eq_right (by norm_num),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- Projected iterates starting at the right endpoint. -/
def iterate (ω : Fin T → Bool) : ℕ → ℝ
  | 0 => 1
  | t + 1 => clip (iterate ω t - convexRate 2 3 t * (iterate ω t - response t ω))

/-- The first step lands at either endpoint. For a positive response, the
unconstrained update is `5 / 3` and the projection clips it to one. -/
theorem first_update (ω : Fin T → Bool) (h : 0 < T) :
    iterate ω 1 = if ω ⟨0, h⟩ then 1 else -1 := by
  cases hb : ω ⟨0, h⟩ <;> norm_num [iterate, convexRate, clip, response, h, label, hb]

/-- Derivative of the sampled half squared error at the current iterate. -/
def oracle (ω : Fin T → Bool) (t : ℕ) : ℝ := iterate ω t - response t ω

theorem oracle_derivative (ω : Fin T → Bool) (t : ℕ) :
    HasDerivAt (fun x => (x - response t ω) ^ 2 / 2) (oracle ω t) (iterate ω t) := by
  simpa [oracle] using (((hasDerivAt_id' (iterate ω t)).sub_const (response t ω)).pow 2).div_const 2

private theorem projected_to (n : ℕ) (ω : Fin T → Bool) :
    IsProjectedRun (Metric.closedBall 0 1) n (convexRate 2 3) (iterate ω) (oracle ω) := by
  refine isProjectedRun_iff.mpr ⟨by simp [iterate], ?_⟩
  intro t _
  rw [iterate, smul_eq_mul]
  exact clip_projection _

theorem projected (ω : Fin T → Bool) :
    IsProjectedRun (Metric.closedBall 0 1) T (convexRate 2 3) (iterate ω) (oracle ω) :=
  projected_to T ω

/-- Round `t` uses only the first `t` coin flips, indexed from `0` to `t - 1`. -/
theorem adapted (t : ℕ) : StronglyMeasurable[past T t] (fun ω => iterate ω t) := by
  refine IsProjectedRun.stronglyMeasurable_of_step (past T) (projected_to t) ⟨0, by simp⟩
    (convex_closedBall _ _) Metric.isClosed_closedBall.isComplete stronglyMeasurable_const ?_ t le_rfl
  intro t _ ih
  have hx := ih.mono ((past T).mono (Nat.le_succ t))
  have hy : Measurable[past T (t+1)] (response t) := by
    unfold response
    by_cases h : t < T
    · let i : Fin T := ⟨t, h⟩
      have hi : Measurable[past T (t+1)] (Function.eval i : (Fin T → Bool) → Bool) :=
        (comap_measurable _).mono
          (le_iSup_of_le i (le_iSup_of_le (Nat.lt_succ_self t) le_rfl)) le_rfl
      simpa [h, i, Function.comp_def] using (measurable_of_countable label).comp hi
    simp [h]
  exact hx.sub hy.stronglyMeasurable

/-- Given the past, the sampled derivative has mean equal to the population derivative. -/
theorem unbiased {t : ℕ} (h : t < T) :
    (law T)[fun ω => oracle ω t | past T t] =ᵐ[law T] fun ω => iterate ω t := by
  refine (condExp_sub (f := fun ω => iterate ω t) (g := response t)
    Integrable.of_finite Integrable.of_finite _).trans ?_
  rw [condExp_of_stronglyMeasurable (Filtration.le _ _) (adapted t) Integrable.of_finite]
  filter_upwards [response_mean h] with ω hω
  simp [hω]

private theorem oracle_bound (ω : Fin T → Bool) {t : ℕ} (h : t < T) : ‖oracle ω t‖ ≤ 3 := by
  have hx := (projected ω).mem t h.le
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine (norm_sub_le _ _).trans ?_
  have hy : ‖response t ω‖ = 2 := by
    simp [response, h, label]
    split <;> norm_num
  linarith

theorem oracle_memLp {t : ℕ} (h : t < T) :
    MemLp (fun ω => oracle ω t) 2 (law T) :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 3
    (ae_of_all _ (fun ω => oracle_bound ω h))

theorem second_moment {t : ℕ} (h : t < T) :
    (∫ ω, ‖oracle ω t‖ ^ 2 ∂law T) ≤ (3 : ℝ) ^ 2 := by
  have le : (fun ω : Fin T → Bool => ‖oracle ω t‖ ^ 2) ≤ fun _ => (3 : ℝ) ^ 2 :=
    fun ω => pow_le_pow_left₀ (norm_nonneg _) (oracle_bound ω h) _
  simpa using integral_mono (μ := law T) Integrable.of_finite Integrable.of_finite le

theorem diameter (x : ℝ) (hx : x ∈ Metric.closedBall 0 1) (y : ℝ)
    (hy : y ∈ Metric.closedBall 0 1) : ‖x - y‖ ≤ 2 := by
  simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
  linarith [norm_sub_le x y]

/-- The expected excess population risk of the averaged iterate for every positive horizon. -/
theorem expected_excess (h : 0 < T) :
    (∫ ω, risk (uniformAverage T (iterate ω)) ∂law T) - risk 0 ≤ 9 / Real.sqrt T := by
  have hf : Measurable risk := by
    unfold risk
    fun_prop
  have bound := uniformAverage_conditional_bound (P := law T) (grad := id) (u := 0)
    (x := iterate) (g := oracle) (D := 2) (G := 3)
    (past T) (ae_of_all _ projected) risk_convex hf (by norm_num) (by norm_num) h
    diameter (fun x _ y _ => risk_supports x y) (fun t _ => adapted t)
    (fun _ ht => oracle_memLp ht) (fun _ ht => unbiased ht)
    (fun _ ht => second_moment ht) (by simp)
  rw [show (3 : ℝ) * 3 * 2 / (2 * Real.sqrt T) = 9 / Real.sqrt T by ring] at bound
  linarith only [bound]

end BinaryLeastSquares

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``BinaryLeastSquares.risk_eq, ``BinaryLeastSquares.risk_derivative,
      ``BinaryLeastSquares.risk_min, ``BinaryLeastSquares.first_update,
      ``BinaryLeastSquares.oracle_derivative,
      ``BinaryLeastSquares.expected_excess] do
    let extra := (← collectAxioms name).filter fun a => !allowed.contains a
    unless extra.isEmpty do throwError "{name} depends on additional axioms {extra}"
