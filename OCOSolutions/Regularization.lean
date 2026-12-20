module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import LeanOCO.Chapter05.LocalNorm
public import LeanOCO.Chapter05.Entropy
public import LeanOCO.Chapter05.ExpertFPL
public import LeanOCO.Chapter05.Gaussian
public import LeanOCO.Chapter05.Gauge
public import LeanOptimization.Adaptive.Pseudoinverse
public import LeanOptimization.Adaptive.TraceBudget
public import LeanOCO.Chapter07.Nuclear
public import LeanOCO.Chapter07.TraceSpectrum
public import LeanOCO.Chapter07.Exercises
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Regularization and projection-free optimization

Exercises 5.1–5.11 and 7.1–7.4. Named aliases reuse the
book companion's existing exercise results. New arguments include the exact
exponential maximum, a linear-loss counterexample for Algorithm 13, and
applications of the shared trace inequalities to the full-matrix metric.
-/
set_option autoImplicit false

namespace OCOSolutions.Regularization
open LeanOCO.Chapter05 Finset

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exercise 5.1(a). The support function of an ellipsoid. The inverse
operator is supplied by the Hessian metric, so this includes matrix norms. -/
theorem dualEllipsoid {A : E →L[ℝ] E} {B : E → E}
    (hm : IsHessianMetric A B) (v : E) :
    IsGreatest {r : ℝ | ∃ w, hessianNorm A w ≤ 1 ∧ inner ℝ v w = r}
      (inverseNorm B v) := by
  constructor
  · by_cases hv : v = 0
    · exact ⟨0, by simp [hessianNorm], by simp [hv, inverseNorm]⟩
    have hn : B v ≠ 0 := fun h => hv (by rw [← hm.right_inv v, h, map_zero])
    have hp : 0 < inner ℝ v (B v) := by simpa only [hm.right_inv] using hm.pos _ hn
    let q := inverseNorm B v
    have hq : 0 < q := Real.sqrt_pos.mpr hp
    have hs : inner ℝ v (B v) = q ^ 2 := (Real.sq_sqrt hp.le).symm
    refine ⟨q⁻¹ • B v, ?_, ?_⟩
    · unfold hessianNorm
      rw [map_smul, hm.right_inv, real_inner_smul_left, real_inner_smul_right, hs]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by field_simp; exact le_rfl⟩
    · rw [real_inner_smul_right, hs]
      change q⁻¹ * q ^ 2 = q
      field_simp
  · rintro _ ⟨w, hw, rfl⟩
    exact (hm.pairing v w).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hw)

open Matrix in
/-- Exercise 5.1(a), written with ordinary matrix-vector products and matrix
inversion. The feasible set is the unit ball of the square-root quadratic form. -/
theorem matrixDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ha : A.PosDef) (y : ι → ℝ) :
    IsGreatest {r : ℝ | ∃ x, Real.sqrt (x ⬝ᵥ A *ᵥ x) ≤ 1 ∧ x ⬝ᵥ y = r}
      (Real.sqrt (y ⬝ᵥ A⁻¹ *ᵥ y)) := by
  have hs : A *ᵥ (A⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp ha.isUnit), one_mulVec]
  constructor
  · by_cases hy : y = 0
    · exact ⟨0, by simp, by simp [hy]⟩
    let q := Real.sqrt (y ⬝ᵥ A⁻¹ *ᵥ y)
    have hp : 0 < y ⬝ᵥ A⁻¹ *ᵥ y := by
      simpa only [star_trivial] using ha.inv.dotProduct_mulVec_pos hy
    have hq : 0 < q := Real.sqrt_pos.mpr hp
    have he : (A⁻¹ *ᵥ y) ⬝ᵥ y = q ^ 2 :=
      (dotProduct_comm _ _).trans (Real.sq_sqrt hp.le).symm
    refine ⟨q⁻¹ • (A⁻¹ *ᵥ y), ?_, ?_⟩
    · rw [mulVec_smul, hs, dotProduct_smul, smul_dotProduct, he, smul_eq_mul, smul_eq_mul]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by field_simp; exact le_rfl⟩
    · rw [smul_dotProduct, he, smul_eq_mul]
      change q⁻¹ * q ^ 2 = q
      field_simp
  · rintro _ ⟨x, hx, rfl⟩
    have h := ha.star_dotProduct_mulVec_mul_le x (A⁻¹ *ᵥ y)
    simp only [star_trivial, hs] at h
    have hp : 0 ≤ (A⁻¹ *ᵥ y) ⬝ᵥ y := by
      rw [dotProduct_comm]
      simpa only [star_trivial] using ha.inv.posSemidef.dotProduct_mulVec_nonneg y
    apply Real.le_sqrt_of_sq_le
    rw [sq, dotProduct_comm y]
    exact h.trans (mul_le_of_le_one_left hp (by simpa using (Real.sqrt_le_iff.mp hx).2))

/-- Exercise 5.1(b). The dual norm is the operator norm of the functional. -/
theorem dualPairing {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) (y : F →L[ℝ] ℝ) : |y x| ≤ ‖x‖ * ‖y‖ := by
  simpa only [Real.norm_eq_abs, mul_comm] using y.le_opNorm x

/-- Exercise 5.2. Write the Hessian remainder at a point on the chord
as the squared local norm. Only semidefiniteness is needed for this step. -/
theorem localRemainder [CompleteSpace E] {K : Set E} {R : E → ℝ} {dR : E → E}
    {H : E → E →L[ℝ] E} (hK : Convex ℝ K)
    (hg : ∀ w ∈ K, HasGradientAt R (dR w) w)
    (hh : ∀ w ∈ K, HasFDerivAt dR (H w) w)
    (hp : ∀ w ∈ K, ∀ v, 0 ≤ inner ℝ (H w v) v) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, y + c • (x - y) ∈ K ∧
      bregman R dR x y = hessianNorm (H (y + c • (x - y))) (x - y) ^ 2 / 2 := by
  obtain ⟨c, hc, hz, he⟩ := bregman_intermediate hK hg hh hx hy
  exact ⟨c, hc, hz, by rw [hessianNorm, Real.sq_sqrt (hp _ hz _), he]⟩

/-- Exercise 5.3. The divergence and its full set of minimizers. -/
theorem shiftedQuadratic (K : Set E) (c x y : E) :
    let D := fun z => bregman (fun u : E => ‖u - c‖ ^ 2 / 2) (fun u => u - c) z y
    D x = ‖x - y‖ ^ 2 / 2 ∧
    ((∀ z ∈ K, D x ≤ D z) ↔ ∀ z ∈ K, ‖x - y‖ ≤ ‖z - y‖) :=
  ⟨bregman_quadratic_center c x y, bregman_quadratic_projection_iff c x y⟩

/-- Exercise 5.4. The first update overshoots the right endpoint.
On the second step the lazy method retains the overshoot. -/
theorem differentPredictions :
    let K := Set.Icc (-1 : ℝ) 1
    let R := fun z : ℝ => ‖z‖ ^ 2 / 2
    let g := fun t : ℕ => if t = 0 then (-2 : ℝ) else 1
    ∃ a b u v, IsAgileOMDRun K R id 1 2 a u g ∧
      IsLazyOMDRun K R id g b v 1 2 ∧ a 2 = 0 ∧ b 2 = 1 := by
  let a : ℕ → ℝ := fun t => if t = 1 then 1 else 0
  let b : ℕ → ℝ := fun t => if t = 0 then 0 else 1
  let u : ℕ → ℝ := fun t => if t = 1 then 2 else 0
  let v : ℕ → ℝ := fun t => if t = 1 then 2 else b t
  have hp (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : ‖(1 : ℝ) - 2‖ ^ 2 ≤ ‖z - 2‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hz.2]
  dsimp only
  refine ⟨a, b, u, v, ⟨rfl, ?_, ?_, ?_⟩, ⟨zero_lt_one, rfl, ?_, ?_, ?_⟩, by norm_num [a], by norm_num [b]⟩
  · intro t ht
    interval_cases t <;> norm_num [a]
  · intro t ht z hz
    rw [bregman_quadratic, bregman_quadratic, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    interval_cases t <;> first | exact hp z hz | norm_num [a, u]; positivity
  · intro t ht
    interval_cases t <;> norm_num [a, u]
  · intro t ht
    interval_cases t <;> norm_num [b, v]
  · intro t ht
    interval_cases t <;> norm_num [b]
  · intro t ht z hz
    rw [bregman_quadratic, bregman_quadratic, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    interval_cases t <;> first | exact hp z hz | norm_num [b, v]; positivity
end Geometry

section Entropy
open Filter Topology
variable {ι : Type*} [Fintype ι] {x y : ι → ℝ}

/-- Directly identify the book's entropy divergence with the first-order
remainder, taking the derivative in the ambient positive orthant. -/
theorem entropyDifferential (x y : ι → ℝ) (hy : ∀ i, 0 < y i) :
    entropyDiv x y = negEntropy x - negEntropy y -
      fderiv ℝ negEntropy y (x - y) := by
  have hd : HasFDerivAt negEntropy
      (∑ i, (Real.log (y i) + 1) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y := by
    refine HasFDerivAt.fun_sum (A := fun i (z : ι → ℝ) => z i * Real.log (z i)) ?_
    intro i _
    exact (Real.hasDerivAt_mul_log (hy i).ne').comp_hasFDerivAt y
      (hasFDerivAt_apply (𝕜 := ℝ) i y)
  rw [entropyDiv_eq, hd.fderiv, _root_.sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, smul_eq_mul, add_comm _ (1 : ℝ)]

/-- Exercise 5.5. Entropy divergence at a positive base point. -/
alias entropyIdentity := LeanOCO.Chapter05.entropyDiv_eq_relativeEntropy

/-- Fix the first argument x. At y, coordinates where x vanishes contribute
zero even if y also vanishes. This covers every finite boundary value. -/
theorem entropyFiniteBoundary {α : Type*} {l : Filter α} {w : α → ι → ℝ}
    (hx : InSimplex x) (h : ∀ i, x i ≠ 0 → 0 < y i)
    (hw : ∀ᶠ a in l, InSimplex (w a) ∧ ∀ i, 0 < w a i)
    (ht : Tendsto w l (𝓝 y)) :
    Tendsto (fun a => entropyDiv x (w a)) l (𝓝 (∑ i, x i * Real.log (x i / y i))) := by
  have he : (fun a => entropyDiv x (w a)) =ᶠ[l]
      (fun a => ∑ i, x i * Real.log (x i / w a i)) := by
    filter_upwards [hw] with a ha
    exact entropyIdentity hx ha.1 ha.2
  apply Tendsto.congr' he.symm
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : x i = 0
  · simp only [hi, zero_mul]; exact tendsto_const_nhds
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.div
    (tendsto_pi_nhds.mp ht i) (h i hi).ne').log (div_ne_zero hi (h i hi).ne'))

/-- A missing positive coordinate forces divergence to positive infinity.
No extension of the gradient to a zero coordinate is used. -/
theorem entropyInfiniteBoundary {α : Type*} {l : Filter α} {w : α → ι → ℝ}
    (hx : InSimplex x) (i : ι) (hi : 0 < x i) (hy : y i = 0)
    (hw : ∀ᶠ a in l, ∀ j, 0 < w a j) (ht : Tendsto w l (𝓝 y)) :
    Tendsto (fun a => entropyDiv x (w a)) l atTop := by
  have hz : Tendsto (fun a => w a i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [hy] using tendsto_pi_nhds.mp ht i,
      hw.mono (fun _ h => h i)⟩
  have hu : Tendsto (fun a => -(x i) * Real.log (w a i)) l atTop :=
    (Real.tendsto_log_nhdsGT_zero.comp hz).const_mul_atBot_of_neg (neg_neg_of_pos hi)
  refine tendsto_atTop_mono' l ?_ (hu.atTop_add (tendsto_const_nhds
    (x := x i * Real.log (x i) - x i)))
  filter_upwards [hw] with a ha
  refine le_trans ?_ (single_le_sum (f := fun j => entropyTerm (x j) (w a j))
    (fun j _ => entropyTerm_nonneg (hx.1 j) (ha j)) (mem_univ i))
  unfold entropyTerm
  linarith only [ha i]

/-- The diameter is an attained maximum including on a one-point simplex. -/
theorem entropyDiameter (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsGreatest {r : ℝ | ∃ x y : ι → ℝ, InSimplex x ∧ InSimplex y ∧
      negEntropy x - negEntropy y = r} (Real.log (Fintype.card ι)) := by
  refine ⟨negEntropy_diameter_attained, ?_⟩
  rintro _ ⟨x, y, hx, hy, rfl⟩
  exact negEntropy_diameter hx hy

/-- The unique projection of arbitrary positive weights is normalization. -/
alias entropyProjection := LeanOCO.Chapter05.entropy_projection_iff

end Entropy

section Gaussian
open MeasureTheory ProbabilityTheory FPL

/-- Exercise 5.6. The strict moment estimate and the sensitivity constant
one, both for the same normalized Gaussian density. -/
theorem gaussianBounds (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (∫ x : E, ‖x‖ ∂stdGaussian E) < Real.sqrt (Module.finrank ℝ E) ∧
    ∀ v : E, (∫ x, |gaussianDensity x - gaussianDensity (x - v)|) ≤ ‖v‖ := by
  refine ⟨gaussian_moment_lt E, fun v => ?_⟩
  simpa only [one_mul] using (gaussian_stable E).sensitivity v
end Gaussian

section Exponential
open MeasureTheory ExpertFPL Filter Topology Real
open scoped ENNReal

/-- Exercise 5.7. The original estimate for any probability law with
the unit exponential survival function. -/
alias exponentialMaximumBound := LeanOCO.Chapter05.ExpertFPL.expected_max_unit

/-- Primitive of the survival probability of the maximum. Differentiating
one more summand subtracts the next power from the geometric series. -/
private noncomputable def primitive (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range n, (1 - exp (-t)) ^ (k + 1) / ((k : ℝ) + 1)

private theorem derivativePrimitive (n : ℕ) (t : ℝ) :
    HasDerivAt (primitive n) (1 - (1 - exp (-t)) ^ n) t := by
  induction n with
  | zero =>
    rw [show primitive 0 = (fun _ => (0 : ℝ)) from funext (by simp [primitive]), pow_zero, sub_self]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have he : HasDerivAt (fun x : ℝ => 1 - exp (-x)) (exp (-t)) t := by
      simpa using ((hasDerivAt_id' t).neg.exp.const_sub 1)
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : primitive (n + 1) =
        (fun x => primitive n x + (1 - exp (-x)) ^ (n+1) / ((n : ℝ) + 1)) :=
      funext fun _ => sum_range_succ _ n
    rw [hf]
    convert ih.add (((he.pow (n + 1)).div_const ((n : ℝ) + 1))) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

private theorem maximumIntegral (n : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), 1 - (1 - exp (-t)) ^ n) =
      ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
  have hs : Tendsto (primitive n) atTop (𝓝 (∑ k ∈ range n, 1 / ((k : ℝ) + 1))) := by
    unfold primitive
    refine tendsto_finsetSum _ fun k _ => ?_
    simpa only [sub_zero, one_pow] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero).pow
        (k+1)).div_const ((k : ℝ) + 1)
  have hnonneg (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      0 ≤ 1 - (1 - exp (-t)) ^ n := by
    have hn : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hn) (sub_le_self _ (exp_pos _).le))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => derivativePrimitive n t) hnonneg hs]
  simp [primitive]

variable (ι : Type*) [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem exponentialSupport (h : IsExponential μ 1) : ∀ᵐ z ∂μ, 0 ≤ z := by
  refine (ae_iff_prob_eq_one (measurableSet_setOfPred.mp measurableSet_Ici)).mpr ?_
  change μ (Set.Ici 0) = 1
  simpa using h 0

private theorem maximumSurvival (h : IsExponential μ 1) {t : ℝ} (ht : 0 < t) :
    (noise ι μ).real {x | t ≤ ‖x‖} = 1 - (1 - exp (-t)) ^ Fintype.card ι := by
  let S := {z : ℝ | ‖z‖ < t}
  have hs : μ.real S = 1 - exp (-t) := by
    have he : S =ᵐ[μ] (Set.Ici t)ᶜ := by
      filter_upwards [exponentialSupport h] with z hz
      simp [S, Real.norm_eq_abs, abs_of_nonneg hz]
    rw [measureReal_def, measure_congr he, ← measureReal_def,
      measureReal_compl measurableSet_Ici, probReal_univ,
      measureReal_def, h t, max_eq_left ht.le, neg_one_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  have hp : {x : ι → ℝ | ‖x‖ < t} = Set.univ.pi (fun _ : ι => S) := by
    ext x
    simp [Set.mem_pi, S, pi_norm_lt_iff ht]
  have hc : {x : ι → ℝ | t ≤ ‖x‖} = {x : ι → ℝ | ‖x‖ < t}ᶜ := by
    ext; simp
  rw [hc, measureReal_compl (measurableSet_lt measurable_norm measurable_const),
    probReal_univ, hp, measureReal_def, noise, Measure.pi_pi, prod_const, card_univ,
    ENNReal.toReal_pow, ← measureReal_def, hs]

/-- Exercise 5.7, extra credit. The maximum of independent unit exponentials
has mean equal to the harmonic sum. This also works for the empty product. -/
theorem exponentialMaximumExact (h : IsExponential μ 1) :
    (∫ x, ‖x‖ ∂noise ι μ) = ∑ k ∈ range (Fintype.card ι), 1 / ((k : ℝ) + 1) := by
  have hi : Integrable (fun z : ℝ => z) μ := by
    apply (h.integrable zero_lt_one).congr
    filter_upwards [exponentialSupport h] with z hz
    exact max_eq_left hz
  have hp : Integrable (fun x : ι → ℝ => x) (noise ι μ) := by
    refine integrable_pi_iff.mpr fun i => ?_
    exact ((measurePreserving_eval (fun _ : ι => μ) i).integrable_comp
      hi.aestronglyMeasurable).mpr hi
  rw [hp.norm.integral_eq_integral_meas_le (.of_forall norm_nonneg),
    ← maximumIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => maximumSurvival ι h ht)
end Exponential

/-- Exercise 5.8. All four norm properties, including separation of points,
are equivalent to convexity under the stated compactness, symmetry, interior
and segment assumptions. -/
alias gaugeNormIffConvex := LeanOCO.Chapter05.gauge_isNorm_iff_convex

section LowerBound

/-- Choose a slope so that the threshold lies strictly between two adjacent
levels. The slope remains bounded away from zero uniformly in the step size. -/
private theorem chooseLevels {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (a : ℝ), 1/3 ≤ a ∧ a ≤ 1 ∧
      n * a < 1 / η ∧ 1 / η < (n + 1 : ℝ) * a := by
  let L := 1 / η
  have hL : 0 < L := by unfold L; positivity
  by_cases h : L < 1
  · exact ⟨0, 1, by norm_num, le_rfl, by simpa [L] using hL, by simpa [L] using h⟩
  let n := ⌈L⌉₊
  have hn : L ≤ (n : ℝ) := Nat.le_ceil L
  have hn' : (n : ℝ) < L + 1 := Nat.ceil_lt_add_one hL.le
  have hd : 0 < (n : ℝ) + 1/2 := by positivity
  have hl : 1 ≤ L := le_of_not_gt h
  refine ⟨n, L / (n + 1/2 : ℝ), (le_div_iff₀ hd).mpr (by linarith),
    (div_le_iff₀ hd).mpr (by linarith), ?_, ?_⟩
  · change (n : ℝ) * (L / _) < L
    rw [← mul_div_assoc, div_lt_iff₀ hd]
    linarith
  · change L < ((n : ℝ) + 1) * (L / _)
    rw [← mul_div_assoc, lt_div_iff₀ hd]
    linarith

/-- The cumulative loss slope is minus this counter times a. It increases
to n+1, then alternates between n and n+1, independently of any play. -/
private def level (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if level n t ≤ n then level n t + 1 else n

private theorem level_bound (n t : ℕ) : level n t ≤ n + 1 := by
  cases t with
  | zero => simp [level]
  | succ t => rw [level]; split <;> omega

private noncomputable def slope (n : ℕ) (a : ℝ) (t : ℕ) :=
  if level n t ≤ n then -a else a

private theorem objectiveFormula (η a : ℝ) (n t : ℕ) (z : ℝ) :
    rftlObjective (fun x : ℝ => |x|) (slope n a) η t z =
      |z| - η * (level n t * a) * z := by
  induction t with
  | zero => simp [rftlObjective, level]
  | succ t ih =>
    rw [rftlObjective_succ, ih, level, Real.inner_apply]
    unfold slope
    by_cases h : level n t ≤ n
    · simp only [ite_eq_left h, Nat.cast_add, Nat.cast_one]; ring
    · have hv : level n t = n + 1 := by have := level_bound n t; omega
      rw [ite_eq_right h, ite_eq_right h, hv, Nat.cast_add, Nat.cast_one]
      ring

/-- Exercise 5.9. An oblivious sequence of unit-bounded linear losses
forces every trajectory, with any fixed positive step size, to incur
at least T/6 regret even against the single feasible comparator 1/2. -/
theorem linearNormRegret {η : ℝ} (hη : 0 < η) :
    ∃ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) ∧ ∀ T : ℕ,
      (∃ x, IsRFTLRun (Set.Icc (-1) 1) (fun z : ℝ => |z|) g x η T) ∧
      ∀ x, IsRFTLRun (Set.Icc (-1) 1) (fun z : ℝ => |z|) g x η T →
        (T : ℝ) / 6 ≤ ∑ t ∈ range T, (g t * x t - g t * (1/2)) := by
  obtain ⟨n, a, ha, ha', hb, hc⟩ := chooseLevels hη
  have hp : 0 ≤ a := by linarith
  refine ⟨slope n a, fun t => ?_, fun T => ⟨?_, fun x run => ?_⟩⟩
  · unfold slope
    split <;> simpa [abs_of_nonneg hp]
  · exact exists_rftlRun isCompact_Icc ⟨0, by norm_num⟩ continuous_abs.continuousOn hη _ _
  calc
    (T : ℝ) / 6 = ∑ _t ∈ range T, (1/6 : ℝ) := by simp; ring
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro t ht
      have hT := (mem_range.mp ht).le
      have hm := (run.mem t hT).2
      by_cases h : level n t ≤ n
      · have hl : η * (level n t * a) < 1 := by
          rw [mul_comm]
          apply (lt_div_iff₀ hη).mp
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp) hb
        have hzero := run.optimal t hT 0 (by norm_num)
        rw [objectiveFormula, objectiveFormula, abs_zero, mul_zero, sub_zero] at hzero
        have hx : x t ≤ 0 := by
          by_contra! hn
          linarith only [hzero, le_abs_self (x t), mul_lt_mul_of_pos_right hl hn]
        rw [slope, ite_eq_left h]
        linarith only [ha, mul_nonpos_of_nonneg_of_nonpos hp hx]
      · have hv : level n t = n + 1 := by have := level_bound n t; omega
        have hl : 1 < η * (level n t * a) := by
          rw [hv, Nat.cast_add, Nat.cast_one, mul_comm]
          exact (div_lt_iff₀ hη).mp hc
        have hone := run.optimal t hT 1 (by norm_num)
        rw [objectiveFormula, objectiveFormula, abs_one, mul_one] at hone
        have hx : x t = 1 := by
          apply hm.eq_of_not_lt
          intro hlt
          linarith only [hone, le_abs_self (x t), mul_lt_mul_of_pos_right hl (sub_pos.mpr hlt)]
        rw [slope, ite_eq_right h, hx]
        linarith only [ha]

/-- Same conclusion with the literal Minkowski gauge of the interval. -/
theorem gaugeLinearLowerBound {η : ℝ} (hη : 0 < η) :
    let K := Set.Icc (-1 : ℝ) 1
    ∃ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) ∧ ∀ T : ℕ,
      (∃ x, IsRFTLRun K (gauge K) g x η T) ∧
      ∀ x, IsRFTLRun K (gauge K) g x η T →
        (T : ℝ) / 6 ≤ ∑ t ∈ range T, (g t * x t - g t * (1/2)) := by
  have he : gauge (Set.Icc (-1 : ℝ) 1) = fun z => |z| := by
    funext z
    rw [← Real.closedBall_zero_eq_Icc, gauge_closedBall zero_le_one, div_one, Real.norm_eq_abs]
  dsimp only
  rw [he]
  exact linearNormRegret hη
end LowerBound

section Trace
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

/-- Exercise 5.10(a). Monotonicity in the Loewner order, including the
singular case. -/
theorem rootMonotone (hb : 0 ≤ B) (hab : B ≤ A) : CFC.sqrt B ≤ CFC.sqrt A := by
  exact LeanOptimization.Adaptive.PSD.sqrt_mono hb hab

/-- Exercise 5.10(b). No simultaneous diagonalization is assumed. -/
theorem rootTraceInequality (ha : A.PosDef) (hab : B ≤ A) :
    2 * (CFC.sqrt (A - B)).trace + ((CFC.sqrt A)⁻¹ * B).trace ≤ 2 * (CFC.sqrt A).trace := by
  have hd : 0 ≤ A - B := (Matrix.le_iff.mp hab).nonneg
  have hp := LeanOptimization.Adaptive.sqrt_posDef ha
  have h := LeanOptimization.Adaptive.trace_sqrt_tangent ha hd
  have hu := (isUnit_iff_isUnit_det _).mp hp.isUnit
  have he : (CFC.sqrt A)⁻¹ * A = CFC.sqrt A :=
    (congrArg (fun M => (CFC.sqrt A)⁻¹ * M)
      (CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg).symm).trans
        (nonsing_inv_mul_cancel_left _ _ hu)
  rw [Matrix.mul_sub, he, trace_sub] at h
  linarith only [h]

/-- Exercise 5.11. The normalized square root attains the optimum, and
every other feasible matrix has a strictly greater objective. -/
theorem optimalTraceBudget [Nonempty ι] (ha : A.PosDef) :
    let P := CFC.sqrt A
    let Y := P.trace⁻¹ • P
    Y.PosDef ∧ Y.trace = 1 ∧ (Y⁻¹ * A).trace = P.trace ^ 2 ∧
      ∀ X : Matrix ι ι ℝ, X.PosDef → X.trace ≤ 1 →
        P.trace ^ 2 ≤ (X⁻¹ * A).trace ∧ ((X⁻¹ * A).trace = P.trace ^ 2 → X = Y) := by
  simpa only [div_one] using LeanOptimization.Adaptive.optimal_trace_budget ha zero_lt_one
end Trace

/-- Exercise 7.1. Mathlib singular values, counted with multiplicity. -/
alias nuclearRank := LeanOCO.Chapter07.nuclear_le_rank

/-- Exercise 7.2. The two trace formulas, using an arbitrary supplied SVD
with orthonormal columns and nonnegative diagonal, including zero entries. -/
alias nuclearTrace := LeanOCO.Chapter07.nuclear_trace_of_svd

section SingularValues
open Matrix
open scoped MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem traceRootSpectrum {A : Matrix ι ι ℝ} (ha : A.PosSemidef) :
    (CFC.sqrt A).trace = (A.charpoly.roots.map Real.sqrt).sum := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A, ha.1.cfc_eq,
    IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, trace_diagonal, ha.1.roots_charpoly_eq_eigenvalues]
  simp [Function.comp_def, max_eq_left (ha.eigenvalues_nonneg _)]

private theorem zeroRoots (q : Polynomial ℝ) (hq : q ≠ 0) (n : ℕ) :
    ((Polynomial.X ^ n * q).roots.map Real.sqrt).sum = (q.roots.map Real.sqrt).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hq),
    Polynomial.roots_X_pow]
  have h : (Multiset.map Real.sqrt (n • ({0} : Multiset ℝ))).sum = 0 := by
    induction n with
    | zero => simp
    | succ k ih => simp [succ_nsmul, ih]
  simp [h]

private theorem sameEigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F G : E →ₗ[ℝ] E}
    (hf : F.IsSymmetric) (hg : G.IsSymmetric) (he : F = G)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    hf.eigenvalues hn i = hg.eigenvalues hn i := by
  subst G
  rfl

/-- The trace identity follows from the characteristic polynomial
identity for rectangular products. Extra zero eigenvalues contribute zero. -/
theorem gramRootTraces (X : Matrix ι κ ℝ) :
    (CFC.sqrt (X * Xᴴ)).trace = (CFC.sqrt (Xᴴ * X)).trace := by
  rw [traceRootSpectrum (posSemidef_self_mul_conjTranspose X),
    traceRootSpectrum (posSemidef_conjTranspose_mul_self X),
    ← zeroRoots _ (charpoly_monic _).ne_zero (Fintype.card κ),
    charpoly_mul_comm', zeroRoots _ (charpoly_monic _).ne_zero]

/-- Exercise 7.2 without a supplied SVD. The same Mathlib singular values
as in Exercise 7.1 give both trace formulas for every real rectangular matrix. -/
theorem nuclearTraceAll (X : Matrix ι κ ℝ) :
    let s := X.toEuclideanLin.singularValues
    (CFC.sqrt (X * Xᴴ)).trace = ∑ i ∈ s.support, s i ∧
    (CFC.sqrt (Xᴴ * X)).trace = ∑ i ∈ s.support, s i := by
  let T := X.toEuclideanLin
  have hn : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have ha := (posSemidef_conjTranspose_mul_self X).isHermitian
  have he : (Xᴴ * X).toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact Matrix.toLpLin_mul 2 2 2 _ _
  have hroot : (CFC.sqrt (Xᴴ * X)).trace = ∑ i ∈ T.singularValues.support, T.singularValues i := by
    rw [traceRootSpectrum (posSemidef_conjTranspose_mul_self X), ha.roots_charpoly_eq_eigenvalues₀]
    have hs : T.singularValues.support ⊆ range (Fintype.card κ) := by
      intro i hi
      exact mem_range.mpr (by
        by_contra! h
        exact (Finsupp.mem_support_iff.mp hi) (T.singularValues_of_finrank_le (hn.trans_le h)))
    rw [sum_subset hs (fun _ _ h => Finsupp.notMem_support_iff.mp h),
      ← Fin.sum_univ_eq_sum_range]
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
    change ∑ i, Real.sqrt (ha.eigenvalues₀ i) =
      ∑ i : Fin (Fintype.card κ), T.singularValues i
    refine Fintype.sum_congr _ _ (fun i => ?_)
    rw [T.singularValues_fin hn, Matrix.IsHermitian.eigenvalues₀]
    congr 1
    exact sameEigenvalues _ _ he hn i
  exact ⟨(gramRootTraces X).trans hroot, hroot⟩
end SingularValues

/-- Exercise 7.3(a). The two optimization problems have exactly the same
upper bounds on their objective values. -/
alias spectrahedronReduction := LeanOCO.Chapter07.traceBudget_upper_iff

/-- Exercise 7.3(b). For the symmetric part, choose a top unit eigenvector
and return zero when the associated value is negative. -/
alias spectrahedronOracle := LeanOCO.Chapter07.traceBudget_oracle

open LeanOCO.Chapter07 in
/-- Exercise 7.3. The two attained values are both max(0, λ), where λ
is an eigenvalue maximizing the Rayleigh quotient of the symmetric part.
This includes negative definite objectives. -/
theorem commonSpectralMaximum {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (g : FrobeniusMatrix ι) :
    ∃ (v : EuclideanSpace ℝ ι) (r : ℝ), ‖v‖ = 1 ∧
      (symMatrix g).toEuclideanLin v = r • v ∧
      (∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → rayleigh g w ≤ r) ∧
      IsGreatest {s : ℝ | ∃ z : FrobeniusMatrix ι, (squareMatrix z).PosSemidef ∧
        (∑ i, z (i, i)) ≤ 1 ∧ inner ℝ g z = s} (max 0 r) ∧
      IsGreatest {s : ℝ | ∃ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 ∧ rayleigh g x = s}
        (max 0 r) := by
  obtain ⟨v, r, hv, he, hm⟩ := exists_top_direction g
  have hr : rayleigh g v = r := by
    rw [rayleigh_symMatrix, he, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hv, one_pow, mul_one]
  rw [hr] at hm
  obtain ⟨u, _, hu, _, hopt⟩ := traceBudget_oracle g
  let Z := if 0 ≤ rayleigh g u then outerSquare u else 0
  have hz : (squareMatrix Z).PosSemidef ∧ (∑ i, Z (i, i)) ≤ 1 ∧
      ∀ z : FrobeniusMatrix ι, (squareMatrix z).PosSemidef → (∑ i, z (i, i)) ≤ 1 →
        inner ℝ g z ≤ inner ℝ g Z := hopt
  have hle : inner ℝ g Z ≤ max 0 r := by
    unfold Z
    split
    · exact (hm u hu).trans (le_max_right _ _)
    · rw [inner_zero_right]; exact le_max_left _ _
  have hbound := (traceBudget_upper_iff g (inner ℝ g Z)).mp hz.2.2
  obtain ⟨x, hx, hval⟩ : ∃ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 ∧ rayleigh g x = max 0 r := by
    rcases le_total 0 r with h | h
    · exact ⟨v, hv.le, hr.trans (max_eq_right h).symm⟩
    · exact ⟨0, by simp, by simp [rayleigh_symMatrix, max_eq_left h]⟩
  refine ⟨v, r, hv, he, hm, ⟨⟨Z, hz.1, hz.2.1, hle.antisymm (hval ▸ hbound x hx)⟩, ?_⟩,
    ⟨⟨x, hx, hval⟩, ?_⟩⟩
  · rintro _ ⟨z, hp, ht, rfl⟩
    exact (hz.2.2 z hp ht).trans hle
  · rintro _ ⟨w, hw, rfl⟩
    exact (hbound w hw).trans hle

/-- Exercise 7.4. The inequality holds even for real times at least one. -/
alias powerSchedule := LeanOCO.Chapter07.power_schedule

end OCOSolutions.Regularization
