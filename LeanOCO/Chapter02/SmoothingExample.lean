module

public import LeanOCO.Chapter02.Descent
public import LeanOCO.Chapter02.UnitBall
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A test instance for the stepsize in Algorithm 6

The clipped quadratic is globally 1/8-Lipschitz. It agrees with the
1-strongly convex quadratic on every shifted domain used in the average.
On the small central interval smoothing therefore adds a constant.
For the printed step δ, the exact error after T projected steps is
(1 - δ)^(2T) / 2048.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open MeasureTheory Metric Filter
open scoped NNReal Gradient Topology

/-- Huber loss with transition radius 1/8. Only the slope is clipped.
The extension is convex and Lipschitz on the whole real line. -/
noncomputable def clippedQuadratic (x : ℝ) : ℝ :=
  let a := min |x| (1/8)
  a * |x| - a ^ 2 / 2

def slowDomain : Set ℝ := Set.Icc (-(1/16)) (1/16)

noncomputable def slowPath (δ : ℝ) (t : ℕ) : ℝ := (1-δ)^t / 32

theorem slowDomain_convex : Convex ℝ slowDomain := convex_Icc _ _

private theorem clipped_support (x : ℝ) {a : ℝ} (ha : a ≤ 1/8) :
    a * |x| - a^2/2 ≤ clippedQuadratic x := by
  unfold clippedQuadratic
  rcases le_total |x| (1/8) with h | h
  · rw [min_eq_left h]
    linarith only [sq_nonneg (|x| - a)]
  · rw [min_eq_right h]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h), sq_nonneg (1/8 - a)]

theorem clippedQuadratic_optimal : 0 ∈ slowDomain ∧ IsMinOn clippedQuadratic slowDomain 0 := by
  refine ⟨by norm_num [slowDomain], ?_⟩
  intro z _
  have h := clipped_support z (a := 0) (by norm_num)
  norm_num at h
  rwa [show clippedQuadratic 0 = 0 by norm_num [clippedQuadratic]]

theorem clippedQuadratic_convex : ConvexOn ℝ Set.univ clippedQuadratic := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let q := min |a*x + b*y| (1/8)
  have hq : 0 ≤ q := by unfold q; positivity
  have he : |a*x + b*y| ≤ a * |x| + b * |y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  have hq' : q ≤ 1/8 := min_le_right _ _
  change q * |a*x + b*y| - q^2/2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left he hq,
    mul_le_mul_of_nonneg_left (clipped_support x hq') ha,
    mul_le_mul_of_nonneg_left (clipped_support y hq') hb, congrArg (fun r => r*q^2) hab]

theorem clippedQuadratic_lipschitz : LipschitzWith (1/8 : ℝ≥0) clippedQuadratic := by
  have h (x y : ℝ) : clippedQuadratic x - clippedQuadratic y ≤ 1/8 * |x - y| := by
    let a := min |x| (1/8)
    have ha : a ≤ 1/8 := min_le_right _ _
    have hb : 0 ≤ a := by unfold a; positivity
    have he := (le_abs_self (|x| - |y|)).trans (abs_abs_sub_abs_le_abs_sub x y)
    change a * |x| - a ^ 2 / 2 - clippedQuadratic y ≤ _
    linarith only [clipped_support y ha,
      mul_le_mul_of_nonneg_left he hb, mul_le_mul_of_nonneg_right ha (abs_nonneg (x-y))]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, abs_le]
  have hy := h y x
  rw [abs_sub_comm y x] at hy
  exact ⟨by linarith only [hy], h x y⟩

theorem clippedQuadratic_eq {x : ℝ} (hx : |x| ≤ 1/8) :
    clippedQuadratic x = x ^ 2 / 2 := by
  simp only [clippedQuadratic, min_eq_left hx, ← sq, sq_abs]
  ring

variable {δ : ℝ}

private theorem clipped_shift (hδ' : δ ≤ 1/16) {x z : ℝ} (hx : x ∈ slowDomain)
    (hz : z ∈ closedBall (0 : ℝ) δ) : clippedQuadratic (x + z) = (x + z)^2 / 2 := by
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hz
  have ha : |x| ≤ 1/16 := abs_le.mpr hx
  exact clippedQuadratic_eq ((abs_add_le x z).trans (by linarith only [ha, hz, hδ']))

/-- Each perturbation stays within the quadratic region. -/
theorem clippedQuadratic_strong (hδ' : δ ≤ 1/16) :
    ∀ z ∈ closedBall (0 : ℝ) δ, StrongConvexOn slowDomain 1 (fun a => clippedQuadratic (a+z)) := by
  intro z hz
  refine ⟨slowDomain_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [clipped_shift hδ' (slowDomain_convex hx hy ha hb hab) hz,
    clipped_shift hδ' hx hz, clipped_shift hδ' hy hz, Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul]
  rw [show b = 1 - a by linarith only [hab]]
  exact le_of_eq (by ring)

variable (μ : Measure ℝ) [μ.IsAddHaarMeasure]

/-- Reflection of the centered ball preserves measure and reverses the integrand. -/
private theorem centered_integral_zero (δ : ℝ) :
    (∫ z in closedBall (0 : ℝ) δ, z ∂μ) = 0 := by
  have hi := Measure.setIntegral_comp_smul μ (fun z : ℝ => z) (closedBall (0 : ℝ) δ)
    (show (-1 : ℝ) ≠ 0 by norm_num)
  rw [_root_.smul_closedBall' (by norm_num : (-1 : ℝ) ≠ 0)] at hi
  simp only [neg_one_smul, neg_zero, norm_neg, norm_one, one_mul, Module.finrank_self,
    pow_one, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hi
  rw [integral_neg (fun z : ℝ => z)] at hi
  linarith only [hi]

/-- On the feasible interval, smoothing changes the objective by a constant. -/
theorem clippedQuadratic_smoothed (hδ : 0 < δ) (hδ' : δ ≤ 1/16) {x : ℝ}
    (hx : x ∈ slowDomain) :
    ballSmooth μ δ clippedQuadratic x - ballSmooth μ δ clippedQuadratic 0 = x^2 / 2 := by
  let S := closedBall (0 : ℝ) δ
  have hi {w : ℝ → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hc (y : ℝ) : Continuous (fun z => clippedQuadratic (y + z)) :=
    clippedQuadratic_lipschitz.continuous.comp (continuous_const.add continuous_id)
  have he : (∫ z in S, clippedQuadratic (x + z) - clippedQuadratic (0 + z) ∂μ) =
      ∫ z in S, x^2 / 2 + x * z ∂μ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro z hz
    dsimp only
    rw [clipped_shift hδ' hx hz, clipped_shift hδ' clippedQuadratic_optimal.1 hz]
    ring
  have hlin : Continuous (fun z : ℝ => x * z) := continuous_const.mul continuous_id
  rw [integral_add (hi (continuous_const (y := x^2 / 2))) (hi hlin), setIntegral_const,
    integral_const_mul, centered_integral_zero μ, mul_zero, add_zero, smul_eq_mul] at he
  rw [ballSmooth_center, ballSmooth_center, ← sub_div, ← integral_sub (hi (hc x)) (hi (hc 0)),
    he, mul_div_cancel_left₀ _ (ball_volume_pos μ hδ).ne']


/-- All the iterates lie in the interior, where the smoothed gradient
agrees with the derivative of the quadratic. -/
theorem clippedQuadratic_gradient (hδ : 0 < δ) (hδ' : δ ≤ 1/16) {x : ℝ}
    (hx : |x| ≤ 1/32) : ∇ (ballSmooth μ δ clippedQuadratic) x = x := by
  let c := ballSmooth μ δ clippedQuadratic 0
  have hd : HasDerivAt (fun z : ℝ => z ^ 2 / 2 + c) x x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).add_const c using 1
    norm_num
  apply HasGradientAt.gradient
  apply HasDerivAt.hasGradientAt'
  apply hd.congr_of_eventuallyEq
  have hh := abs_le.mp hx
  filter_upwards [Ioo_mem_nhds (show -(1/16) < x by linarith)
    (show x < 1/16 by linarith)] with z hz
  exact sub_eq_iff_eq_add.mp (clippedQuadratic_smoothed μ hδ hδ' (Set.Ioo_subset_Icc_self hz))

theorem slowPath_bound (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (t : ℕ) :
    |slowPath δ t| ≤ 1 / 32 := by
  have h0 : 0 ≤ 1 - δ := by linarith
  rw [slowPath, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ h0 (by linarith)) (by norm_num)

theorem slowPath_mem (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (t : ℕ) :
    slowPath δ t ∈ slowDomain :=
  abs_le.mp ((slowPath_bound hδ hδ' t).trans (by norm_num : (1:ℝ) / 32 ≤ 1 / 16))

/-- The printed stepsize gives these actual projected iterates and this
exact error against the minimizer at the origin. -/
theorem smoothing_example (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (T : ℕ) :
    IsGDRun slowDomain (∇ (ballSmooth μ δ clippedQuadratic)) (fun _ => δ) (slowPath δ) T ∧
    clippedQuadratic (slowPath δ T) - clippedQuadratic 0 = (1-δ)^(2*T)/2048 := by
  refine ⟨⟨slowPath_mem hδ hδ' 0, ?_⟩, ?_⟩
  · intro t _
    have he : slowPath δ t - δ • ∇ (ballSmooth μ δ clippedQuadratic) (slowPath δ t) =
        slowPath δ (t+1) := by
      rw [clippedQuadratic_gradient μ hδ hδ' (slowPath_bound hδ hδ' t),
        smul_eq_mul, slowPath, slowPath, pow_succ]
      ring
    rw [he]
    exact ⟨slowPath_mem hδ hδ' _, fun _ _ => by rw [sub_self, norm_zero]; exact norm_nonneg _⟩
  · rw [clippedQuadratic_eq ((slowPath_bound hδ hδ' T).trans (by norm_num)),
      clippedQuadratic_eq (show |(0 : ℝ)| ≤ 1/8 by norm_num), slowPath,
      Nat.mul_comm 2 T, pow_mul]
    ring

end LeanOCO.Chapter02
