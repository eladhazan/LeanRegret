module

public import LeanOCO.Chapter02.Reduction
public import LeanOCO.Chapter02.SmoothingExample

/-!
# Why Algorithm 6 must scale the step size

Hazan, *Introduction to Online Convex Optimization*, §2.4.2.
For fixed d = α = 1 and G = 1/8, using the smoothing radius itself
as the step size can produce gaps larger than any constant multiple
of log(T)/T along an unbounded sequence of horizons.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Filter Asymptotics
open scoped Gradient NNReal

/-- At every horizon of interest, smoothing remains inside the quadratic
part of the example. -/
theorem slowRate_delta {T : ℕ} (ht : 2 ≤ T) :
    0 < Real.log T / (8 * T) ∧ Real.log T / (8 * T) ≤ 1 / 16 := by
  have ht' : 1 < (T : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (T : ℝ) := by linarith
  have hlog := Real.log_pos ht'
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 8 * (T : ℝ))).mpr ?_⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < (T : ℝ) / 2 by positivity)
  rw [Real.log_div ht0.ne' (by norm_num)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log_one_sub_ge {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 16) :
    -(2 * δ) ≤ Real.log (1 - δ) := by
  have he : 0 < 1 - δ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [Real.log_inv] at h
  have hi : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [← one_div, div_le_iff₀ he]
    nlinarith
  linarith only [h, hi]

/-- At the printed step, the quadratic objective gap decays no faster
than this inverse-square-root lower bound. -/
theorem slowRate_lower {T : ℕ} (ht : 2 ≤ T) :
    1 / (2048 * Real.sqrt T) ≤ (1 - Real.log T / (8 * T)) ^ (2 * T) / 2048 := by
  have ht0 : 0 < T := by omega
  have ht' : 0 < (T : ℝ) := by positivity
  obtain ⟨hd, hd'⟩ := slowRate_delta ht
  let δ := Real.log T / (8 * T)
  have he : 0 < 1 - δ := by unfold δ; linarith only [hd']
  have hi : -(Real.log T / 2) ≤ ((2 * T : ℕ) : ℝ) * Real.log (1 - δ) := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (log_one_sub_ge hd hd') (by positivity))
    unfold δ
    push_cast
    field_simp
    ring
  have hs := Real.exp_le_exp.mpr hi
  rw [Real.exp_neg, ← Real.log_sqrt ht'.le, Real.exp_log (Real.sqrt_pos.mpr ht'),
    Real.exp_nat_mul, Real.exp_log he] at hs
  change _ ≤ (1 - δ) ^ (2 * T) / 2048
  rw [mul_comm (2048 : ℝ), ← div_div, one_div]
  exact div_le_div_of_nonneg_right hs (by norm_num)

/-- A fourth-power horizon beats any proposed big-O constant. -/
theorem slowRate_largeHorizon {C : ℝ} (hc : 0 < C) (N : ℕ) :
    ∃ T : ℕ, N < T ∧ 2 ≤ T ∧ C * (Real.log T / T) < 1 / (2048 * Real.sqrt T) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) + 2 + 8192 * C)
  have hmn : N + 1 < m := by
    exact_mod_cast (show (N : ℝ) + 1 < m by linarith)
  have hmc : 8192 * C < m := by linarith only [hm, Nat.cast_nonneg (α := ℝ) N]
  have hm0 : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := by positivity
  have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide) _
  refine ⟨m ^ 4, by omega, by omega, ?_⟩
  rw [Nat.cast_pow, Real.log_pow, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  norm_num
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_self hm'.le) hc.le
  field_simp
  linarith only [mul_lt_mul_of_pos_right hmc hm', hlog]

/-- The lower estimate precludes the asymptotic rate in Lemma 2.9. -/
theorem not_isBigO_of_slowRate {gap : ℕ → ℝ}
    (hl : ∀ T : ℕ, 2 ≤ T → 1 / (2048 * Real.sqrt T) ≤ gap T) :
    ¬ (gap =O[atTop] (fun T : ℕ => Real.log T / T)) := by
  intro h
  obtain ⟨c, hc, he⟩ := isBigO_iff'.mp h
  obtain ⟨N, hn⟩ := eventually_atTop.1 he
  obtain ⟨T, ht, ht', hgap⟩ := slowRate_largeHorizon hc N
  have hbound := hn T ht.le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by omega))
  have hl' := hl T ht'
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log T / T by positivity)] at hbound
  exact (not_lt_of_ge ((le_abs_self _).trans hbound)) (hgap.trans_le hl')

open MeasureTheory Metric

/-- Smoothing radius of Lemma 2.9 with the fixed values d = α = 1 and
G = 1/8. This same radius is used as the step in Algorithm 6. -/
noncomputable def slowRadius (T : ℕ) : ℝ := smoothingRadius 1 (1/8) 1 T

theorem slowRadius_eq (T : ℕ) : slowRadius T = Real.log T / (8 * T) := by
  simp only [slowRadius, smoothingRadius, Nat.cast_one, one_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Last-iterate loss gap for the same objective and same starting point
at every horizon. -/
noncomputable def slowGap (T : ℕ) : ℝ :=
  clippedQuadratic (slowPath (slowRadius T) T) - clippedQuadratic 0

variable (μ : Measure ℝ) [μ.IsAddHaarMeasure]

/-- At every horizon, this is a valid projected run on the actual ball
average, starting from 1/32 and using the step in Algorithm 6. -/
theorem slowRate_run {T : ℕ} (ht : 2 ≤ T) :
    slowPath (slowRadius T) 0 = 1 / 32 ∧
    (∀ z ∈ closedBall (0 : ℝ) (slowRadius T),
      StrongConvexOn slowDomain 1 (fun a => clippedQuadratic (a + z))) ∧
    IsGDRun slowDomain (∇ (ballSmooth μ (slowRadius T) clippedQuadratic))
      (fun _ => slowRadius T) (slowPath (slowRadius T)) T ∧
    1 / (2048 * Real.sqrt T) ≤ slowGap T := by
  rw [slowGap, slowRadius_eq]
  obtain ⟨hd, hd'⟩ := slowRate_delta ht
  obtain ⟨hr, he⟩ := smoothing_example μ hd hd' T
  exact ⟨by simp [slowPath], clippedQuadratic_strong hd', hr, (slowRate_lower ht).trans_eq he.symm⟩

/-- No positive constant gives an eventual log(T)/T bound even on this
one problem. The objective, feasible set and initial point are fixed. -/
theorem smoothing_example_not_isBigO :
    LipschitzWith (1/8 : ℝ≥0) clippedQuadratic ∧ ConvexOn ℝ Set.univ clippedQuadratic ∧
    Convex ℝ slowDomain ∧
    (0 ∈ slowDomain ∧ IsMinOn clippedQuadratic slowDomain 0) ∧
    (∀ T : ℕ, 2 ≤ T →
      (∀ z ∈ closedBall (0 : ℝ) (slowRadius T),
        StrongConvexOn slowDomain 1 (fun a => clippedQuadratic (a + z))) ∧
      IsGDRun slowDomain (∇ (ballSmooth μ (slowRadius T) clippedQuadratic))
        (fun _ => slowRadius T) (slowPath (slowRadius T)) T) ∧
    ¬ (slowGap =O[atTop] (fun T : ℕ => Real.log T / T)) := by
  refine ⟨clippedQuadratic_lipschitz, clippedQuadratic_convex, slowDomain_convex, clippedQuadratic_optimal, ?_, ?_⟩
  · intro T ht
    obtain ⟨_, hc, hr, _⟩ := slowRate_run μ ht
    exact ⟨hc, hr⟩
  · exact not_isBigO_of_slowRate (fun _ ht => (slowRate_run μ ht).2.2.2)

end LeanOCO.Chapter02
