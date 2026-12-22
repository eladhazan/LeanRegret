module

public import LeanOptimization.Reductions.OnlineToBatch
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Probability.Martingale.Basic

/-!
# Weighted Azuma bounds for online-to-batch conversion

The filtration before observation `t` is `F t`. We bound the MGF by
conditioning against a predictable exponential factor. This works on
arbitrary probability spaces, including when a conditional law is unavailable.
The learner and comparator can use the very same observation.
-/

@[expose] public section

namespace LeanOptimization.OnlineToBatch

open Finset MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℕ m} {T : ℕ} {d e : ℕ → Ω → ℝ}

/-- A martingale difference of magnitude at most one, up to the given horizon. -/
structure BoundedNoise (P : Measure Ω) (F : Filtration ℕ m) (T : ℕ) (d : ℕ → Ω → ℝ) : Prop where
  observed : ∀ t < T, StronglyMeasurable[F (t+1)] (d t)
  integrable : ∀ t < T, Integrable (d t) P
  centered : ∀ t < T, P[d t | F t] =ᵐ[P] 0
  bounded : ∀ t < T, ∀ᵐ ω ∂P, |d t ω| ≤ 1

/-- Predictable risks with conditionally unbiased observations in the unit
interval give bounded noise without independence between rounds. -/
theorem BoundedNoise.of_conditional_risk {r y : ℕ → Ω → ℝ}
    (hr : ∀ t < T, StronglyMeasurable[F t] (r t))
    (hy : ∀ t < T, StronglyMeasurable[F (t+1)] (y t))
    (ir : ∀ t < T, Integrable (r t) P) (iy : ∀ t < T, Integrable (y t) P)
    (er : ∀ t < T, P[y t | F t] =ᵐ[P] r t)
    (br : ∀ t < T, ∀ᵐ ω ∂P, r t ω ∈ Set.Icc (0 : ℝ) 1)
    (by' : ∀ t < T, ∀ᵐ ω ∂P, y t ω ∈ Set.Icc (0 : ℝ) 1) :
    BoundedNoise P F T (fun t ω => r t ω - y t ω) where
  observed t ht := ((hr t ht).mono (F.mono (Nat.le_succ t))).sub (hy t ht)
  integrable t ht := (ir t ht).sub (iy t ht)
  centered t ht := by
    refine (condExp_sub (ir t ht) (iy t ht) (F t)).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le t) (hr t ht) (ir t ht)]
    filter_upwards [er t ht] with ω hω
    simp [hω]
  bounded t ht := by
    filter_upwards [br t ht, by' t ht] with ω h₁ h₂
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

private theorem exp_bound (a x : ℝ) (hx : |x| ≤ 1) :
    exp (a*x) ≤ exp (a^2 / 2) + sinh a * x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ (-a))
    (show 0 ≤ (1+x)/2 by linarith) (show 0 ≤ (1-x)/2 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1+x)/2 * a + (1-x)/2 * -a = a*x by ring] at h
  refine h.trans (le_trans ?_ (add_le_add_left (cosh_le_exp_half_sq a) _))
  rw [cosh_eq, sinh_eq]
  exact le_of_eq (by ring)

/-- Weighted Azuma in MGF form. Arbitrary real coefficients are allowed.
The variance proxy is the sum of their squares. -/
theorem BoundedNoise.weighted_mgf (h : BoundedNoise P F T d) (w : ℕ → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ t ∈ range T, w t * d t ω)
      ⟨∑ t ∈ range T, (w t)^2, by positivity⟩ P := by
  let S := fun n ω => ∑ t ∈ range n, w t * d t ω
  have hs (n : ℕ) (hn : n ≤ T) : StronglyMeasurable[F n] (S n) := by
    refine Finset.stronglyMeasurable_fun_sum (f := fun t ω => w t * d t ω) (range n)
      fun t ht => ?_
    have ht' := mem_range.mp ht
    exact stronglyMeasurable_const.mul ((h.observed t (ht'.trans_le hn)).mono
      (F.mono (Nat.succ_le_of_lt ht')))
  suffices he : ∀ (a : ℝ) n, n ≤ T →
      Integrable (fun ω => exp (a * S n ω)) P ∧
      (∫ ω, exp (a * S n ω) ∂P) ≤ exp ((∑ t ∈ range n, (w t)^2) * a^2 / 2) from
    ⟨fun a => (he a T le_rfl).1, fun a => (he a T le_rfl).2⟩
  intro a n
  induction n with
  | zero => simp [S]
  | succ n ih =>
    intro hn
    have hn' : n < T := hn
    obtain ⟨hb, hprev⟩ := ih hn'.le
    let b := fun ω => exp (a * S n ω)
    have bm : StronglyMeasurable[F n] b :=
      continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul (hs n hn'.le))
    have hi := h.integrable n hn'
    have hp : Integrable (b * d n) P := hb.mul_bdd hi.1 (by
      simp only [Real.norm_eq_abs]
      exact h.bounded n hn')
    have hz : (∫ ω, (b * d n) ω ∂P) = 0 := by
      rw [← integral_condExp (F.le n)]
      refine (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left bm hp hi)).trans ?_
      refine (integral_congr_ae (Filter.EventuallyEq.mul
        (Filter.EventuallyEq.rfl : b =ᵐ[P] b) (h.centered n hn'))).trans ?_
      simp
    have hm : ∀ᵐ ω ∂P, exp (a * S (n+1) ω) ≤
        exp ((a*w n)^2/2) * b ω + sinh (a*w n) * (b * d n) ω := by
      filter_upwards [h.bounded n hn'] with ω hω
      rw [show S (n+1) ω = S n ω + w n * d n ω from sum_range_succ _ n,
        mul_add, ← mul_assoc, exp_add]
      refine (mul_le_mul_of_nonneg_left (exp_bound (a*w n) _ hω) (exp_pos _).le).trans_eq ?_
      change b ω * _ = _
      simp only [Pi.mul_apply]
      ring
    have hj : Integrable (fun ω => exp ((a*w n)^2/2) * b ω +
        sinh (a*w n) * (b * d n) ω) P := (hb.const_mul _).add (hp.const_mul _)
    have hk : Integrable (fun ω => exp (a * S (n+1) ω)) P := by
      refine hj.mono' (continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul
        ((hs (n+1) hn).mono (F.le _)))).aestronglyMeasurable ?_
      simpa only [Real.norm_of_nonneg (exp_pos _).le] using hm
    refine ⟨hk, (integral_mono_ae hk hj hm).trans ?_⟩
    rw [integral_add (hb.const_mul _) (hp.const_mul _), integral_const_mul,
      integral_const_mul, hz, mul_zero, add_zero, sum_range_succ]
    refine (mul_le_mul_of_nonneg_left hprev (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

/-- The same bound with the variance proxy summed directly in the
nonnegative reals, for use with the MGF algebra. -/
theorem BoundedNoise.weighted_mgf_nnnorm (h : BoundedNoise P F T d) (w : ℕ → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ t ∈ range T, w t * d t ω)
      (∑ t ∈ range T, ‖w t‖₊^2) P := by
  rw [show (∑ t ∈ range T, ‖w t‖₊^2) = ⟨∑ t ∈ range T, (w t)^2, by positivity⟩ by
    ext
    simp; rfl]
  exact h.weighted_mgf w

omit [IsProbabilityMeasure P] in
/-- Unit-bounded martingale increments are an instance of the noise model. -/
theorem BoundedNoise.of_martingale {X : ℕ → Ω → ℝ} (h : Martingale X F P)
    (hd : ∀ t < T, ∀ᵐ ω ∂P, |X (t+1) ω - X t ω| ≤ 1) :
    BoundedNoise P F T (fun t ω => X (t+1) ω - X t ω) where
  observed t _ := (h.stronglyMeasurable (t+1)).sub
    ((h.stronglyMeasurable t).mono (F.mono (Nat.le_succ t)))
  integrable t _ := (h.integrable (t+1)).sub (h.integrable t)
  centered t _ := by
    refine (condExp_sub (h.integrable (t+1)) (h.integrable t) (F t)).trans ?_
    filter_upwards [h.condExp_ae_eq (Nat.le_succ t), h.condExp_ae_eq (le_refl t)]
      with ω h₁ h₂
    simp [h₁, h₂]
  bounded := hd

/-- Azuma's MGF bound for the displacement from a random initial value. -/
theorem martingale_mgf {X : ℕ → Ω → ℝ} (h : Martingale X F P)
    (hd : ∀ t < T, ∀ᵐ ω ∂P, |X (t+1) ω - X t ω| ≤ 1) :
    HasSubgaussianMGF (fun ω => X T ω - X 0 ω) T P := by
  have hp := (BoundedNoise.of_martingale h hd).weighted_mgf_nnnorm (fun _ => 1)
  have hs (ω : Ω) : ∑ t ∈ range T, (X (t+1) ω - X t ω) = X T ω - X 0 ω :=
    sum_range_sub (fun t => X t ω) _
  simpa only [one_mul, hs, nnnorm_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using hp

/-- The paired noise processes can be dependent. The MGF triangle bound
controls their difference at once, avoiding a union bound. -/
theorem BoundedNoise.two_gap_tail (h : BoundedNoise P F T d) (he : BoundedNoise P F T e)
    (w : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a < ∑ t ∈ range T, w t * (d t ω - e t ω)} ≤
      exp (-a^2 / (8 * ∑ t ∈ range T, (w t)^2)) := by
  have hp := ((h.weighted_mgf_nnnorm w).add (he.weighted_mgf_nnnorm w).neg).measure_ge_le ha
  rw [← two_mul, mul_pow, NNReal.sq_sqrt] at hp
  refine (measureReal_mono ?_).trans (hp.trans_eq ?_)
  · intro ω hω
    simpa only [Set.mem_ofPred, Pi.neg_apply, ← sub_eq_add_neg, mul_sub, sum_sub_distrib]
      using (le_of_lt (show a < ∑ t ∈ range T, w t * (d t ω - e t ω) from hω))
  · simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_sum,
      coe_nnnorm, Real.norm_eq_abs, sq_abs]
    ring_nf

/-- Weighted online-to-batch with failure probability at most `δ`. The
regret budget can depend on the run. For unit weights the confidence term
simplifies to `√(8 * log (1/δ) / T)`. -/
theorem bounded_confidence {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {L : E → ℝ} {x : Ω → ℕ → E} {u : E} {obs : ℕ → Ω → E → ℝ}
    {w : ℕ → ℝ} {B : Ω → ℝ} {δ : ℝ}
    (hc : ConvexOn ℝ K L) (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hm : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hx : BoundedNoise P F T (fun t ω => L (x ω t) - obs t ω (x ω t)))
    (hu : BoundedNoise P F T (fun t ω => L u - obs t ω u))
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w t * (obs t ω (x ω t) - obs t ω u) ≤ B ω)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    P.real {ω | L u + B ω / (∑ t ∈ range T, w t) +
      √(8 * (∑ t ∈ range T, (w t)^2) * log (1/δ)) / (∑ t ∈ range T, w t) <
      L ((range T).centerMass w (x ω))} ≤ δ := by
  have hv : 0 < ∑ t ∈ range T, (w t)^2 := by
    obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hne⟩
  have hl := log_nonneg ((one_le_div hd).mpr hd')
  refine tail (g := fun t ω => obs t ω (x ω t) - obs t ω u) hc hw hpos hm hr ?_
  rw [mul_div_cancel₀ _ hpos.ne']
  refine le_trans (measureReal_mono ?_) ((hx.two_gap_tail hu w
    (sqrt_nonneg (8 * (∑ t ∈ range T, (w t)^2) * log (1/δ)))).trans_eq ?_)
  · intro ω hω
    refine lt_of_lt_of_eq hω (sum_congr rfl fun t _ => ?_)
    ring
  · rw [sq_sqrt (by positivity), neg_div, mul_div_cancel_left₀ _ (by positivity),
      exp_neg, exp_log (by positivity), one_div, inv_inv]

end LeanOptimization.OnlineToBatch
