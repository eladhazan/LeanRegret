module

public import LeanOCO.Chapter07.Rectangular
public import OCOSolutions.Experiments
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exercise 9.4. Mathematical checks for the MovieLens experiment

At index t exactly t ratings have been seen. The next observed rating is
r t. All statements use real arithmetic, independent of the particular
data stream and of floating-point timings.
-/

set_option autoImplicit false
noncomputable section
namespace OptMLSolutions.Ratings
open Finset LeanOCO.Chapter07

/-- The online baseline predicts 3 before the first rating. -/
def runningMean (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 3
  | t + 1 => runningMean r t + (r t - runningMean r t) / ((t : ℝ) + 1)

/-- The one-scalar update gives the exact average of all past ratings. -/
theorem mean_mass (r : ℕ → ℝ) (t : ℕ) :
    (t : ℝ) * runningMean r t = ∑ i ∈ range t, r i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, runningMean, sum_range_succ, ← ih, mul_add,
      mul_div_cancel₀ _ (by positivity : (t : ℝ) + 1 ≠ 0)]
    ring

theorem mean_formula (r : ℕ → ℝ) {t : ℕ} (ht : 0 < t) :
    runningMean r t = (∑ i ∈ range t, r i) / t := by
  rw [eq_div_iff (by positivity : (t : ℝ) ≠ 0), mul_comm, mean_mass]

theorem mean_bounds {r : ℕ → ℝ} {t : ℕ}
    (hr : ∀ i < t, r i ∈ Set.Icc (1 : ℝ) 5) :
    runningMean r t ∈ Set.Icc (1 : ℝ) 5 := by
  rcases t.eq_zero_or_pos with ht|ht
  · rw [ht, runningMean]
    constructor <;> norm_num
  rw [mean_formula r ht]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    simpa using sum_le_sum (s := range t) (fun i hi => (hr i (mem_range.mp hi)).1)
  · rw [div_le_iff₀ (by positivity), mul_comm]
    simpa using sum_le_sum (s := range t) (fun i hi => (hr i (mem_range.mp hi)).2)

section Matrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem atom_norm (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖rectAtom a b‖ = 1 := by
  have h : ‖rectAtom a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, rectAtom_pairing, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Real.inner_apply]
    change a i * (a i * b j) * b j = _
    ring
  rw [ha,hb] at h
  nlinarith only [h, norm_nonneg (rectAtom a b)]

/-- In the atomic nuclear norm ball, the Frobenius norm is at most R. -/
theorem frobenius_bound {R : ℝ} {X : EuclideanSpace ℝ (ι × κ)}
    (hx : HasNuclearBudget R X) : ‖X‖ ≤ R := by
  obtain ⟨n, s, a, b, hs, hsum, ha, hb, rfl⟩ := hx
  apply (norm_sum_le _ _).trans
  apply le_trans _ hsum
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs i), atom_norm _ _ (ha i) (hb i), mul_one]

theorem diameter_bound {R : ℝ} {X Y : EuclideanSpace ℝ (ι × κ)}
    (hx : HasNuclearBudget R X) (hy : HasNuclearBudget R Y) : ‖X - Y‖ ≤ 2 * R := by
  rw [two_mul]
  exact (norm_sub_le X Y).trans (add_le_add (frobenius_bound hx) (frobenius_bound hy))

theorem entry_bound {R : ℝ} {X : EuclideanSpace ℝ (ι × κ)}
    (hx : HasNuclearBudget R X) (p : ι × κ) : |X p| ≤ R := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le X p).trans (frobenius_bound hx)

/-- The sparse squared-loss gradient has just one entry. Both the fixed
and the running offsets have explicit bounds on this coefficient. -/
theorem gradient_bounds {R : ℝ} {X : EuclideanSpace ℝ (ι × κ)}
    (hx : HasNuclearBudget R X) (p : ι × κ)
    {r c : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 5) (hc : c ∈ Set.Icc (1 : ℝ) 5) :
    |3 + X p - r| ≤ R + 2 ∧ |c + X p - r| ≤ R + 4 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (entry_bound hx p)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hr.1,hr.2,hc.1,hc.2]

/-- The Frobenius norm of the actual single-observation gradient is the
absolute residual. The target M p is the rating with the offset removed. -/
theorem sparse_norm (X M : EuclideanSpace ℝ (ι × κ)) (p : ι × κ) :
    ‖gradient (observedLoss {p} M) X‖ = |X p - M p| := by
  classical
  rw [EuclideanSpace.norm_eq, sum_eq_single p]
  · simp [observedLoss_gradient_apply, Real.sqrt_sq_eq_abs]
  · intro q _ hp
    simp [observedLoss_gradient_apply, hp]
  · simp

/-- Before projection changes any step, a previously unseen entry still
has its initial value. This explains the fixed-offset baseline on a
stream without repeated pairs. -/
theorem unseen_entry {Y M : ℕ → EuclideanSpace ℝ (ι × κ)}
    {obs : ℕ → ι × κ} {η : ℕ → ℝ} {t : ℕ} {p : ι × κ}
    (step : ∀ i < t, Y (i+1) = Y i - η i • gradient (observedLoss {obs i} (M i)) (Y i))
    (fresh : ∀ i < t, p ≠ obs i) :
    Y t p = Y 0 p := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf := fresh t (Nat.lt_succ_self t)
    rw [step t (Nat.lt_succ_self t)]
    simp [observedLoss_gradient_apply, hf, ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      (fun i hi => fresh i (Nat.lt_succ_of_lt hi))]

/-- On the 100 by 100 array, changing every prediction by one costs exactly
100 in nuclear norm. Use the constant unit vector for the upper bound. -/
theorem uniform_shift (R : ℝ) :
    HasNuclearBudget R (WithLp.toLp 2 (fun _ : Fin 100 × Fin 100 => (1 : ℝ))) ↔
      100 ≤ R := by
  let a : EuclideanSpace ℝ (Fin 100) := WithLp.toLp 2 (fun _ => (1/10 : ℝ))
  have ha : ‖a‖ = 1 := by
    have hh : ‖a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      change ∑ _i : Fin 100, inner ℝ (1/10 : ℝ) (1/10) = 1
      norm_num [Real.inner_apply]
    nlinarith only [hh,norm_nonneg a]
  have he : WithLp.toLp 2 (fun _ : Fin 100 × Fin 100 => (1 : ℝ)) =
      (100 : ℝ) • rectAtom a a := by
    ext p
    change (1 : ℝ) = 100 * ((1/10) * (1/10))
    norm_num
  rw [he]
  constructor
  · intro h
    have hf := frobenius_bound h
    rw [norm_smul, atom_norm _ _ ha ha, Real.norm_eq_abs] at hf
    simpa using hf
  · intro h
    exact ⟨1,fun _ => 100,fun _ => a,fun _ => a,fun _ => by norm_num,
      by simpa using h,fun _ => ha,fun _ => ha,by simp⟩

end Matrices

/-- In the notebook the current gradient enters only after the linear
oracle has been called. This identity specializes to any matrix size. -/
theorem history_sum {M : Type*} [AddCommMonoid M] {H G : ℕ → M}
    (h₀ : H 0 = 0) (hstep : ∀ t, H (t+1) = H t + G t) (t : ℕ) :
    H t = ∑ i ∈ range t, G i := by
  induction t with
  | zero => simpa using h₀
  | succ t ih => rw [hstep, ih, sum_range_succ]

theorem ocg_recurrence {M : Type*} [AddCommGroup M] [Module ℝ M]
    {X H G : ℕ → M} {η : ℝ} {σ : ℕ → ℝ} {oracle : M → M}
    (h₀ : H 0 = 0) (hstep : ∀ t, H (t+1) = H t + G t)
    (hX : ∀ t, X (t+1) = X t + σ t • (oracle ((2:ℝ) • X t + η • H t) - X t))
    (t : ℕ) :
    X (t+1) = (1 - σ t) • X t +
      σ t • oracle ((2:ℝ) • X t + η • ∑ i ∈ range t, G i) := by
  rw [hX, history_sum h₀ hstep t, sub_smul, one_smul, smul_sub]
  abel

/-- As in OCO Exercise 7.5, the clipped residual maximizes the scalar dual objective. -/
def clip (x : ℝ) := OCOSolutions.Experiments.clip x
def huber (x : ℝ) := OCOSolutions.Experiments.huber x

theorem clip_bound (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  OCOSolutions.Experiments.clip_bound x

theorem huber_max (x p : ℝ) (hl : -1 ≤ p) (hr : p ≤ 1) :
    p * x - p ^ 2 / 2 ≤ huber x :=
  OCOSolutions.Experiments.huber_max x p hl hr

theorem huber_support (x y : ℝ) : huber x + clip x * (y - x) ≤ huber y :=
  OCOSolutions.Experiments.huber_support x y

/-- The reporting clip cannot increase absolute error on a valid rating. -/
alias rating_clip := OCOSolutions.Experiments.rating_clip

theorem rating_clip_squared (x y : ℝ) (hl : 1 ≤ y) (hr : y ≤ 5) :
    (max 1 (min x 5) - y)^2 ≤ (x - y)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (rating_clip x y hl hr) 2

/-- The implementation uses score g·e − g²/2 for both losses. -/
theorem square_score (e : ℝ) :
    e * e - e ^ 2 / 2 = e ^ 2 / 2 ∧ HasDerivAt (fun x : ℝ => x ^ 2 / 2) e e := by
  constructor
  · ring
  · convert ((hasDerivAt_id' e).pow 2).div_const 2 using 1
    ring

/-- Huber loss is quadratic up to unit residual and linear beyond that. -/
theorem huber_score (x : ℝ) :
    huber x = if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2 := by
  unfold huber OCOSolutions.Experiments.huber OCOSolutions.Experiments.clip
  split
  · next h =>
      obtain ⟨hl,hu⟩ := abs_le.mp h
      rw [min_eq_left hu, max_eq_right hl]
      ring
  · next h =>
      rcases le_total x 0 with h'|h'
      · rw [abs_of_nonpos h'] at h ⊢
        rw [min_eq_left (by linarith : x ≤ 1), max_eq_left (by linarith : x ≤ -1)]
        ring
      · rw [abs_of_nonneg h'] at h ⊢
        rw [min_eq_right (by linarith : 1 ≤ x), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        ring

/-- The supporting-line remainder never exceeds the quadratic remainder.
This also handles both transition points of Huber loss. -/
theorem huber_remainder (x y : ℝ) :
    0 ≤ huber y - huber x - clip x * (y - x) ∧
    huber y - huber x - clip x * (y - x) ≤ (y - x)^2 / 2 := by
  have hp : (x - clip x) * (clip y - clip x) ≤ 0 := by
    obtain ⟨hl,hu⟩ := clip_bound y
    rcases le_total x (-1) with hx|hx
    · rw [show clip x = -1 from max_eq_left ((min_le_left x 1).trans hx)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hl)
    rcases le_total x 1 with hx'|hx'
    · rw [show clip x = x by rw [clip, OCOSolutions.Experiments.clip, min_eq_left hx', max_eq_right hx]]
      simp
    rw [show clip x = 1 by rw [clip, OCOSolutions.Experiments.clip, min_eq_right hx', max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx') (sub_nonpos.mpr hu)
  constructor
  · linarith only [huber_support x y]
  · change clip y * y - clip y ^ 2 / 2 - (clip x * x - clip x ^ 2 / 2) - clip x * (y - x) ≤ _
    nlinarith only [hp, sq_nonneg ((y-x) - (clip y - clip x))]

/-- The derivative of the unit Huber loss equals the clipped residual. -/
theorem huber_gradient (x : ℝ) : HasDerivAt huber (clip x) x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy hdist
  have hn : y - x ≠ 0 := sub_ne_zero.mpr (show y ≠ x from hy)
  obtain ⟨hl,hu⟩ := huber_remainder x y
  rw [Real.dist_eq] at hdist
  rw [Real.dist_eq, slope_def_field, div_sub' hn, mul_comm (y - x) (clip x), abs_div,
    abs_of_nonneg hl, div_lt_iff₀ (abs_pos.mpr hn)]
  apply hu.trans_lt
  rw [← sq_abs (y - x)]
  nlinarith only [sq_nonneg |y - x|, mul_lt_mul_of_pos_right hdist (abs_pos.mpr hn)]

end OptMLSolutions.Ratings
