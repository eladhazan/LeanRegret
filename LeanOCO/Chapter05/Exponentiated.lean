module

public import LeanOCO.Chapter05.Entropy

/-!
# Exponentiated gradient on the simplex

Algorithm 15 and Corollary 5.7 in Hazan, *Introduction to Online Convex
Optimization*, §5.4.2 (arXiv:1909.05207v3). Time zero is the first round.
We use positive unnormalized weights and a potential argument that applies
to any probability vector, including a comparator on the boundary.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset

variable {ι : Type*}

/-- The unnormalized weights in Algorithm 15, with one weight per coordinate. -/
noncomputable def egWeights (η : ℝ) (g : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | t + 1 => multUpdate η (egWeights η g t) (g t)

theorem egWeights_pos (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    0 < egWeights η g t i := by
  induction t generalizing i with
  | zero => simp [egWeights]
  | succ t ih => exact mul_pos (ih i) (Real.exp_pos _)

variable [Fintype ι]

/-- Prediction before observing round t's gradient. -/
noncomputable def egPlay (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  normalize (egWeights η g t)

theorem egPlay_initial (η : ℝ) (g : ℕ → ι → ℝ) (i : ι) :
    egPlay η g 0 i = 1 / Fintype.card ι := by
  simp [egPlay, egWeights, normalize]

theorem egPlay_succ (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    egPlay η g (t + 1) = expUpdate η (egWeights η g t) (g t) := rfl

variable [Nonempty ι]

theorem egPlay_mem (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) : InSimplex (egPlay η g t) :=
  normalize_mem (egWeights_pos η g t)

/-- The recursive weights give the lazy entropy run of Algorithm 14. -/
theorem eg_isEntropyOMDRun (η : ℝ) (g : ℕ → ι → ℝ) (T : ℕ) :
    IsEntropyOMDRun η g (egPlay η g) (egWeights η g) T := by
  refine ⟨⟨1, zero_lt_one, rfl⟩, fun t _ => egWeights_pos η g t, ?_, ?_⟩
  · intro t _
    exact (entropy_projection_iff (egWeights_pos η g t)).mpr rfl
  · intro t _
    exact Or.inl ((entropy_dual_step_iff η (g t)
      (egWeights_pos η g t) (egWeights_pos η g (t + 1))).mpr rfl)

/-- In normalized coordinates Algorithm 15 follows the Hedge recurrence. -/
theorem egPlay_next (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    egPlay η g (t + 1) = expUpdate η (egPlay η g t) (g t) :=
  (eg_isEntropyOMDRun η g (t + 1)).update (Nat.lt_succ_self t)

/-- Either entropy update has exactly the predictions of Algorithm 15. -/
theorem IsEntropyOMDRun.eq_egPlay {η : ℝ} {g x w : ℕ → ι → ℝ} {T : ℕ}
    (run : IsEntropyOMDRun η g x w T) : ∀ t ≤ T, x t = egPlay η g t :=
  run.plays_eq (eg_isEntropyOMDRun η g T)

/-- Growth of the log normalizer. For large exponents use the range of
the coordinates, so the estimate requires no upper bound on the rate. -/
theorem simplex_log_exp_le {x a : ι → ℝ} {B : ℝ}
    (hx : InSimplex x) (hpos : ∀ i, 0 < x i) (ha : ∀ i, |a i| ≤ B) :
    Real.log (∑ i, x i * Real.exp (a i)) ≤ (∑ i, x i * a i) + 2 * B ^ 2 := by
  have hp := weight_sum_pos (fun i => mul_pos (hpos i) (Real.exp_pos (a i)))
  rcases le_total B 1 with hB | hB
  · calc
      _ ≤ (∑ i, x i * Real.exp (a i)) - 1 := Real.log_le_sub_one_of_pos hp
      _ ≤ (∑ i, x i * (1 + a i + B ^ 2)) - 1 := by
        apply sub_le_sub_right
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hx.1 i)
        have hsq := pow_le_pow_left₀ (abs_nonneg (a i)) (ha i) 2
        rw [sq_abs] at hsq
        have h := Real.abs_exp_sub_one_sub_id_le ((ha i).trans hB)
        linarith only [hsq, (abs_le.mp h).2]
      _ ≤ _ := by
        simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hx.2]
        linarith only [sq_nonneg B]
  · have hup : Real.log (∑ i, x i * Real.exp (a i)) ≤ B := by
      apply (Real.log_le_iff_le_exp hp).mpr
      calc
        _ ≤ ∑ i, x i * Real.exp B := by
          exact sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (ha i)).2) (hx.1 i)
        _ = _ := by rw [← sum_mul, hx.2, one_mul]
    have hlo : -B ≤ ∑ i, x i * a i := by
      calc
        _ = ∑ i, x i * (-B) := by rw [← sum_mul, hx.2, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (ha i)).1 (hx.1 i)
    nlinarith only [hup, hlo, hB]

/-- The expected negative log probability of the comparator under the
normalized weights, expressed without taking a logarithm of the comparator. -/
noncomputable def egPotential (u w : ι → ℝ) : ℝ :=
  Real.log (∑ i, w i) - ∑ i, u i * Real.log (w i)

variable {u w : ι → ℝ} {η G : ℝ}

omit [Nonempty ι] in
theorem egPotential_nonneg (hu : InSimplex u) (hw : ∀ i, 0 < w i) :
    0 ≤ egPotential u w := by
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ i, u i * Real.log (∑ j, w j) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hw i)
        (single_le_sum (fun j _ => (hw j).le) (mem_univ i))) (hu.1 i)
    _ = _ := by rw [← sum_mul, hu.2, one_mul]

/-- A single multiplicative update pays for the linearized loss difference
by a drop in potential plus a quadratic term. -/
theorem egPotential_step (u : ι → ℝ) (hw : ∀ i, 0 < w i) (hη : 0 < η)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ G) :
    η * (∑ i, v i * (normalize w i - u i)) ≤
      egPotential u w - egPotential u (multUpdate η w v) + 2 * (η * G) ^ 2 := by
  have ha : ∀ i, |-η * v i| ≤ η * G := by
    intro i
    rw [abs_mul, abs_neg, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (hv i) hη.le
  have hm := simplex_log_exp_le (normalize_mem hw) (normalize_pos hw) ha
  have hratio : (∑ i, normalize w i * Real.exp (-η * v i)) =
      (∑ i, multUpdate η w v i) / ∑ i, w i := by
    simp only [normalize, multUpdate, sum_div, div_mul_eq_mul_div]
  have hlin (p : ι → ℝ) : (∑ i, p i * (-η * v i)) = -η * ∑ i, v i * p i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hratio, Real.log_div (weight_sum_pos (multUpdate_pos η v hw)).ne'
    (weight_sum_pos hw).ne', hlin] at hm
  have hlog : (∑ i, u i * Real.log (multUpdate η w v i)) =
      (∑ i, u i * Real.log (w i)) + -η * ∑ i, v i * u i := by
    rw [← hlin, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [multUpdate, Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp, mul_add]
  unfold egPotential
  simp only [mul_sub, sum_sub_distrib]
  linarith only [hm, hlog]

variable {T : ℕ} {g : ℕ → ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ}

/-- Regret for Algorithm 15 at any positive learning rate. The supporting
hyperplane inequality is only needed against the chosen comparator. -/
theorem eg_regret_le (hη : 0 < η) (hu : InSimplex u)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ G)
    (hsub : ∀ t < T, f t (egPlay η g t) + (∑ i, g t i * (u i - egPlay η g t i)) ≤ f t u) :
    ∑ t ∈ range T, (f t (egPlay η g t) - f t u) ≤
      Real.log (Fintype.card ι) / η + 2 * η * T * G ^ 2 := by
  let P := fun t => egPotential u (egWeights η g t)
  have hfirst : P 0 = Real.log (Fintype.card ι) := by
    simp [P, egPotential, egWeights]
  have hlast : 0 ≤ P T := egPotential_nonneg hu (egWeights_pos η g T)
  have h : η * ∑ t ∈ range T, (f t (egPlay η g t) - f t u) ≤
      ∑ t ∈ range T, (P t - P (t + 1) + 2 * (η * G) ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have ht' := mem_range.mp ht
    refine le_trans ?_ (egPotential_step u (egWeights_pos η g t) hη (hg t ht'))
    apply mul_le_mul_of_nonneg_left _ hη.le
    have hs := hsub t ht'
    unfold egPlay at hs ⊢
    simp only [mul_sub, sum_sub_distrib] at hs ⊢
    linarith only [hs]
  rw [sum_add_distrib, sum_range_sub' P, hfirst, sum_const, card_range, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, mul_div_cancel₀ _ hη.ne']
  linarith only [h, hlast]

/-- The learning rate of Corollary 5.7. -/
noncomputable def egRate (n T : ℕ) (G : ℝ) : ℝ :=
  Real.sqrt (Real.log n / (2 * T * G ^ 2))

theorem egRate_pos {n : ℕ} (hn : 1 < n) (hT : 0 < T) (hG : 0 < G) :
    0 < egRate n T G := by
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  unfold egRate
  positivity

/-- Corollary 5.7 when the displayed rate is strictly positive. -/
theorem eg_regret_le_positive (hn : 1 < Fintype.card ι) (hT : 0 < T) (hG : 0 < G)
    (hu : InSimplex u) (hg : ∀ t < T, ∀ i, |g t i| ≤ G)
    (hsub : ∀ t < T, f t (egPlay (egRate (Fintype.card ι) T G) g t) +
      (∑ i, g t i * (u i - egPlay (egRate (Fintype.card ι) T G) g t i)) ≤ f t u) :
    ∑ t ∈ range T, (f t (egPlay (egRate (Fintype.card ι) T G) g t) - f t u) ≤
      2 * G * Real.sqrt (2 * T * Real.log (Fintype.card ι)) := by
  have hη := egRate_pos hn hT hG
  refine (eg_regret_le hη hu hg hsub).trans ?_
  let L := Real.log (Fintype.card ι)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have ht : 0 < (2 * (T : ℝ)) := by positivity
  have hs : 0 < Real.sqrt (2 * (T : ℝ)) := by positivity
  have hs' : 0 < Real.sqrt L := by positivity
  apply le_of_eq
  change L / egRate (Fintype.card ι) T G + 2 * egRate (Fintype.card ι) T G * T * G ^ 2 =
    2 * G * Real.sqrt (2 * T * L)
  unfold egRate
  rw [Real.sqrt_div hl.le, Real.sqrt_mul ht.le, Real.sqrt_sq_eq_abs, abs_of_pos hG,
    Real.sqrt_mul ht.le]
  field_simp
  nlinarith only [Real.sq_sqrt hl.le, Real.sq_sqrt ht.le]

/-- Corollary 5.7 for signed gradients and every simplex comparator.
We include the degenerate cases of one coordinate, an empty horizon,
or zero gradients. The formula for the learning rate then evaluates to
zero and the prediction stays uniform. -/
theorem eg_regret_le_tuned (hG : 0 ≤ G) (hu : InSimplex u)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ G)
    (hsub : ∀ t < T, f t (egPlay (egRate (Fintype.card ι) T G) g t) +
      (∑ i, g t i * (u i - egPlay (egRate (Fintype.card ι) T G) g t i)) ≤ f t u) :
    ∑ t ∈ range T, (f t (egPlay (egRate (Fintype.card ι) T G) g t) - f t u) ≤
      2 * G * Real.sqrt (2 * T * Real.log (Fintype.card ι)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rcases hG.eq_or_lt with rfl | hG'
  · rw [mul_zero, zero_mul]
    apply sum_nonpos
    intro t ht
    have ht' := mem_range.mp ht
    have hz : ∀ i, g t i = 0 := fun i => abs_nonpos_iff.mp (hg t ht' i)
    exact sub_nonpos.mpr (by simpa only [hz, zero_mul, sum_const_zero, add_zero] using hsub t ht')
  rcases lt_or_ge 1 (Fintype.card ι) with hn | hn
  · exact eg_regret_le_positive hn hT hG' hu hg hsub
  · have := Fintype.card_le_one_iff_subsingleton.mp hn
    have he (v : ι → ℝ) (hv : InSimplex v) (i : ι) : v i = 1 := by
      rw [← hv.2]
      exact (sum_eq_single_of_mem i (mem_univ i)
        (fun j _ hne => (hne (Subsingleton.elim j i)).elim)).symm
    have hplay (t : ℕ) : egPlay (egRate (Fintype.card ι) T G) g t = u :=
      funext fun i => (he _ (egPlay_mem _ _ _) i).trans (he u hu i).symm
    simp only [hplay, sub_self, sum_const_zero]
    positivity

/-- For linear costs the bound needs only the coordinatewise range
assumption. The comparator may put all its mass on one expert. -/
theorem eg_linear_regret_le (hG : 0 ≤ G) (hu : InSimplex u)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ G) :
    ∑ t ∈ range T, ∑ i, g t i * (egPlay (egRate (Fintype.card ι) T G) g t i - u i) ≤
      2 * G * Real.sqrt (2 * T * Real.log (Fintype.card ι)) := by
  have h := eg_regret_le_tuned hG hu hg (f := fun t x => ∑ i, g t i * x i) (by
    intro t _
    simp only [mul_sub, sum_sub_distrib]
    linarith)
  simpa only [mul_sub, sum_sub_distrib] using h

/-- Transfer Corollary 5.7 to either of the entropy updates in §5.4.2. -/
theorem IsEntropyOMDRun.regret_le_tuned {x y : ℕ → ι → ℝ}
    (run : IsEntropyOMDRun (egRate (Fintype.card ι) T G) g x y T)
    (hG : 0 ≤ G) (hu : InSimplex u) (hg : ∀ t < T, ∀ i, |g t i| ≤ G)
    (hsub : ∀ t < T, f t (x t) + (∑ i, g t i * (u i - x t i)) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * G * Real.sqrt (2 * T * Real.log (Fintype.card ι)) := by
  refine le_trans (le_of_eq ?_) (eg_regret_le_tuned hG hu hg (f := f) ?_)
  · exact sum_congr rfl fun t ht => by rw [run.eq_egPlay t (mem_range.mp ht).le]
  · intro t ht
    rw [← run.eq_egPlay t ht.le]
    exact hsub t ht

end LeanOCO.Chapter05
