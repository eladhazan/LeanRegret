module

public import LeanOptimization.VarianceReduction.Estimator
public import LeanOptimization.FirstOrder.Uniform

/-!
# Projected epochs with a fixed anchor

Shift the projected update by a fixed vector `b`. Its contribution
telescopes, leaving a sum of squared *differences* between component
gradients, even for constrained problems. Only the terminal point needs
an upper model. The comparator need not have zero gradient.
-/

@[expose] public section

namespace LeanOptimization.VarianceReduction

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K A : Set E} {f : E → ℝ} {b c u : E} {T : ℕ} {v x : ℕ → E}
    {α L D : ℝ} {err : ℕ → ℝ}

/-- Retain the projection residual and complete the square only for `v t`. -/
theorem shifted_step {η : ℕ → ℝ} {w : ℝ} {t : ℕ}
    (run : IsProjectedRun A T η x (fun t => v t + b)) (hA : Convex ℝ A)
    (hu : u ∈ A) (ht : t < T) (hη : 0 < η t) (hw : η t * w = 1) :
    2 * inner ℝ (v t + b) (x t - u) ≤
      w * (‖x t-u‖^2 - ‖x (t+1)-u‖^2) + η t * ‖v t‖^2 +
        2 * inner ℝ b (x t-x (t+1)) := by
  have hh := run.pythagorean hA hu ht
  rw [sub_right_comm (x t) _ (x (t+1)), sub_right_comm (x t) _ u,
    norm_sub_sq_real (x t-x (t+1)), norm_sub_sq_real (x t-u),
    real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (v t+b) (x t-x (t+1)), real_inner_comm (v t+b) (x t-u),
    inner_add_left (v t) b (x t-x (t+1))] at hh
  have hs := sq_nonneg ‖x t-x (t+1)-η t • v t‖
  rw [norm_sub_sq_real (x t-x (t+1)), real_inner_smul_right,
    real_inner_comm (v t) (x t-x (t+1)), norm_smul, Real.norm_of_nonneg hη.le] at hs
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, mul_add, ← mul_assoc _ w, hw]
  linarith only [hh, hs]

/-- Pathwise bound with observed squared differences. The error is positive
when the oracle underestimates the pairing with the comparator. -/
theorem epoch_observed
    (run : IsProjectedRun A T (strongRate α) x (fun t => v t + b))
    (hA : Convex ℝ A) (hu : u ∈ A) (ha : 0 < α)
    (hm : ∀ t < T, f (x t) - f u + α/2 * ‖x t-u‖^2 ≤
      inner ℝ (v t + b) (x t-u) + err t) :
    (∑ t ∈ range T, (f (x t) - f u)) + α * T * ‖x T-u‖^2 / 2 ≤
      inner ℝ b (x 0-x T) + (∑ t ∈ range T, strongRate α t * ‖v t‖^2 / 2) +
      ∑ t ∈ range T, err t := by
  let p : ℕ → ℝ := fun t => α * t * ‖x t-u‖^2 / 2
  have hs (t : ℕ) (ht : t ∈ range T) : f (x t) - f u ≤
      p t - p (t+1) + (inner ℝ b (x t) - inner ℝ b (x (t+1))) +
        strongRate α t * ‖v t‖^2 / 2 + err t := by
    have hη : 0 < strongRate α t := by unfold strongRate; positivity
    have hw : strongRate α t * (α * ((t : ℝ) + 1)) = 1 := by
      unfold strongRate
      field_simp
    have hh := mem_range.mp ht
    have h := shifted_step run hA hu hh hη hw
    rw [inner_sub_right b] at h
    simp only [p, Nat.cast_succ]
    linarith only [h, hm t hh]
  have hh := sum_le_sum hs
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_range_sub' p,
    sum_range_sub' (fun t => inner ℝ b (x t)), ← inner_sub_right] at hh
  simp only [p, Nat.cast_zero, mul_zero, zero_mul, zero_div] at hh
  linarith only [hh]

/-- The deterministic epoch budget, with the terminal contribution and
the harmonic sum paid separately. -/
theorem epoch_budget (ha : 0 < α) (hal : α ≤ L) (D : ℝ) (hT : 0 < T) :
    α * D^2 / 2 + L / 2 * D^2 +
      (∑ t ∈ range T, strongRate α t * (L * D)^2 / 2) ≤
      2 * L^2 * D^2 * (1 + Real.log T) / α := by
  have hl := ha.trans_le hal
  have hj : 0 ≤ Real.log T :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ T from hT))
  have hs : (∑ t ∈ range T, strongRate α t * (L * D)^2 / 2) ≤
      (L * D)^2 / (2 * α) * (1 + Real.log T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T)
      (show 0 ≤ (L * D)^2 / (2 * α) by positivity))
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    simp only [Nat.cast_succ]
    apply le_of_eq
    apply sum_congr rfl
    intro t _
    unfold strongRate
    field_simp
  have hu : α * D^2 / 2 + L / 2 * D^2 ≤ (L * D)^2 / α := by
    rw [le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right hal (show 0 ≤ α * D^2 by positivity),
      mul_le_mul_of_nonneg_right hal (show 0 ≤ L * D^2 by positivity)]
  refine (add_le_add hu hs).trans ?_
  field_simp
  linarith only [show 0 ≤ D^2 * Real.log T by positivity, sq_nonneg D]

/-- A fixed-anchor epoch projected onto a local convex set `A` inside `K`.
The Lipschitz bound is required only on sampled component differences. -/
theorem epoch_pathwise {ι : Type*} {g : ι → E → E} {grad : E → E} {i : ℕ → ι}
    (run : IsProjectedRun A T (strongRate α) x (fun t => estimate g grad c (x t) (i t)))
    (hf : ConvexOn ℝ K f) (hA : Convex ℝ A) (hsub : A ⊆ K) (hu : u ∈ A)
    (ha : 0 < α) (hal : α ≤ L) (hT : 0 < T) (hx : x 0 = c)
    (hgap : f c - f u ≤ α * D^2 / 2) (hmin : f u ≤ f (x T))
    (hterm : ‖x T-c‖ ≤ D)
    (hs : f (x T) ≤ f c + inner ℝ (grad c) (x T-c) + L/2 * ‖x T-c‖^2)
    (hl : ∀ t < T, f (x t) + inner ℝ (grad (x t)) (u-x t) +
      α/2 * ‖u-x t‖^2 ≤ f u)
    (hv : ∀ t < T, ‖g (i t) (x t) - g (i t) c‖ ≤ L * D) :
    f (uniformAverage T x) - f u ≤ 2 * L^2 * D^2 * (1 + Real.log T) / (α * T) +
      (∑ t ∈ range T, noise g grad c u (x t) (i t)) / T := by
  have ho := epoch_observed (v := fun t => g (i t) (x t) - g (i t) c)
    (f := f) (b := grad c) (err := fun t => noise g grad c u (x t) (i t))
    run hA hu ha (by
      intro t ht
      have h := hl t ht
      rw [norm_sub_rev u, ← neg_sub (x t) u, inner_neg_right] at h
      unfold noise estimate
      rw [inner_sub_left]
      linarith only [h])
  have hb : inner ℝ (grad c) (x 0 - x T) ≤ α * D^2 / 2 + L / 2 * D^2 := by
    rw [hx, ← neg_sub (x T) c, inner_neg_right]
    linarith only [hmin, hs, hgap, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hterm 2) (ha.le.trans hal)]
  have hq : ∑ t ∈ range T, strongRate α t * ‖g (i t) (x t) - g (i t) c‖^2 / 2 ≤
      ∑ t ∈ range T, strongRate α t * (L * D)^2 / 2 := by
    refine sum_le_sum fun t ht => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv t (mem_range.mp ht)) 2)
        (by unfold strongRate; positivity)) (by norm_num)
  rw [div_mul_eq_div_div, ← add_div, le_div_iff₀ (by positivity), mul_comm (_ - _) (T : ℝ)]
  refine (uniformAverage_gap hf hT (fun t ht => hsub (run.mem t ht.le)) u).trans ?_
  exact (le_add_of_nonneg_right (by positivity)).trans (ho.trans
    (add_le_add ((add_le_add hb hq).trans (epoch_budget ha hal D hT)) le_rfl))

end LeanOptimization.VarianceReduction
