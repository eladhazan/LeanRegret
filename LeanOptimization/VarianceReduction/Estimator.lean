module

public import LeanOptimization.FirstOrder.Projected

/-!
# Finite-sum control variates

One component index is used at both the query and the anchor. The
subtracted squared mean in `variance_identity` is retained, including
when the objective gradient at the minimizer is nonzero.
-/

@[expose] public section

namespace LeanOptimization.VarianceReduction

open Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {g : ι → E → E} {grad : E → E} {c x u : E} {D L : ℝ}

/-- The component gradients have the given uniform mean at every feasible point. -/
def IsMean [Fintype ι] (K : Set E) (g : ι → E → E) (grad : E → E) : Prop :=
  ∀ x ∈ K, ∑ j, g j x = Fintype.card ι • grad x

/-- SVRG direction at `x` with reference point `c`. -/
noncomputable def estimate (g : ι → E → E) (grad : E → E) (c x : E) (j : ι) : E :=
  g j x - g j c + grad c

/-- Error paired with displacement from `u`, in the upper-bound orientation. -/
noncomputable def noise (g : ι → E → E) (grad : E → E) (c u x : E) (j : ι) : ℝ :=
  inner ℝ (grad x - estimate g grad c x j) (x - u)

omit [InnerProductSpace ℝ E] in
@[simp] theorem estimate_anchor (g : ι → E → E) (grad : E → E) (c : E) (j : ι) :
    estimate g grad c c j = grad c := by simp [estimate]

section Finite
variable [Fintype ι]

omit [InnerProductSpace ℝ E] in
theorem IsMean.estimate_sum (hg : IsMean K g grad) (hc : c ∈ K) (hx : x ∈ K) :
    ∑ j, estimate g grad c x j = Fintype.card ι • grad x := by
  rw [show (fun j => estimate g grad c x j) = fun j => g j x - g j c + grad c from rfl,
    sum_add_distrib, sum_sub_distrib, hg x hx, hg c hc, sum_const, card_univ, sub_add_cancel]

theorem IsMean.centered (hg : IsMean K g grad) (hc : c ∈ K) (hx : x ∈ K) (u : E) :
    ∑ j, noise g grad c u x j = 0 := by
  unfold noise
  rw [← sum_inner, sum_sub_distrib, hg.estimate_sum hc hx, sum_const, card_univ, sub_self,
    inner_zero_left]

/-- Empirical bias-variance identity for the same-sample difference. -/
theorem IsMean.variance_identity (hg : IsMean K g grad) (hc : c ∈ K) (hx : x ∈ K) :
    (∑ j, ‖estimate g grad c x j - grad x‖ ^ 2) +
      Fintype.card ι * ‖grad x - grad c‖ ^ 2 =
      ∑ j, ‖g j x - g j c‖ ^ 2 := by
  have hm : ∑ j, (estimate g grad c x j - grad x) = 0 := by
    rw [sum_sub_distrib, hg.estimate_sum hc hx, sum_const, card_univ, sub_self]
  have he (j : ι) : ‖g j x - g j c‖ ^ 2 =
      ‖estimate g grad c x j - grad x‖ ^ 2 +
      2 * inner ℝ (estimate g grad c x j - grad x) (grad x - grad c) +
      ‖grad x - grad c‖ ^ 2 := by
    rw [← norm_add_sq_real]
    congr 2
    unfold estimate
    abel
  simp only [he, sum_add_distrib, ← mul_sum, ← sum_inner, hm, inner_zero_left, mul_zero,
    add_zero, sum_const, card_univ, nsmul_eq_mul]

/-- This bound vanishes as the query returns to the anchor. -/
theorem IsMean.variance_le (hg : IsMean K g grad) (hc : c ∈ K) (hx : x ∈ K)
    (hlip : ∀ j, ‖g j x - g j c‖ ≤ L * ‖x-c‖) :
    (∑ j, ‖estimate g grad c x j - grad x‖ ^ 2) ≤
      Fintype.card ι * (L * ‖x-c‖) ^ 2 := by
  refine (le_add_of_nonneg_right (by positivity)).trans ((hg.variance_identity hc hx).le.trans ?_)
  simpa using sum_le_sum (s := univ) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hlip j) 2

end Finite

/-- A bound on each component displacement controls the scalar noise. -/
theorem noise_bound (j : ι) {A : ℝ} (ha : 0 ≤ A)
    (hv : ‖g j x - g j c‖ ≤ A) (hb : ‖grad x - grad c‖ ≤ A) (hx : ‖x - u‖ ≤ 2 * D) :
    |noise g grad c u x j| ≤ 4 * A * D := by
  have he : ‖grad x - estimate g grad c x j‖ ≤ A + A := by
    rw [estimate, add_comm, ← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add hb hv)
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul he hx (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Width needs no separate control on the mean displacement. -/
theorem noise_width (j k : ι) {A : ℝ} (ha : 0 ≤ A) (hv : ∀ i, ‖g i x - g i c‖ ≤ A)
    (hx : ‖x - u‖ ≤ 2 * D) (grad : E → E) :
    noise g grad c u x j - noise g grad c u x k ≤ 4 * A * D := by
  unfold noise estimate
  rw [← inner_sub_left,
    show (grad x - (g j x - g j c + grad c)) - (grad x - (g k x - g k c + grad c)) =
      (g k x - g k c) - (g j x - g j c) by abel]
  have hw := (norm_sub_le _ _).trans (add_le_add (hv k) (hv j))
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul hw hx (norm_nonneg _) (by positivity)).trans_eq (by ring))

end LeanOptimization.VarianceReduction
