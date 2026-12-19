module

public import LeanOptML.Inverse
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp

/-!
# Averaging sampled Newton directions

Use the finite product of independent draws. The local norm is represented
by a linear map R (a square root of the Hessian). All variance estimates
apply in this norm and do not require a union bound over coordinates.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Finset
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [Fintype Ω] {Y : Ω → E} {C : ℝ}

private theorem shift_sum (hz : ∑ i, Y i = 0) (a : E) :
    ∑ i, ‖Y i + a‖^2 = (∑ i, ‖Y i‖^2) + Fintype.card Ω * ‖a‖^2 := by
  simp only [norm_add_sq_real, sum_add_distrib, ← mul_sum, ← sum_inner,
    hz, inner_zero_left, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul]

/-- The expected squared length of n independent centered draws grows at
most linearly. -/
theorem sum_variance (hz : ∑ i, Y i = 0)
    (hy : ∑ i, ‖Y i‖^2 ≤ Fintype.card Ω * C) (n : ℕ) :
    (∑ w : Fin n → Ω, ‖∑ t, Y (w t)‖^2) ≤
      Fintype.card (Fin n → Ω) * ((n : ℝ) * C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
      ← e.sum_comp (fun w : Fin (n+1) → Ω => ‖∑ t, Y (w t)‖^2),
      Fintype.sum_prod_type, sum_comm]
    have step (w : Fin n → Ω) :
        (∑ i, ‖∑ t, Y (e (i,w) t)‖^2) ≤
          (Fintype.card Ω : ℝ) * C + Fintype.card Ω * ‖∑ t, Y (w t)‖^2 := by
      change (∑ i, ‖∑ t : Fin (n+1), Y (Fin.cons i w t)‖^2) ≤ _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, shift_sum hz]
      exact add_le_add_left hy _
    refine (sum_le_sum (fun w _ => step w)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))]

variable [Nonempty Ω]

/-- A batch mean of n independent copies of F. -/
noncomputable def batch {n : ℕ} (F : Ω → E) (w : Fin n → Ω) : E :=
  sampleMean (fun t => F (w t))

theorem batch_variance (R : E →ₗ[ℝ] E) (F : Ω → E) (hb : ∀ i, ‖R (F i)‖ ≤ C)
    (n : ℕ) :
    (∑ w : Fin n → Ω, ((n : ℝ) * ‖R (batch F w - sampleMean F)‖)^2) ≤
      Fintype.card (Fin n → Ω) * ((n : ℝ) * C^2) := by
  let Y := fun i => R (F i) - R (sampleMean F)
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hz : ∑ i, Y i = 0 := by
    unfold Y
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, sampleMean,
      map_smul, smul_inv_smul₀ hc.ne', map_sum, sub_self]
  have hy : ∑ i, ‖Y i‖^2 ≤ Fintype.card Ω * C^2 := by
    have h := shift_sum hz (R (sampleMean F))
    simp only [Y, sub_add_cancel] at h
    have h' := sum_le_sum (s := univ) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    rw [sum_const, card_univ, nsmul_eq_mul] at h'
    exact (le_add_of_nonneg_right (by positivity)).trans (h.ge.trans h')
  refine le_trans (le_of_eq ?_) (sum_variance hz hy n)
  apply sum_congr rfl
  intro w _
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : ∑ t, Y (w t) = (n : ℝ) • R (batch F w - sampleMean F) := by
    have avg : (n : ℝ) • R (sampleMean (fun t => F (w t))) = ∑ t, R (F (w t)) := by
      rw [sampleMean, Fintype.card_fin, map_smul, smul_inv_smul₀ hn', map_sum]
    unfold Y batch
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      map_sub, smul_sub, avg]
  rw [e, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- The probability bound is stated as a count on the actual product sample
space. Set p = δ/T to obtain the sample size in Section 10.4. -/
theorem batch_accuracy (R : E →ₗ[ℝ] E) (F : Ω → E) {u : E}
    {n : ℕ} {p l b : ℝ} (hn : 0 < n) (_hp : 0 < p) (hl : 0 < l)
    (hb : ∀ i, ‖R (F i)‖ ≤ b*l)
    (hbias : ‖R (u - sampleMean F)‖ ≤ l / 4)
    (hs : 16 * b^2 ≤ p * n) :
    ((univ.filter (fun w : Fin n → Ω =>
      l/2 < ‖R (batch F w - u)‖)).card : ℝ) ≤
      p * Fintype.card (Fin n → Ω) := by
  let bad := univ.filter (fun w : Fin n → Ω => l/2 < ‖R (batch F w - u)‖)
  let V (w : Fin n → Ω) := ((n : ℝ) * ‖R (batch F w - sampleMean F)‖)^2
  have hn' : 0 < (n : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((n : ℝ) * (l/4))^2 by positivity)
  calc
    _ = ∑ _w ∈ bad, ((n : ℝ) * (l/4))^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ bad, V w := by
      apply sum_le_sum
      intro w hw
      have hw' : l/2 < ‖R (batch F w - u)‖ := (mem_filter.mp hw).2
      have e : R (batch F w - u) =
          R (batch F w - sampleMean F) - R (u - sampleMean F) := by
        rw [← map_sub, sub_sub_sub_cancel_right]
      rw [e] at hw'
      have h := hw'.trans_le (norm_sub_le _ _)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith only [h, hbias]) hn'.le) 2
    _ ≤ ∑ w, V w := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := (batch_variance R F hb n).trans (by
      have h := mul_le_mul_of_nonneg_right hs
        (show (0:ℝ) ≤ Fintype.card (Fin n → Ω) * (n:ℝ) * l^2 by positivity)
      linarith only [h])

end LeanOptML.Chapter10
