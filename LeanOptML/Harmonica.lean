module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Deterministic part of the Harmonica guarantee

The fit minimizes the unnormalized objective of (11.4). The coherence
threshold does not depend on the target accuracy. We bound the one-norm
directly after truncation, so the final guarantee holds at every point.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset

variable {ι X : Type*} [Fintype ι] {T k : ℕ} {ε : ℝ} {a z u : ι → ℝ}
    {A : Fin T → ι → ℝ} {J K : Finset ι}

noncomputable def predict (row a : ι → ℝ) : ℝ := ∑ i, row i * a i

noncomputable def mass (J : Finset ι) (u : ι → ℝ) : ℝ := ∑ i ∈ J, |u i|

noncomputable def lassoLoss (A : Fin T → ι → ℝ) (a z : ι → ℝ) (r : ℝ) : ℝ :=
  (∑ t, (predict (A t) z - predict (A t) a)^2) + r * mass univ z

/-- A solution of (11.4) for noiseless labels given by the coefficients a. -/
def IsLasso (A : Fin T → ι → ℝ) (a z : ι → ℝ) (r : ℝ) : Prop :=
  ∀ b, lassoLoss A a z r ≤ lassoLoss A a b r

/-- Retaining the k coefficients of largest magnitude maximizes the retained
one-norm. We allow any tie breaking. -/
def TopK (z : ι → ℝ) (k : ℕ) (K : Finset ι) : Prop :=
  K.card = k ∧ ∀ J : Finset ι, J.card ≤ k → mass J z ≤ mass K z

noncomputable def truncate [DecidableEq ι] (K : Finset ι) (z : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ K then z i else 0

omit [Fintype ι] in
theorem mass_nonneg (J : Finset ι) (u : ι → ℝ) : 0 ≤ mass J u :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem predict_sub (row z a : ι → ℝ) :
    predict row (z - a) = predict row z - predict row a := by
  simp only [predict, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Cauchy–Schwarz restricted to the true support. -/
theorem mass_sq_le (hJ : J.card ≤ k) (u : ι → ℝ) :
    mass J u ^ 2 ≤ k * ∑ i, u i ^ 2 := by
  have hc : (J.card : ℝ) ≤ k := by exact_mod_cast hJ
  have hs : (∑ i ∈ J, u i ^ 2) ≤ ∑ i, u i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun i => |u i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul hc hs (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

private theorem gram_form (A : Fin T → ι → ℝ) (u : ι → ℝ) :
    (∑ t, predict (A t) u ^ 2) =
      ∑ i, ∑ j, (∑ t, A t i * A t j) * (u i * u j) := by
  simp only [predict, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  ring

variable [DecidableEq ι]

theorem mass_compl (J : Finset ι) (u : ι → ℝ) :
    mass J u + mass Jᶜ u = mass univ u :=
  sum_add_sum_compl J (fun i => |u i|)

/-- Lower bound the empirical quadratic form by the diagonal minus the
largest off-diagonal entry times the squared one-norm. -/
theorem gram_lower {b : ℝ} (hb : 0 ≤ b)
    (hdiag : ∀ i, ∑ t, A t i * A t i = (T : ℝ))
    (hcoh : ∀ i j, i ≠ j → |∑ t, A t i * A t j| ≤ b) (u : ι → ℝ) :
    T * (∑ i, u i ^ 2) - b * mass univ u ^ 2 ≤ ∑ t, predict (A t) u ^ 2 := by
  have pair (i j : ι) :
      (if j = i then (T : ℝ) * u i ^ 2 else 0) - b * |u i| * |u j| ≤
        (∑ t, A t i * A t j) * (u i * u j) := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, hdiag, sq]
      exact sub_le_self _ (by positivity)
    rw [ite_eq_right h, zero_sub, mul_assoc]
    have hh := mul_le_mul_of_nonneg_right (hcoh i j (Ne.symm h)) (abs_nonneg (u i * u j))
    rw [← abs_mul, abs_mul (u i)] at hh
    exact (abs_le.mp hh).1
  have low := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun j _ => pair i j
  rw [gram_form]
  refine le_trans (le_of_eq ?_) low
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← sum_mul]
  unfold mass
  ring

/-- Comparing to the feasible true vector gives the cone inequality. -/
theorem mass_cone (hs : ∀ i, i ∉ J → a i = 0) (z : ι → ℝ) :
    mass univ a - mass univ z ≤ 2 * mass J (z - a) - mass univ (z - a) := by
  have ht : mass J a ≤ mass J (z - a) + mass J z := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply, abs_sub_comm]
    simpa only [sub_zero] using abs_sub_le (a i) (z i) 0
  have ha : mass Jᶜ a = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hs i (mem_compl.mp hi), abs_zero]
  have hz : mass Jᶜ (z - a) = mass Jᶜ z := by
    apply sum_congr rfl
    intro i hi
    rw [Pi.sub_apply, hs i (mem_compl.mp hi), sub_zero]
  linarith only [ht, ha, hz, mass_compl J a, mass_compl J z, mass_compl J (z - a)]

private theorem scalar_recovery {n r e S U Q R : ℝ} (hn : 0 < n) (hr : 0 < r)
    (he : 0 < e) (hS : 0 ≤ S) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hc : S ^ 2 ≤ r * Q)
    (hl : n * Q - n / (8 * r) * U ^ 2 ≤ R)
    (hu : R ≤ n * e / (16 * r) * (2 * S - U)) (hsu : S ≤ U) :
    U ≤ e / 4 := by
  have hcone : U ≤ 2 * S := by
    have hh := hR.trans hu
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))
  have hsquare : U^2 ≤ 4 * S^2 := by
    nlinarith only [sq_le_sq' (show -(2*S) ≤ U by linarith) hcone]
  have h3 := mul_le_mul_of_nonneg_left hsu he.le
  have ht := hl.trans hu
  field_simp at ht
  have aux : S * (8 * S - e) ≤ 0 := by
    linarith only [ht, hc, hsquare, h3]
  by_cases hs : S = 0
  · linarith
  have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hs)
  have hlast := nonpos_of_mul_nonpos_right aux hpos
  linarith only [hcone, hlast]

/-- At the selected penalty the entire fitted vector is accurate in one-norm. -/
theorem lasso_recovery (hT : 0 < T) (hk : 0 < k) (hε : 0 < ε)
    (hdiag : ∀ i, ∑ t, A t i * A t i = (T : ℝ))
    (hcoh : ∀ i j, i ≠ j → |∑ t, A t i * A t j| ≤ (T : ℝ) / (8 * k))
    (hs : ∀ i, i ∉ J → a i = 0) (hJ : J.card ≤ k)
    (hfit : IsLasso A a z (T * ε / (16 * k))) :
    mass univ (z - a) ≤ ε / 4 := by
  let r := T * ε / (16 * k)
  have hr : 0 < r := by unfold r; positivity
  have h := hfit a
  change lassoLoss A a z r ≤ lassoLoss A a a r at h
  simp only [lassoLoss, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add] at h
  have ht : (∑ t, predict (A t) (z - a) ^ 2) ≤
      r * (2 * mass J (z - a) - mass univ (z - a)) := by
    simp only [predict_sub]
    linarith only [h, mul_le_mul_of_nonneg_left (mass_cone hs z) hr.le]
  exact scalar_recovery (by exact_mod_cast hT : (0:ℝ) < T)
    (by exact_mod_cast hk : (0:ℝ) < k) hε (mass_nonneg _ _) (mass_nonneg _ _)
    (sum_nonneg fun _ _ => sq_nonneg _) (mass_sq_le hJ (z - a))
    (gram_lower (by positivity : 0 ≤ (T:ℝ) / (8*k)) hdiag hcoh (z - a)) ht
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => abs_nonneg _)

/-- The k-term truncation at most doubles the one-norm error. -/
theorem truncation_error (hs : ∀ i, i ∉ J → a i = 0) (hJ : J.card ≤ k)
    (htop : TopK z k K) : mass univ (truncate K z - a) ≤ 2 * mass univ (z - a) := by
  have h0 : mass K (truncate K z - z) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [Pi.sub_apply, truncate, ite_eq_left hi, sub_self, abs_zero]
  have h1 : mass Kᶜ (truncate K z - z) = mass Kᶜ z := by
    apply sum_congr rfl
    intro i hi
    simp only [Pi.sub_apply, truncate, ite_eq_right (mem_compl.mp hi), zero_sub, abs_neg]
  have h2 : mass Jᶜ (z - a) = mass Jᶜ z := by
    apply sum_congr rfl
    intro i hi
    rw [Pi.sub_apply, hs i (mem_compl.mp hi), sub_zero]
  have h3 : mass univ (truncate K z - a) ≤
      mass univ (truncate K z - z) + mass univ (z - a) := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    exact abs_sub_le _ (z i) _
  linarith only [h0, h1, h2, h3, htop.2 J hJ, mass_nonneg J (z - a), mass_compl J z,
    mass_compl K z, mass_compl J (z - a), mass_compl K (truncate K z - z)]

omit [DecidableEq ι] in
theorem predict_error {row : ι → ℝ} (h : ∀ i, |row i| ≤ 1) (b a : ι → ℝ) :
    |predict row b - predict row a| ≤ mass univ (b - a) := by
  rw [← predict_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (h i) (abs_nonneg ((b - a) i))

/-- Theorem 11.6 on a coherent design. The output competes against every
point, even one that was never sampled. -/
theorem harmonica {φ : X → ι → ℝ} {x : X}
    (hT : 0 < T) (hk : 0 < k) (hε : 0 < ε)
    (hdiag : ∀ i, ∑ t, A t i * A t i = (T : ℝ))
    (hcoh : ∀ i j, i ≠ j → |∑ t, A t i * A t j| ≤ (T : ℝ) / (8 * k))
    (hs : ∀ i, i ∉ J → a i = 0) (hJ : J.card ≤ k)
    (hfit : IsLasso A a z (T * ε / (16 * k))) (htop : TopK z k K)
    (hφ : ∀ x i, |φ x i| ≤ 1)
    (hmin : ∀ y, predict (φ x) (truncate K z) ≤ predict (φ y) (truncate K z)) (y : X) :
    predict (φ x) a ≤ predict (φ y) a + ε := by
  have h := lasso_recovery hT hk hε hdiag hcoh hs hJ hfit
  have ht := truncation_error hs hJ htop
  have hp (w : X) := abs_le.mp (predict_error (hφ w) (truncate K z) a)
  linarith only [h, ht, (hp x).1, (hp y).2, hmin y]

end LeanOptML.Chapter11
