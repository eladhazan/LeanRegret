module

public import LeanOCO.Chapter03.SVM
public import LeanOCO.Chapter10.Pruning
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mathematical checks for the computational exercises

These statements concern real arithmetic, finite sums and an exact integer
count. Empirical results are reproduced independently by the notebook.
-/
set_option autoImplicit false
namespace OCOSolutions.Experiments
open Finset
noncomputable section
section SVM
open LeanOCO.Chapter02.SVM LeanOCO.Chapter03.SVM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} (a : Fin n → E)

/-- 3.4. Averaging over the sampled example gives the full update. The
identity works for any step size, in particular for 2/(t+1). -/
theorem svm_mean_step (hn : 0 < n) (x : E) (η : ℝ) :
    (n : ℝ)⁻¹ • ∑ i, (x - η • sample a 100 x i) =
      x - η • gradient a 100 x := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← smul_sum, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul,
    smul_comm (n : ℝ)⁻¹ η, unbiased a 100 hn]

/-- The full direction supports the exact regularized empirical objective. -/
theorem svm_model (x y : E) :
    objective a 100 x + inner ℝ (gradient a 100 x) (y - x) +
      (1 : ℝ)/2 * ‖y - x‖^2 ≤ objective a 100 y :=
  lower_model a (by norm_num) x y

/-- The first pre-update GD output is zero, so the first table entry is 100. -/
theorem initial_objective (hn : 0 < n) : objective a 100 0 = 100 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [objective, hinge, div_mul_cancel₀ _ hn']
end SVM

section Portfolio
variable {n : ℕ}

/-- 4.4 and 10.8. The empirical optimality certificate holds uniformly
over every alternative portfolio. The supporting inequality is the usual
first-order bound on the interval's loss, and m is a lower bound on all
gradient coordinates. -/
theorem portfolio_gap (u x g : Fin n → ℝ) (fu fx m : ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : ∑ i, x i = 1) (hm : ∀ i, m ≤ g i)
    (hsupport : fu + ∑ i, g i * (x i - u i) ≤ fx) :
    fu - fx ≤ (∑ i, g i * u i) - m := by
  have h : m ≤ ∑ i, g i * x i := calc
    m = ∑ i, m * x i := by rw [← mul_sum, ht, mul_one]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (hx i)
  simp only [mul_sub, sum_sub_distrib] at hsupport
  linarith

/-- Complementarity for the proposed support gives a valid dual lower
bound. This is the sufficient half of the metric projection test. -/
theorem metric_projection (u x g : Fin n → ℝ) (fu fx μ : ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : ∑ i, x i = 1) (hu : ∑ i, u i = 1)
    (hdual : ∀ i, 0 ≤ g i + μ) (hcomp : ∀ i, (g i + μ) * u i = 0)
    (hsupport : fu + ∑ i, g i * (x i - u i) ≤ fx) :
    fu ≤ fx := by
  have h := portfolio_gap u x g fu fx (-μ) hx ht (fun i => by linarith [hdual i]) hsupport
  have hz : (∑ i, g i * u i) + μ = 0 := calc
    _ = ∑ i, (g i + μ) * u i := by simp only [add_mul, sum_add_distrib, ← mul_sum, hu, mul_one]
    _ = 0 := sum_eq_zero fun i _ => hcomp i
  linarith
end Portfolio

/-- 7.5. The clipped residual maximizes the scalar dual objective. -/
def clip (x : ℝ) := max (-1 : ℝ) (min x 1)
def huber (x : ℝ) := clip x * x - clip x ^ 2 / 2

theorem clip_bound (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem huber_max (x p : ℝ) (hl : -1 ≤ p) (hr : p ≤ 1) :
    p * x - p ^ 2 / 2 ≤ huber x := by
  unfold huber clip
  rcases le_total x (-1) with hx | hx
  · rw [min_eq_left (by linarith : x ≤ 1), max_eq_left hx]
    nlinarith [sq_nonneg (p + 1), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]
  rcases le_total x 1 with hy | hy
  · rw [min_eq_left hy, max_eq_right hx]
    nlinarith [sq_nonneg (p-x)]
  rw [min_eq_right hy, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  nlinarith [sq_nonneg (p-1), mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy)]

theorem huber_support (x y : ℝ) : huber x + clip x * (y - x) ≤ huber y := by
  have h := huber_max y (clip x) (clip_bound x).1 (clip_bound x).2
  unfold huber at *
  linarith

/-- The reporting clip cannot increase absolute error on a valid rating. -/
theorem rating_clip (x y : ℝ) (hl : 1 ≤ y) (hr : y ≤ 5) :
    |max 1 (min x 5) - y| ≤ |x - y| := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_left (by linarith : x ≤ 5), max_eq_left hx, abs_of_nonpos (by linarith : 1-y ≤ 0),
        abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  rcases le_total x 5 with hy | hy
  · rw [min_eq_left hy, max_eq_right hx]
  rw [min_eq_right hy, max_eq_right (by norm_num : (1:ℝ) ≤ 5),
      abs_of_nonneg (by linarith : 0 ≤ 5-y), abs_of_nonneg (by linarith : 0 ≤ x-y)]
  linarith

/-- 10.8. The wealth-weighted posterior sums to one before pruning. -/
theorem posterior_mass {n : ℕ} (p r : Fin n → ℝ)
    (h : 0 < ∑ i, p i * r i) :
    ∑ i, p i * r i / (∑ j, p j * r j) = 1 := by
  rw [← sum_div, div_self h.ne']

/-- 11.2. Binary signs encode weighted misclassification exactly. -/
def mistakes {n : ℕ} (p s : Fin n → ℝ) : ℝ :=
  ∑ i, p i * (if s i = -1 then 1 else 0)

theorem error_formula {n : ℕ} (p s : Fin n → ℝ) (hp : ∑ i, p i = 1)
    (hs : ∀ i, s i = -1 ∨ s i = 1) :
    mistakes p s = (1 - ∑ i, p i * s i) / 2 := by
  have h : (∑ i, (p i - p i * s i)) = ∑ i, p i * (if s i = -1 then 1 else 0) * 2 := by
    apply sum_congr rfl
    intro i _
    rcases hs i with hi | hi <;> rw [hi] <;> norm_num
    ring
  rw [sum_sub_distrib, hp, ← sum_mul] at h
  unfold mistakes
  linarith

/-- Choosing the sign to match a maximum absolute correlation minimizes
error over both signs of every available pixel. -/
theorem best_pixel {m : ℕ} (corr : Fin m → ℝ) (j : Fin m)
    (h : ∀ i, |corr i| ≤ |corr j|) (i : Fin m) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    (1 - (if corr j < 0 then -1 else 1) * corr j) / 2 ≤ (1 - s * corr i) / 2 := by
  have he : (if corr j < 0 then -1 else 1) * corr j = |corr j| := by
    split
    · next ht => rw [abs_of_neg ht, neg_one_mul]
    · next ht => rw [abs_of_nonneg (le_of_not_gt ht), one_mul]
  rw [he]
  rcases hs with rfl | rfl <;> linarith [h i, le_abs_self (corr i), neg_le_abs (corr i)]
end
end OCOSolutions.Experiments

namespace OCOSolutions.Experiments
/-- The notebook's 1-based birth dates. Subtracting the result of
clearing the lowest set bit is equivalent to isolating that bit. -/
def keepThrough (i : ℕ) := i + 4 * (i - (i &&& (i-1))) + 1

def updates (T : ℕ) (prune : Bool) : ℕ :=
  ((List.range T).map fun j =>
    let i := j + 1
    (if prune then min T (keepThrough i) else T) - j).sum

/- Exact update counts, including the update on an expert's last round. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem update_counts : updates 120 false = 7260 ∧ updates 120 true = 1470 := by
  decide +kernel

end OCOSolutions.Experiments
