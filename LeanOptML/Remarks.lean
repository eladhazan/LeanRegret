module

public import LeanOptML.Fourier
public import LeanOptML.Harmonica
public import Mathlib.Analysis.Convex.Function

/-!
# Examples and convexity in Chapter 11

Parity exhibits the limitation of a low-degree dictionary. A second example
changes the value of the objective at just one point. The convexity proof
of the penalized objective allows arbitrary, possibly noisy observations.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset

variable {n d : ℕ}

/-- Remark 11.3. If all n bits contribute through their parity, every
fit of degree below n has mean squared error at least one, regardless of
the coefficient budget. -/
theorem parity_obstruction (hd : d < n) {k τ : ℝ} (ht : τ < 1) :
    ¬ Approximate (fun x : Cube n => walsh x univ) d k τ := by
  rintro ⟨a, _, hfit⟩
  let g (x : Cube n) := ∑ S, walsh x (S : Terms n d).val * a S
  have cross : ∑ x, walsh x univ * g x = 0 := by
    simp only [g, mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro S _
    have hne : (univ : Cube n) ≠ S.val := by
      intro h
      have hh := S.property
      rw [← h, card_univ, Fintype.card_fin] at hh
      exact (not_le.mpr hd) hh
    rw [← sum_mul, walsh_orthogonal hne, zero_mul]
  have low : (∑ x : Cube n, ((1 : ℝ) - 2 * (walsh x univ * g x))) ≤
      ∑ x : Cube n, (walsh x univ - g x)^2 := by
    apply sum_le_sum
    intro x _
    nlinarith only [walsh_unit x univ, sq_nonneg (g x)]
  rw [sum_sub_distrib, ← mul_sum, cross] at low
  have lower : (2 : ℝ)^n ≤ ∑ x : Cube n, (walsh x univ - g x)^2 := by
    simpa [Fintype.card_finset, Cube] using low
  have bad := lower.trans hfit
  exact (not_le.mpr (mul_lt_of_lt_one_right (by positivity : 0 < (2 : ℝ)^n) ht)) bad

/-- A constant predictor can have exponentially small mean squared error
and still return a configuration whose excess objective value is one. -/
theorem point_exception {u v : Cube n} (hne : v ≠ u) :
    ∃ f g : Cube n → ℝ, (∀ x, |f x| ≤ 1) ∧ (∀ x, g x = 0) ∧
      (∑ x, (f x - g x)^2) / 2^n = 1 / 2^n ∧
      (∀ x, f u ≤ f x) ∧ (∀ x, g v ≤ g x) ∧ f v = f u + 1 := by
  let f (x : Cube n) : ℝ := if x = u then -1 else 0
  refine ⟨f, fun _ => 0, ?_, fun _ => rfl, ?_, ?_, fun _ => le_rfl, ?_⟩
  · intro x
    by_cases h : x = u <;> simp [f, h]
  · have hs : ∑ x, (f x - 0)^2 = (1:ℝ) := by
      rw [sum_eq_single u]
      · simp [f]
      · intro x _ h
        simp [f, h]
      · simp
    exact congrArg (fun c : ℝ => c / 2^n) hs
  · intro x
    by_cases h : x = u <;> simp [f, h]
  · simp [f, hne]

variable {ι : Type*} [Fintype ι] {T : ℕ}

noncomputable def penalized (A : Fin T → ι → ℝ) (y : Fin T → ℝ) (r : ℝ) (z : ι → ℝ) :
    ℝ := (∑ t, (predict (A t) z - y t)^2) + r * mass univ z

/-- Remark 11.5. The LASSO objective is convex for every design and every
observation vector. No statistical assumptions are needed. -/
theorem penalized_convex (A : Fin T → ι → ℝ) (y : Fin T → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ Set.univ (penalized A y r) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ a b ha hb hab
  have linear (t : Fin T) : predict (A t) (a • x + b • z) =
      a * predict (A t) x + b * predict (A t) z := by
    unfold predict
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have square (u v : ℝ) : (a*u + b*v)^2 ≤ a*u^2 + b*v^2 := by
    have hh := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))
    have h : b = 1-a := by linarith only [hab]
    rw [h] at hh ⊢
    linarith only [hh]
  have residual : (∑ t, (predict (A t) (a • x + b • z) - y t)^2) ≤
      a * (∑ t, (predict (A t) x - y t)^2) + b * (∑ t, (predict (A t) z - y t)^2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    have he : predict (A t) (a • x + b • z) - y t =
        a * (predict (A t) x - y t) + b * (predict (A t) z - y t) := by
      rw [linear]
      linarith only [congrArg (fun c : ℝ => c * y t) hab]
    simp only [he]
    exact square _ _
  have penalty : mass univ (a • x + b • z) ≤ a * mass univ x + b * mass univ z := by
    unfold mass
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x i) (b*z i)
  simp only [penalized, smul_eq_mul]
  linarith only [residual, mul_le_mul_of_nonneg_left penalty hr]

theorem lassoLoss_convex (A : Fin T → ι → ℝ) (u : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ConvexOn ℝ Set.univ (fun z => lassoLoss A u z r) :=
  penalized_convex A (fun t => predict (A t) u) hr

end LeanOptML.Chapter11
