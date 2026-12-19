module

public import LeanOCO.Chapter03.OGD

/-!
# Dynamic regret of online gradient descent

Hazan, *Introduction to Online Convex Optimization*, Theorem 10.1.
This module follows the zero-based time convention of the Chapter 3
implementation. It compares with any feasible path without choosing
an origin inside the feasible set or normalizing its diameter.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {D G η : ℝ} {x g u : ℕ → E} {f : ℕ → E → ℝ}

/-- The movement cost excludes the fixed one in the book's path length. -/
noncomputable def movement (u : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T - 1), ‖u (t+1) - u t‖

noncomputable def dynamicRegret (f : ℕ → E → ℝ) (x u : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, (f t (x t) - f t (u t))

omit [InnerProductSpace ℝ E] in
theorem movement_nonneg (u : ℕ → E) (T : ℕ) : 0 ≤ movement u T :=
  sum_nonneg (fun _ _ => norm_nonneg _)

omit [InnerProductSpace ℝ E] in
private theorem drift (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    {a b c : E} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    ‖a - b‖ ^ 2 - ‖a - c‖ ^ 2 ≤ 2 * D * ‖b - c‖ := by
  have h := norm_sub_norm_le (a - b) (a - c)
  rw [sub_sub_sub_cancel_left, norm_sub_rev c b] at h
  calc
    _ = (‖a-b‖ + ‖a-c‖) * (‖a-b‖ - ‖a-c‖) := by ring
    _ ≤ (‖a-b‖ + ‖a-c‖) * ‖b-c‖ := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [hd a ha b hb, hd a ha c hc]) (norm_nonneg _)

omit [InnerProductSpace ℝ E] in
private theorem telescope_path (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hx : ∀ t ≤ T, x t ∈ K) (hu : ∀ t < T, u t ∈ K) :
    (∑ t ∈ range T, (‖x t - u t‖ ^ 2 - ‖x (t+1) - u t‖ ^ 2)) +
      ‖x T - u (T-1)‖ ^ 2 ≤ D ^ 2 + 2 * D * movement u T ∨ T = 0 := by
  induction T with
  | zero => exact Or.inr rfl
  | succ k ih =>
    left
    rw [sum_range_succ, Nat.add_sub_cancel]
    cases k with
    | zero =>
      have h := pow_le_pow_left₀ (norm_nonneg _) (hd _ (hx 0 (by omega)) _ (hu 0 (by omega))) 2
      simp only [movement, Nat.sub_self, range_zero, sum_empty]
      linarith only [h]
    | succ k =>
      have h := (ih (fun t ht => hx t (by omega)) (fun t ht => hu t (by omega))).resolve_right
        (Nat.succ_ne_zero _)
      have hd' := drift hd (hx (k+1) (by omega)) (hu (k+1) (by omega)) (hu k (by omega))
      simp only [movement, Nat.add_sub_cancel] at h ⊢
      rw [sum_range_succ (f := fun t => ‖u (t+1) - u t‖)]
      linarith only [h,hd']

/-- Theorem 10.1 before tuning. Only the supporting inequality against
the current comparator is used at each play. -/
theorem dynamic_bound (run : IsOGDRun K T (fun _ => η) x g)
    (hK : Convex ℝ K) (hη : 0 < η) (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hu : ∀ t < T, u t ∈ K)
    (hs : ∀ t < T, f t (x t) + inner ℝ (g t) (u t - x t) ≤ f t (u t)) :
    dynamicRegret f x u T ≤
      (D^2 + 2*D*movement u T) / (2*η) + η/2 * G^2 * T := by
  have ht := telescope_path hd (fun t ht => run.mem t ht) hu
  have hb : (∑ t ∈ range T, (‖x t - u t‖ ^ 2 - ‖x (t+1) - u t‖ ^ 2)) ≤
      D^2 + 2*D*movement u T := by
    rcases ht with h | rfl
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
    · simp [movement, sq_nonneg]
  have hstep (t : ℕ) (ht : t ∈ range T) :
      2 * (f t (x t) - f t (u t)) ≤
        η⁻¹ * (‖x t - u t‖ ^ 2 - ‖x (t+1) - u t‖ ^ 2) + η * G^2 := by
    have h := hs t (mem_range.mp ht)
    rw [← neg_sub (x t), inner_neg_right] at h
    have hr := run.two_inner_le hK (hu t (mem_range.mp ht)) (mem_range.mp ht)
      (hg t (mem_range.mp ht)) hη (mul_inv_cancel₀ hη.ne')
    linarith only [h, hr]
  have h := sum_le_sum hstep
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  unfold dynamicRegret
  rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  linarith only [h, mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hη.le)]

/-- The optimal step for the preceding two-term bound. -/
noncomputable def dynamicRate (D G L : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (D^2 + 2*D*L) / (G * Real.sqrt T)

/-- A finite-horizon form of the dynamic guarantee, with path length
P = 1 + movement u T. Taking a constant comparator gives DG√T. -/
theorem dynamic_tuned (run : IsOGDRun K T (fun _ => dynamicRate D G (movement u T) T) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hu : ∀ t < T, u t ∈ K)
    (hs : ∀ t < T, f t (x t) + inner ℝ (g t) (u t - x t) ≤ f t (u t)) :
    dynamicRegret f x u T ≤ G * Real.sqrt T * Real.sqrt (D^2 + 2*D*movement u T) := by
  have hL := movement_nonneg u T
  have hC : 0 < D^2 + 2*D*movement u T := by positivity
  have hη : 0 < dynamicRate D G (movement u T) T := by unfold dynamicRate; positivity
  refine (dynamic_bound run hK hη hd hg hu hs).trans_eq ?_
  unfold dynamicRate
  generalize D^2 + 2*D*movement u T = C at hC ⊢
  field_simp
  rw [Real.sq_sqrt hC.le, Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ))]
  ring

end LeanOCO.Chapter10
