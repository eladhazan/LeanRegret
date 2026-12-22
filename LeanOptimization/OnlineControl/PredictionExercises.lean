module

public import LeanOptimization.OnlineControl.Nonlinear
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Prediction exercises in Chapter 13

The expanding example stops growing once it reaches the boundary. The
finite-state example uses one column per current state, as in Theorem 13.1.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.PredictionExercises

open Finset

section Expansion

variable {X : Type*} [PseudoMetricSpace X] {L ε : ℝ}

/-- Exercise 13.2. Compare one true step with one rounded step. -/
theorem tracking_step {f q : X → X} (net : ∀ x, dist x (q x) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y) (x s : X) :
    dist (f x) (q (f s)) ≤ L * dist x s + ε :=
  (dist_triangle _ (f s) _).trans (add_le_add (hf x s) (net (f s)))

/-- Geometric bound including the initial rounding error. -/
theorem tracking_bound {e : ℕ → ℝ} (hL : 1 < L) (h₀ : e 0 ≤ ε)
    (step : ∀ t, e (t+1) ≤ L * e t + ε) (t : ℕ) :
    e t ≤ ε * (L ^ (t+1) - 1) / (L - 1) := by
  have h := sub_pos.mpr hL
  rw [le_div_iff₀ h]
  induction t with
  | zero => simpa using mul_le_mul_of_nonneg_right h₀ h.le
  | succ t ih =>
    have h₁ := mul_le_mul_of_nonneg_right (step t) h.le
    have h₂ := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hL.le)
    rw [pow_succ L (t+1)]
    linarith only [h₁, h₂]

/-- A bounded example on the unit interval. -/
noncomputable def expand (L x : ℝ) : ℝ := min 1 (L * x)

theorem expand_lipschitz (hL : 1 < L) (x y : ℝ) :
    dist (expand L x) (expand L y) ≤ L * dist x y := by
  have hn : 0 ≤ L := zero_le_one.trans hL.le
  have aux (a b : ℝ) : expand L a - expand L b ≤ L * |a - b| := by
    unfold expand
    rcases le_total (L * b) 1 with hb | hb
    · rw [min_eq_right hb]
      have h := mul_le_mul_of_nonneg_left (le_abs_self (a - b)) hn
      linarith only [h, min_le_right (1 : ℝ) (L * a)]
    · rw [min_eq_left hb]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (mul_nonneg hn (abs_nonneg _))
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have h := aux y x
  rw [abs_sub_comm y x] at h
  exact ⟨by linarith only [h], aux x y⟩

/-- Starting at ε in [0,1], the state is ε L^t until saturation. -/
theorem expanding_state (hL : 1 < L) (he : ε ≤ 1) (t : ℕ) :
    (expand L)^[t] ε = min 1 (L ^ t * ε) := by
  induction t with
  | zero => simp [min_eq_right he]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    change min 1 (L * min 1 (L ^ t * ε)) = min 1 (L * (L ^ t * ε))
    rcases le_total (L ^ t * ε) 1 with h | h
    · rw [min_eq_right h]
    · have h' := mul_le_mul_of_nonneg_left h (zero_le_one.trans hL.le)
      rw [min_eq_left h, mul_one, min_eq_left hL.le,
        min_eq_left (show 1 ≤ L * (L ^ t * ε) by linarith only [h', hL])]

/-- For any grid rounding both ε and 0 to 0, the lifted state stays at 0.
An error budget below saturation forces exponentially fine resolution. -/
theorem grid_scale (hL : 1 < L) (he : ε ≤ 1) {q : ℝ → ℝ}
    (h₀ : q 0 = 0) (hr : q ε = 0) (t : ℕ) {r : ℝ} (h : r < 1)
    (budget : dist ((expand L)^[t] ε) ((fun s => q (expand L s))^[t] (q ε)) ≤ r) :
    ε ≤ r / L ^ t := by
  have fixed (k : ℕ) : (fun s => q (expand L s))^[k] (q ε) = 0 := by
    induction k with
    | zero => exact hr
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [expand, h₀]
  rw [fixed t, expanding_state hL he t, Real.dist_eq, sub_zero] at budget
  have hm := (le_abs_self (min 1 (L ^ t * ε))).trans budget
  rw [le_div_iff₀' (pow_pos (zero_lt_one.trans hL) t)]
  rcases le_total (L ^ t * ε) 1 with hl | hl
  · rwa [min_eq_right hl] at hm
  · rw [min_eq_left hl] at hm
    exact (h.not_ge hm).elim

end Expansion

/-- Pullback on observables is linear for any state dynamics. -/
noncomputable def koopman {X : Type*} (f : X → X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun g x := g (f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exercise 13.3. Squaring on positive states is not scalar multiplication. -/
theorem square_nonlinear : ¬ ∃ c : ℝ, ∀ x : ℝ, 0 < x → x ^ 2 = c * x := by
  rintro ⟨c, hc⟩
  have h₁ := hc 1 (by norm_num)
  have h₂ := hc 2 (by norm_num)
  linarith only [h₁, h₂]

/-- The log coordinate evolves by doubling. Its inverse recovers the output. -/
theorem log_lift {x : ℝ} (hx : 0 < x) :
    0 < x ^ 2 ∧ Real.log (x ^ 2) = 2 * Real.log x ∧ Real.exp (Real.log x) = x := by
  refine ⟨pow_pos hx 2, ?_, Real.exp_log hx⟩
  rw [Real.log_pow, Nat.cast_ofNat]

section Tokens

variable {S V : Type*} [Fintype V] [DecidableEq S]

/-- Exercise 13.4. Sum the probabilities of all tokens leading from s to z. -/
noncomputable def tokenColumn (p : S → V → ℝ) (f : S → V → S) (s z : S) : ℝ :=
  ∑ v, if f s v = z then p s v else 0

theorem stochastic [Fintype S] {p : S → V → ℝ} (f : S → V → S)
    (hp : ∀ s v, 0 ≤ p s v) (h₁ : ∀ s, ∑ v, p s v = 1) (s : S) :
    (∀ z, 0 ≤ tokenColumn p f s z) ∧ ∑ z, tokenColumn p f s z = 1 := by
  constructor
  · intro z
    unfold tokenColumn
    apply sum_nonneg
    intro v _
    split
    · exact hp s v
    · exact le_rfl
  · unfold tokenColumn
    rw [sum_comm]
    simp [h₁]

/-- Linear extension of the transition columns to distributions. -/
noncomputable def evolve [Fintype S] (p : S → V → ℝ) (f : S → V → S) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  Nonlinear.columns (tokenColumn p f)

theorem evolution [Fintype S] (p : S → V → ℝ) (f : S → V → S) (u : S → ℝ) (z : S) :
    evolve p f u z = ∑ s, u s * tokenColumn p f s z := by
  change (∑ s, u s • tokenColumn p f s) z = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A point mass on the emitted token gives a deterministic transition. -/
theorem deterministic [DecidableEq V] (emit : S → V) (f : S → V → S) (s z : S) :
    tokenColumn (fun x v => if v = emit x then 1 else 0) f s z =
      if f s (emit s) = z then 1 else 0 := by
  unfold tokenColumn
  rw [sum_eq_single_of_mem (emit s) (mem_univ _)]
  · simp
  · intro v _ hv
    simp [hv]

end Tokens

end LeanOptimization.OnlineControl.PredictionExercises
