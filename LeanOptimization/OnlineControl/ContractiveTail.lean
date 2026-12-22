module

public import LeanOptimization.OnlineControl.Nonlinear

/-!
# Chapter 13. A bounded list of corrections for a contraction

The model is initialized from a finite orbit. Its observer need not know
the orbit. Geometric decay pays for the rescaling in that initialization
and controls the entire trajectory after the first pass through the list.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.ContractiveTail

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m t : ℕ} {q r D B : ℝ}

omit [NormedSpace ℝ E] in
/-- Output increments along the orbit of a contraction. -/
theorem increments {X : Type*} [PseudoMetricSpace X] (f : X → X) (h : X → E)
    (x : X) (hq : 0 ≤ q) (hf : ∀ a b, dist (f a) (f b) ≤ q * dist a b)
    (hh : ∀ a b, ‖h a - h b‖ ≤ dist a b) (i : ℕ) :
    ‖h (f^[i] x) - h (f^[i+1] x)‖ ≤ dist x (f x) * q^i := by
  refine (hh _ _).trans ?_
  induction i with
  | zero => simp
  | succ i ih =>
    have eq (j : ℕ) : f^[j+1] x = f (f^[j] x) := Function.iterate_succ_apply' f j x
    refine (congrArg₂ dist (eq i) (eq (i+1))).le.trans ?_
    refine (hf _ _).trans ((mul_le_mul_of_nonneg_left ih hq).trans (le_of_eq ?_))
    rw [pow_succ]
    ring

/-- Solve backwards with zero terminal correction. -/
theorem corrections (y : ℕ → E) (m : ℕ) (hq : 0 ≤ q) (hqr : q < r)
    (hD : 0 ≤ D) (step : ∀ t, ‖y t - y (t+1)‖ ≤ D * q^t) :
    ∃ d : ℕ → E, d m = 0 ∧ (∀ t < m, r • d t = d (t+1) + (y t - y (t+1))) ∧
      (∀ t ≤ m, ‖d t‖ ≤ D / (r-q) * q^t) := by
  have hr := hq.trans_lt hqr
  have hp := sub_pos.mpr hqr
  let u : ℕ → E := Nat.rec 0 (fun k z => r⁻¹ • (z + (y (m-(k+1)) - y (m-k))))
  let d : ℕ → E := fun i => u (m-i)
  have last : d m = 0 := by
    change u (m-m) = 0
    exact (congrArg u (Nat.sub_self m)).trans (show u 0 = 0 from rfl)
  have hs (k : ℕ) : u (k+1) = r⁻¹ • (u k + (y (m-(k+1)) - y (m-k))) := rfl
  have eq (i : ℕ) (hi : i < m) : r • d i = d (i+1) + (y i - y (i+1)) := by
    change r • u (m-i) = u (m-(i+1)) + (y i - y (i+1))
    rw [show m-i = m-(i+1)+1 by omega, hs, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, show m-(m-(i+1)+1) = i by omega, show m-(m-(i+1)) = i+1 by omega]
  refine ⟨d, last, eq, ?_⟩
  have bound (n : ℕ) : ∀ i : ℕ, i + n = m → ‖d i‖ ≤ D / (r-q) * q^i := by
    induction n with
    | zero =>
      intro i hi
      rw [show i = m by omega, last, norm_zero]
      positivity
    | succ n ih =>
      intro i hi
      apply le_of_mul_le_mul_left _ hr
      calc
        r * ‖d i‖ = ‖r • d i‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ ≤ D / (r-q) * q^(i+1) + D * q^i := by
          rw [eq i (by omega)]
          exact (norm_add_le _ _).trans (add_le_add (ih (i+1) (by omega)) (step i))
        _ = r * (D / (r-q) * q^i) := by
          rw [pow_succ]
          have e : D / (r-q) * (r-q) * q^i = D * q^i :=
            congrArg (fun z : ℝ => z * q^i) (div_mul_cancel₀ D hp.ne')
          linarith only [e]
  exact fun i hi => bound (m-i) i (by omega)

/-- The correction stored at position i is rescaled before the shifts. -/
theorem scaled_block {x : E} {i : ℕ} (hq : 0 ≤ q) (hqr : q < r)
    (hx : ‖x‖ ≤ B * q^i) : ‖(r^i)⁻¹ • x‖ ≤ B * (q/r)^i := by
  have hp := pow_pos (hq.trans_lt hqr) i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
    div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hx hp.le

/-- In particular every initially stored block has norm at most B. -/
theorem block_bound {x : E} {i : ℕ} (hq : 0 ≤ q) (hqr : q < r)
    (hB : 0 ≤ B) (hx : ‖x‖ ≤ B * q^i) : ‖(r^i)⁻¹ • x‖ ≤ B := by
  have hp := pow_pos (hq.trans_lt hqr) i
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
    div_le_iff₀ hp]
  exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqr.le i) hB)

/-- Squared energy of the whole list, independent of its length. -/
theorem list_energy {d : ℕ → E} (hq : 0 ≤ q) (hqr : q < r)
    (hd : ∀ i ≤ m, ‖d i‖ ≤ B * q^i) :
    (∑ i ∈ range m, ‖(r^i)⁻¹ • d i‖^2) ≤ B^2 / (1-(q/r)^2) := by
  have hr := hq.trans_lt hqr
  refine le_trans ?_ (Nonlinear.geometric_transient (div_nonneg hq hr.le)
    ((div_lt_one hr).mpr hqr) B m)
  apply sum_le_sum
  intro i hi
  exact pow_le_pow_left₀ (norm_nonneg _) (scaled_block hq hqr (hd i (mem_range.mp hi).le)) 2

omit [NormedSpace ℝ E] in
private theorem travel (a : ℕ → E) (b : ℕ → ℝ)
    (step : ∀ i, ‖a (i+1) - a i‖ ≤ b i - b (i+1)) (ht : m ≤ t) :
    ‖a t - a m‖ ≤ b m - b t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  subst t
  induction n with
  | zero => simp
  | succ n ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub (a (m+n+1)) (a (m+n)) (a m)).trans ?_
    exact (add_le_add (step (m+n)) ih).trans_eq (by rw [add_comm, sub_add_sub_cancel, Nat.add_assoc])

/-- After the exact prefix, changes of the model's base telescope. -/
theorem tail_error {y s w : ℕ → E} (hq : 0 ≤ q) (hlt : q < 1)
    (hr : r = (1+q)/2) (hD : 0 ≤ D) (step : ∀ i, ‖y i - y (i+1)‖ ≤ D*q^i)
    (start : s m = y m) (update : ∀ i, s (i+1) = s i + (1-r) • w i)
    (hw : ∀ i, ‖w i‖ ≤ D / (r-q) * r^i) (ht : m ≤ t) :
    ‖s t + w t - y t‖ ≤ 3 * D * r^m / (1-q) := by
  have hd : 0 < 1-q := sub_pos.mpr hlt
  have hqr : q < r := by linarith
  have hr1 : 0 ≤ 1-r := by linarith
  have hs : ‖s t - s m‖ ≤ D/(r-q)*r^m - D/(r-q)*r^t := by
    refine travel s (fun i => D/(r-q)*r^i) ?_ ht
    intro i
    rw [update, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr1]
    refine (mul_le_mul_of_nonneg_left (hw i) hr1).trans (le_of_eq ?_)
    rw [pow_succ]
    ring
  have hy : ‖y t - y m‖ ≤ D/(1-q)*q^m - D/(1-q)*q^t := by
    refine travel y (fun i => D/(1-q)*q^i) ?_ ht
    intro i
    rw [norm_sub_rev]
    refine (step i).trans (le_of_eq ?_)
    rw [pow_succ]
    have e : D / (1-q) * (1-q) * q^i = D * q^i :=
      congrArg (fun z : ℝ => z * q^i) (div_mul_cancel₀ D hd.ne')
    linarith only [e]
  have hmodel : ‖s t + w t - y m‖ ≤ D / (r-q) * r^m := by
    rw [← start, add_sub_right_comm]
    exact (norm_add_le _ _).trans ((add_le_add hs (hw t)).trans (by rw [sub_add_cancel]))
  have hu : ‖y m - y t‖ ≤ D / (1-q) * r^m := by
    rw [norm_sub_rev]
    exact (hy.trans (sub_le_self _ (by positivity))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqr.le m) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (y m) _).trans
    ((add_le_add hmodel hu).trans (le_of_eq ?_))
  have hp := sub_pos.mpr hqr
  have ratio : D / (r-q) = 2 * D / (1-q) := by
    apply (div_eq_iff hp.ne').mpr
    rw [show r-q = (1-q)/2 by linarith]
    linarith only [div_mul_cancel₀ (2*D) hd.ne']
  rw [ratio]
  ring

end LeanOptimization.OnlineControl.ContractiveTail
