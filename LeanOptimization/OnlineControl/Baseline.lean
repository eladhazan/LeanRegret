module

public import Mathlib.Analysis.Normed.Operator.Basic
public import LeanOptimization.OnlineControl.Policies
public import LeanOptimization.OnlineControl.FiniteMemory

/-!
# Which policies share the baseline?

Definition 6.5 allows the stabilizing gain to vary with the policy.
The loss optimized in Chapter 7 fixes that gain and learns only the
disturbance coefficients. The distinction matters already for a scalar
system with A = B = 0, zero start, w = 1 and gain bound one.

For the fixed baseline 0, compare against gain 1 plus one unit of
lag-one correction. For the fixed baseline −1, compare against the
purely linear gain 1. These are different tests of the comparison class.
Both use the book's zero intercept convention.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Baseline

open Finset

/-- If the baseline is allowed to change with the comparator, any
stabilizing linear controller is exactly a DAC with zero coefficients.
The identity holds on every state and disturbance history. -/
theorem linear_is_dac {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (K : S →ₗ[ℝ] U) (h : ℕ)
    {γ : ℝ} :
    ∃ M : Fin h → S →L[ℝ] U, (∑ i, ‖M i‖) ≤ γ^2 ∧
      ∀ (x : S) (w : ℕ → S) (t : ℕ), K x + ∑ i, M i (delay w 1 t i.val) = K x := by
  refine ⟨0, ?_, ?_⟩
  · simpa using (sq_nonneg γ)
  · intros
    simp

noncomputable section
variable {h T : ℕ}

def state (t : ℕ) : ℝ := if t = 0 then 0 else 1

theorem trajectory (u : ℕ → ℝ) (t : ℕ) :
    state (t+1) = 0 * state t + 0 * u t + 1 := by simp [state]

/-- Every gain has the same closed loop in this example. -/
theorem stable (T : ℕ) : HasGain (fun _ => (0 : ℝ →+ ℝ)) T 1 := by
  intro n hn ε he x init step
  cases n with
  | zero => simpa [init] using he
  | succ t => simpa using step t (Nat.lt_succ_self t)

def act (k : ℝ) (m : Fin h → ℝ) (t : ℕ) :=
  k * state t + ∑ i, m i * delay (fun _ => (1 : ℝ)) 1 t i.val

def cost (a u : ℝ) := |a - u|

theorem cost_properties (a : ℝ) : ConvexOn ℝ Set.univ (cost a) ∧
    (∀ u v, |cost a u - cost a v| ≤ |u-v|) ∧
    (∀ u, |a| ≤ 2 → |u| ≤ 2 → cost a u ≤ 4) := by
  refine ⟨⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ r s hr hs hrs
    simp only [cost, smul_eq_mul]
    rw [show a - (r*x+s*y) = r*(a-x)+s*(a-y) by linear_combination -a*hrs]
    simpa [abs_mul, abs_of_nonneg hr, abs_of_nonneg hs] using abs_add_le (r*(a-x)) (s*(a-y))
  · intro u v
    unfold cost
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  · intro u ha hu
    exact (abs_sub _ _).trans (by linarith)

theorem act_range {m : Fin h → ℝ} {k : ℝ} (budget : ∑ i, |m i| ≤ 1) (t : ℕ) :
    |act k m t - k * state t| ≤ 1 := by
  rw [act, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans budget)
  intro i _
  unfold delay
  split <;> simp [abs_nonneg]

theorem lag_one (t : ℕ) : act 1 (fun _ : Fin 1 => 1) t = 2 * state t := by
  cases t <;> norm_num [act, state, delay, Fin.sum_univ_one]

theorem mass_one : (∑ _ : Fin 1, |(1 : ℝ)|) = 1 := by simp

private theorem gap (k : ℝ) (m : ℕ → Fin h → ℝ) (budget : ∀ t ≤ T, ∑ i, |m t i| ≤ 1)
    (target : ℕ → ℝ) (zero : target 0 = 0) (later : ∀ t, target (t+1) = k+2) :
    (T : ℝ) ≤ ∑ t ∈ range (T+1),
      (cost (k+2) (act k (m t) t) - cost (k+2) (target t)) := by
  rw [sum_range_succ', zero, show act k (m 0) 0 = 0 by simp [act, state, delay], sub_self, add_zero]
  calc
    (T : ℝ) = ∑ _ ∈ range T, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have a := (abs_le.mp (act_range (k := k) (budget (i+1) (mem_range.mp hi)) (i+1))).2
      simp only [state, Nat.succ_ne_zero, ite_false, mul_one] at a
      rw [later, cost, cost, sub_self, abs_zero, sub_zero]
      exact le_trans (by linarith only [a]) (le_abs_self _)

/-- A learner with baseline zero has at least T regret in T+1 rounds
against a DAC with a different baseline. This holds even for arbitrary
adaptive coefficients, with any positive memory length. -/
theorem changing_baseline (m : ℕ → Fin h → ℝ) (budget : ∀ t ≤ T, ∑ i, |m t i| ≤ 1) :
    (T : ℝ) ≤ ∑ t ∈ range (T+1),
      (cost 2 (act 0 (m t) t) - cost 2 (act 1 (fun _ : Fin 1 => 1) t)) := by
  simpa only [zero_add] using gap 0 m budget (act 1 (fun _ : Fin 1 => 1))
    (by simp [lag_one, state]) (by intro t; simp [lag_one, state])

/-- With a prescribed baseline −1, even the linear gain +1 is missed
by a unit coefficient budget. In the literal variable-baseline class
the same comparator is available exactly by linear_is_dac. -/
theorem prescribed_baseline (m : ℕ → Fin h → ℝ) (budget : ∀ t ≤ T, ∑ i, |m t i| ≤ 1) :
    (T : ℝ) ≤ ∑ t ∈ range (T+1), (cost 1 (act (-1) (m t) t) - cost 1 (state t)) := by
  simpa only [show (-1:ℝ) + 2 = 1 by norm_num] using gap (-1) m budget state (by simp [state]) (by intro t; norm_num [state])

open FiniteMemory

/-- A fixed-baseline replacement for Lemma 6.7. Each gain is bounded
separately. Restore the baseline before measuring action error. -/
theorem common_baseline {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {t : ℕ} {γ ε : ℝ}
    (A : S →L[ℝ] S) (B : U →L[ℝ] S) (K K₀ : S →L[ℝ] U)
    (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ) (hk : ‖K‖ ≤ γ) (hk₀ : ‖K₀‖ ≤ γ)
    (closed : ∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - (A + B.comp K) (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (base : ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < t, ‖y (j+1) - (A + B.comp K₀) (y j)‖ ≤ 1) → ‖y t‖ ≤ γ)
    {x z w : ℕ → S} (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (start : x 0 = 0) (step : ∀ j, x (j+1) = A (x j) + B (K (x j)) + w j)
    (zero : z 0 = 0)
    (dac : ∀ j < t, z (j+1) = A (z j) + B (K₀ (z j) +
      window (fun i => (K - K₀).comp ((A + B.comp K) ^ i)) w h j) + w j)
    (he : 0 < ε) (cut : γ * Real.log (4 * γ ^ 6 / ε) ≤ (h : ℝ)) :
    let W := fun i : ℕ => (K - K₀).comp ((A + B.comp K) ^ i)
    (∑ i ∈ range h, ‖W i‖) ≤ 2 * γ ^ 3 ∧
    max ‖x t - z t‖ ‖K (x t) - (K₀ (z t) + window W w h t)‖ ≤ ε := by
  have hp := zero_lt_one.trans_le hg
  have hρ : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
  have budget : (1-1/γ) * γ + 1 ≤ γ := by field_simp; linarith
  have eq : A + B.comp K = A + B.comp K₀ + B.comp (K - K₀) := by
    ext s
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, map_sub]
    abel
  obtain ⟨mass, act', st⟩ := approximate_linear (A + B.comp K) (A + B.comp K₀) B
    (K - K₀) eq hρ hp.le budget hp.le (decay_of_stability _ hg closed)
    hw start step zero (h := h) (by intro j hj; rw [dac j hj, fold_feedback]) hp base
  have G : ‖K - K₀‖ * γ * γ ≤ 2 * γ ^ 3 := by
    have a := (norm_sub_le K K₀).trans (add_le_add hk hk₀)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a hp.le) hp.le).trans
      (le_of_eq (by ring))
  let e := 2 * γ ^ 5 * (1-1/γ)^h
  have act_le : ‖(K-K₀) (x t) - window (fun i => (K-K₀).comp ((A+B.comp K)^i)) w h t‖ ≤ e := by
    exact act'.trans (mul_le_mul_of_nonneg_right
      (G.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (by decide : 3 ≤ 5))
        (by norm_num))) (by positivity))
  have st_le : ‖x t - z t‖ ≤ e := by
    refine st.trans ?_
    calc
      _ ≤ γ * (γ * (2 * γ ^ 3 * (1-1/γ)^h)) := by gcongr
      _ = _ := by unfold e; ring
  have mv := move_system K₀ _ _ _ _ st_le act_le
  rw [sub_apply, add_sub_cancel] at mv
  refine ⟨mass.trans G, mv.trans ?_⟩
  calc
    _ ≤ (γ + γ) * e := mul_le_mul_of_nonneg_right (add_le_add hg hk₀) (by unfold e; positivity)
    _ = 4 * γ ^ 6 * (1-1/γ)^h := by unfold e; ring
    _ ≤ _ := geometric_cutoff hg (by positivity) he cut

end
end LeanOptimization.OnlineControl.Baseline
