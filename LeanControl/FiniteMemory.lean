module

public import LeanOptimization.FirstOrder.Weighted
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-memory prediction and observer error

Hazan and Singh, *Introduction to Online Control*, Chapters 4, 6, 9, 10, 12 and 14.
A lag of one has coefficient C B. The time-zero input is the first input
of the recursion. If the book starts a sequence at one, shift the whole
sequence by one. A known zero input at time zero can also be inserted.

The filter acts on the actual sequence supplied by the learner. No
distributional or independence assumption on the features is used.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.FiniteMemory

open Finset

variable {S U Y : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The state reached after t transitions, including the homogeneous term. -/
theorem unroll (F : S →L[ℝ] S) (z x : ℕ → S)
    (step : ∀ t, x (t+1) = F (x t) + z t) (t : ℕ) :
    x t = (F ^ t) (x 0) + ∑ i ∈ range t, (F ^ i) (z (t-1-i)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [step t, ih, map_add, map_sum, sum_range_succ', pow_succ' F t,
      mul_apply_eq_comp, add_assoc]
    congr 1
    simp only [Nat.add_sub_cancel, pow_zero, one_apply_eq_self, tsub_zero]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ', mul_apply_eq_comp, show t - (i+1) = t-1-i by omega]

/-- The kernel indexed by lag minus one. -/
noncomputable def coeff (F : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y) (i : ℕ) :
    U →L[ℝ] Y :=
  C.comp ((F ^ i).comp B)

/-- Truncation to h lags. Before h observations, the missing history is zero. -/
noncomputable def window (W : ℕ → U →L[ℝ] Y) (u : ℕ → U) (h t : ℕ) : Y :=
  ∑ i ∈ range (min h t), W i (u (t-1-i))

/-- The output for zero initial state is exactly the full causal window. -/
theorem output_eq (F : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (u : ℕ → U) (x : ℕ → S) (start : x 0 = 0)
    (step : ∀ t, x (t+1) = F (x t) + B (u t)) (t : ℕ) :
    C (x t) = window (coeff F B C) u t t := by
  rw [unroll F (fun j => B (u j)) x step t, start, map_zero, zero_add, map_sum]
  simp only [window, min_self, coeff, ContinuousLinearMap.comp_apply]

/-- Exact response to two input streams, including past outputs. -/
theorem observer_output (F : S →L[ℝ] S) (B : U →L[ℝ] S) (L : Y →L[ℝ] S)
    (C : S →L[ℝ] Y) (u : ℕ → U) (y : ℕ → Y) (x : ℕ → S) (start : x 0 = 0)
    (step : ∀ t, x (t+1) = F (x t) + B (u t) + L (y t)) (t : ℕ) :
    C (x t) = window (coeff F B C) u t t + window (coeff F L C) y t t := by
  have eq (j : ℕ) : x (j+1) = F (x j) + (B (u j) + L (y j)) := by
    rw [step, add_assoc]
  rw [unroll F (fun i => B (u i) + L (y i)) x eq t, start, map_zero, zero_add, map_sum]
  simp only [map_add, sum_add_distrib, window, min_self, coeff, ContinuousLinearMap.comp_apply]

variable {ρ K D P M ε : ℝ} {t h T : ℕ}

/-- Geometric budget in a form that also works at ρ = 0. -/
theorem geometric (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (budget : ρ * K + 1 ≤ K)
    (n : ℕ) : ∑ i ∈ range n, ρ ^ i ≤ K := by
  induction n with
  | zero => simpa using hK
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ', pow_zero, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih hρ) le_rfl).trans budget

/-- The coefficient budget required for the truncated predictor class. -/
theorem coeff_budget {W : ℕ → U →L[ℝ] Y} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (budget : ρ * K + 1 ≤ K) (hD : 0 ≤ D) (bound : ∀ i, ‖W i‖ ≤ D * ρ ^ i)
    (n : ℕ) : ∑ i ∈ range n, ‖W i‖ ≤ D * K := by
  refine (sum_le_sum (s := range n) (fun i _ => bound i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric hρ hK budget n) hD

/-- Finite geometric truncation with no assumption on future inputs. -/
theorem window_error {W : ℕ → U →L[ℝ] Y} {u : ℕ → U}
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (budget : ρ * K + 1 ≤ K)
    (hD : 0 ≤ D) (hP : 0 ≤ P)
    (bound : ∀ i, ‖W i‖ ≤ D * ρ ^ i) (input : ∀ j < t, ‖u j‖ ≤ P) (h : ℕ) :
    ‖window W u t t - window W u h t‖ ≤ D * ρ ^ h * P * K := by
  unfold window
  rw [min_self]
  rcases le_total t h with hle | hle
  · rw [min_eq_right hle, sub_self, norm_zero]
    positivity
  rw [min_eq_left hle]
  have tail := sum_range_add (fun i => W i (u (t-1-i))) h (t-h)
  rw [Nat.add_sub_of_le hle] at tail
  rw [tail, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (t-h), (D * ρ ^ h * P) * ρ ^ i := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hu := input (t-1-(h+i)) (by omega)
      refine ((W (h+i)).le_opNorm _).trans ?_
      refine (mul_le_mul (bound (h+i)) hu (norm_nonneg _) (by positivity)).trans ?_
      rw [pow_add]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric hρ hK budget _) (by positivity)


/-- The book's exponential decay assumption gives the budget 2M. -/
theorem exp_budget (hM : 1 ≤ M) :
    Real.exp (-(1/M)) * (2*M) + 1 ≤ 2*M := by
  have mp : 0 < M := by linarith
  rw [Real.exp_neg, inv_mul_eq_div, ← le_sub_iff_add_le, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/M))
    (show 0 ≤ 2*M-1 by linarith))
  field_simp
  linarith

/-- Convert a geometric error to the required logarithmic window length. -/
theorem exp_cutoff {a : ℝ} (hm : 0 < M) (ha : 0 < a) (he : 0 < ε)
    (hh : M * Real.log (a/ε) ≤ (h : ℝ)) :
    a * Real.exp (-(1/M)) ^ h ≤ ε := by
  have hm' := (Real.log_le_iff_le_exp (div_pos ha he)).mp ((le_div_iff₀' hm).mpr hh)
  rw [← Real.exp_nat_mul, show (h : ℝ) * -(1/M) = -((h : ℝ)/M) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε]
  exact (div_le_iff₀ he).mp hm'

/-- Norm bound for the explicit coefficient maps. -/
theorem coeff_le {F : S →L[ℝ] S} {B : U →L[ℝ] S} {C : S →L[ℝ] Y}
    (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ M * Real.exp (-(i : ℝ)/M))
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (i : ℕ) :
    ‖coeff F B C i‖ ≤ M ^ 3 * Real.exp (-(1/M)) ^ i := by
  have hm := (norm_nonneg _).trans hB
  calc
    _ ≤ ‖C‖ * ‖(F ^ i).comp B‖ := C.opNorm_comp_le _
    _ ≤ ‖C‖ * (‖F ^ i‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left ((F ^ i).opNorm_comp_le _) (norm_nonneg _)
    _ ≤ M * (M * Real.exp (-(i : ℝ)/M) * M) := by
      gcongr
      exact decay i
    _ = _ := by
      rw [← Real.exp_nat_mul, show (i : ℝ) * -(1/M) = -(i : ℝ)/M by ring]
      ring

/-- One input stream has total coefficient norm at most 2M⁴. -/
theorem coeff_sum {F : S →L[ℝ] S} {B : U →L[ℝ] S} {C : S →L[ℝ] Y}
    (hM : 1 ≤ M) (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ M * Real.exp (-(i : ℝ)/M))
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (h : ℕ) :
    (∑ i ∈ range h, ‖coeff F B C i‖) ≤ 2*M^4 := by
  have mp : 0 < M := by linarith
  refine (coeff_budget (Real.exp_pos _).le (by positivity) (exp_budget hM)
    (by positivity) (coeff_le decay hB hC) h).trans ?_
  exact le_of_eq (by ring)

/-- One bounded stream contributes at most 2M⁵ exp(-h/M) of error. -/
theorem stream_error {F : S →L[ℝ] S} {B : U →L[ℝ] S} {C : S →L[ℝ] Y}
    (hM : 1 ≤ M) (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ M * Real.exp (-(i : ℝ)/M))
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) {u : ℕ → U}
    (input : ∀ j < t, ‖u j‖ ≤ M) (h : ℕ) :
    ‖window (coeff F B C) u t t - window (coeff F B C) u h t‖ ≤
      2*M^5 * Real.exp (-(1/M)) ^ h := by
  have mp : 0 < M := by linarith
  refine (window_error (Real.exp_pos _).le (by positivity) (exp_budget hM)
    (by positivity) mp.le (coeff_le decay hB hC) input h).trans ?_
  exact le_of_eq (by ring)

/-- Lemma 9.4, pointwise form. The same coefficients work at every round. -/
theorem open_loop {F : S →L[ℝ] S} {B : U →L[ℝ] S} {C : S →L[ℝ] Y}
    (hM : 1 ≤ M) (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ M * Real.exp (-(i : ℝ)/M))
    (size : ‖B‖ + ‖C‖ ≤ M) {u : ℕ → U} (input : ∀ j < t, ‖u j‖ ≤ M)
    {x : ℕ → S} (start : x 0 = 0) (step : ∀ j, x (j+1) = F (x j) + B (u j))
    (he : 0 < ε) (hh : M * Real.log (2*M^5/ε) ≤ (h : ℝ)) :
    ‖C (x t) - window (coeff F B C) u h t‖ ≤ ε := by
  have mp : 0 < M := by linarith
  rw [output_eq F B C u x start step t]
  exact (stream_error hM decay (show ‖B‖ ≤ M by linarith [norm_nonneg C])
    (show ‖C‖ ≤ M by linarith [norm_nonneg B]) input h).trans
      (exp_cutoff mp (by positivity) he hh)

/-- Lemma 10.6. The prediction is causal and the two blocks together
respect the prescribed coefficient budget. The theorem is deterministic. -/
theorem kalman {F : S →L[ℝ] S} {B : U →L[ℝ] S} {C : S →L[ℝ] Y} {L : Y →L[ℝ] S}
    (hM : 1 ≤ M) (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ M * Real.exp (-(i : ℝ)/M))
    (size : ‖B‖ + ‖L‖ + ‖C‖ ≤ M) {u : ℕ → U} {y : ℕ → Y}
    (input : ∀ j < t, ‖u j‖ ≤ M) (obs : ∀ j < t, ‖y j‖ ≤ M)
    {x : ℕ → S} (start : x 0 = 0)
    (step : ∀ j, x (j+1) = F (x j) + B (u j) + L (y j))
    (he : 0 < ε) (hh : M * Real.log (4*M^5/ε) ≤ (h : ℝ)) :
    ((∑ i ∈ range h, ‖coeff F B C i‖) + (∑ i ∈ range h, ‖coeff F L C i‖) ≤ 4*M^4) ∧
    ‖C (x t) - (window (coeff F B C) u h t + window (coeff F L C) y h t)‖ ≤ ε := by
  have mp : 0 < M := by linarith
  have hB : ‖B‖ ≤ M := by linarith [norm_nonneg L, norm_nonneg C]
  have hC : ‖C‖ ≤ M := by linarith [norm_nonneg B, norm_nonneg L]
  have hL : ‖L‖ ≤ M := by linarith [norm_nonneg B, norm_nonneg C]
  constructor
  · linarith only [coeff_sum hM decay hB hC h, coeff_sum hM decay hL hC h]
  rw [observer_output F B L C u y x start step t, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (stream_error hM decay hB hC input h)
    (stream_error hM decay hL hC obs h)).trans ?_
  exact le_trans (le_of_eq (by ring)) (exp_cutoff mp (by positivity) he hh)


variable {γ κ : ℝ}

/-- Lemma 4.6, with the unit initial state included in the geometric sum.
Here F is the closed-loop map A + BK. -/
theorem stable_of_decay {F : S →L[ℝ] S} {x w : ℕ → S} {δ : ℝ}
    (hκ : 0 ≤ κ) (hd : 0 < δ) (hd1 : δ ≤ 1) (size : κ/δ ≤ γ)
    (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ κ * (1-δ) ^ i)
    (init : ‖x 0‖ ≤ 1) (hw : ∀ i < t, ‖w i‖ ≤ 1)
    (step : ∀ j, x (j+1) = F (x j) + w j) : ‖x t‖ ≤ γ := by
  have hρ := sub_nonneg.mpr hd1
  have term (i : ℕ) (v : S) (hv : ‖v‖ ≤ 1) : ‖(F ^ i) v‖ ≤ κ * (1-δ) ^ i := by
    refine ((F ^ i).le_opNorm _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (decay i)
  have hb : (1-δ)*(1/δ) + 1 ≤ 1/δ := by
    field_simp
    exact le_of_eq (by ring)
  rw [unroll F w x step t]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add (term _ _ init)
    ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => term i (w (t-1-i))
      (hw _ (by have := mem_range.mp ‹i ∈ range t›; omega)))))) ?_
  rw [add_comm, ← sum_range_succ (fun i => κ * (1-δ)^i), ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geometric hρ (by positivity) hb _) hκ).trans
    (by simpa [div_eq_mul_inv] using size)

/-- Lemma 14.7 with the causal power corrected. In one-based lags
the coefficient at lag i is C A^(i-1) B. Both outputs may include
the same measurement noise. -/
theorem nature_output (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (u : ℕ → U) (x x₀ w : ℕ → S) (v : ℕ → Y)
    (start : x 0 = x₀ 0) (step : ∀ j, x (j+1) = A (x j) + B (u j) + w j)
    (base : ∀ j, x₀ (j+1) = A (x₀ j) + w j) (n : ℕ) :
    C (x₀ n) + v n = C (x n) + v n - window (coeff A B C) u n n := by
  have delta (j : ℕ) : x (j+1) - x₀ (j+1) = A (x j - x₀ j) + B (u j) := by
    rw [step, base, map_sub]
    abel
  have eq := output_eq A B C u (fun i => x i - x₀ i) (sub_eq_zero.mpr start) delta n
  rw [← eq, map_sub]
  abel

/-- The error of the noiseless observer evolves without a forcing term. -/
theorem observer_step (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (L : Y →L[ℝ] S) (u : ℕ → U) (x z : ℕ → S)
    (step : ∀ j, x (j+1) = A (x j) + B (u j))
    (obs : ∀ j, z (j+1) = A (z j) + B (u j) + L (C (x j) - C (z j)))
    (n : ℕ) : x (n+1) - z (n+1) = (A - L.comp C) (x n - z n) := by
  rw [step, obs, sub_apply, ContinuousLinearMap.comp_apply,
    map_sub A, map_sub C]
  abel

/-- Theorem 12.5 with a supplied change of coordinates. H and J are the
eigenbasis and inverse eigenbasis. The transformed dynamics must contract
by ρ (for a diagonal matrix this is the largest absolute diagonal entry). -/
theorem observer_decay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : S →L[ℝ] S) (H : V →L[ℝ] S) (J : S →L[ℝ] V)
    (left : ∀ v, H (J v) = v) (hρ : 0 ≤ ρ)
    (contract : ∀ v, ‖J (F v)‖ ≤ ρ * ‖J v‖)
    {e : ℕ → S} (step : ∀ n, e (n+1) = F (e n)) (n : ℕ) :
    ‖e n‖ ≤ ‖H‖ * ‖J‖ * ρ ^ n * ‖e 0‖ := by
  have transformed (t : ℕ) : ‖J (e t)‖ ≤ ρ ^ t * ‖J‖ * ‖e 0‖ := by
    induction t with
    | zero => simpa using J.le_opNorm (e 0)
    | succ t ih =>
      rw [step]
      refine ((contract (e t)).trans (mul_le_mul_of_nonneg_left ih hρ)).trans ?_
      rw [pow_succ']
      exact le_of_eq (by ring)
  calc
    ‖e n‖ = ‖H (J (e n))‖ := by rw [left]
    _ ≤ ‖H‖ * (ρ ^ n * ‖J‖ * ‖e 0‖) :=
      (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (transformed n) (norm_nonneg _))
    _ = _ := by ring

omit [NormedSpace ℝ S] in
/-- Corrected burn-in condition for Theorem 12.5. A transient κ belongs
inside the logarithm. No positive lower bound on the initial error is needed. -/
theorem burn_in {e : ℕ → S} (hκ : 0 ≤ κ) (hg : γ ≤ 1)
    (decay : ∀ j : ℕ, ‖e j‖ ≤ κ * (1-γ) ^ j * ‖e 0‖)
    (he : 0 < ε) (large : Real.log (κ * ‖e 0‖ / ε) ≤ γ * t) :
    ‖e t‖ ≤ ε := by
  have h : κ * ‖e 0‖ ≤ Real.exp (γ * t) * ε := by
    rcases (mul_nonneg hκ (norm_nonneg (e 0))).eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    exact (div_le_iff₀ he).mp ((Real.log_le_iff_le_exp (div_pos hp he)).mp large)
  have hpow : (1-γ)^t ≤ Real.exp (-(γ*t)) := by
    rw [show -(γ*(t : ℝ)) = (t : ℝ) * (-γ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hg)
      (by linarith only [Real.add_one_le_exp (-γ)]) _
  calc
    _ ≤ κ * (1-γ)^t * ‖e 0‖ := decay t
    _ ≤ κ * Real.exp (-(γ*t)) * ‖e 0‖ := by gcongr
    _ = κ * ‖e 0‖ / Real.exp (γ*t) := by rw [Real.exp_neg, div_eq_mul_inv]; ring
    _ ≤ ε := (div_le_iff₀' (Real.exp_pos _)).mpr h


/-- A disturbance-action controller with a sum-of-norms constraint. The
coefficient W i multiplies the disturbance at time t-1-i. -/
theorem window_bound {W : ℕ → S →L[ℝ] U} {w : ℕ → S}
    (mass : ∑ i ∈ range h, ‖W i‖ ≤ γ) (hw : ∀ j < t, ‖w j‖ ≤ 1) :
    ‖window W w h t‖ ≤ γ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (min h t), ‖W i‖ := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact ((W i).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hw _ (by omega)))
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
      (fun _ _ _ => norm_nonneg _)).trans mass

/-- Rescale unit initial-and-disturbance stability to an arbitrary
positive radius. F is the whole sequence of closed-loop state maps. -/
theorem scale_gain {F : ℕ → S →L[ℝ] S} {x : ℕ → S}
    (stable : ∀ z : ℕ → S, ‖z 0‖ ≤ 1 →
      (∀ j < t, ‖z (j+1) - F j (z j)‖ ≤ 1) → ‖z t‖ ≤ γ)
    (hp : 0 < P) (init : ‖x 0‖ ≤ P)
    (force : ∀ j < t, ‖x (j+1) - F j (x j)‖ ≤ P) : ‖x t‖ ≤ γ * P := by
  have scale (s : S) : ‖P⁻¹ • s‖ = ‖s‖ / P := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
  rw [← div_le_iff₀ hp, ← scale]
  refine stable (fun j => P⁻¹ • x j) ?_ ?_
  · rw [scale, div_le_iff₀ hp, one_mul]
    exact init
  intro j hj
  rw [map_smul, ← smul_sub, scale, div_le_iff₀ hp, one_mul]
  exact force j hj

/-- Lemma 6.6 with an explicit bound β on the input maps. The familiar
2γ² bound follows if β ≤ 1 and γ ≥ 1. Works also for time-varying maps.
As in Definition 6.5, the constant offset is taken to be zero. -/
theorem dac_stable {F : ℕ → S →L[ℝ] S} {B : ℕ → U →L[ℝ] S}
    {W : ℕ → S →L[ℝ] U} {x w : ℕ → S} {β : ℝ}
    (stable : ∀ z : ℕ → S, ‖z 0‖ ≤ 1 →
      (∀ j < t, ‖z (j+1) - F j (z j)‖ ≤ 1) → ‖z t‖ ≤ γ)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (bound : ∀ j < t, ‖B j‖ ≤ β)
    (mass : ∑ i ∈ range h, ‖W i‖ ≤ γ) (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (init : ‖x 0‖ ≤ 1)
    (step : ∀ j < t, x (j+1) = F j (x j) + B j (window W w h j) + w j) :
    ‖x t‖ ≤ γ * (β * γ + 1) ∧ (β ≤ 1 → 1 ≤ γ → ‖x t‖ ≤ 2 * γ ^ 2) := by
  have result : ‖x t‖ ≤ γ * (β * γ + 1) := by
    refine scale_gain stable (by positivity)
      (init.trans (le_add_of_nonneg_left (mul_nonneg hβ hγ))) ?_
    intro j hj
    rw [step j hj, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hw j hj))
    refine ((B j).le_opNorm _).trans ?_
    exact mul_le_mul (bound j hj)
      (window_bound mass (fun i hi => hw i (lt_trans hi hj))) (norm_nonneg _) hβ
  refine ⟨result, fun hb hg => result.trans ?_⟩
  have first := mul_le_of_le_one_left hγ hb
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add first hg) hγ]


/-- A baseline feedback can be folded into the state transition exactly. -/
theorem fold_feedback (A : S →L[ℝ] S) (B : U →L[ℝ] S) (K₀ : S →L[ℝ] U)
    (x : S) (u : U) :
    A x + B (K₀ x + u) = (A + B.comp K₀) x + B u := by
  rw [map_add, add_apply, ContinuousLinearMap.comp_apply, add_assoc]

/-- Lemma 6.8. Adding the same state feedback to both policies amplifies
the maximum state-action distance by at most 1 + ‖K₀‖. -/
theorem move_system (K₀ : S →L[ℝ] U) (x z : S) (u v : U)
    (hs : ‖x - z‖ ≤ ε) (ha : ‖u - v‖ ≤ ε) :
    max ‖x-z‖ ‖K₀ x + u - (K₀ z + v)‖ ≤ (1 + ‖K₀‖) * ε := by
  have he := (norm_nonneg _).trans hs
  rw [add_mul, one_mul]
  apply max_le (hs.trans (le_add_of_nonneg_right (by positivity)))
  rw [add_sub_add_comm, ← map_sub, add_comm ε]
  exact (norm_add_le _ _).trans
    (add_le_add ((K₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))) ha)


/-- Extend the unit disturbance gain to every radius, even zero.
The residual may depend on the entire trajectory prefix. -/
theorem homogeneous_gain (res : (ℕ → S) → ℕ → S)
    (hom : ∀ (x : ℕ → S) (a : ℝ) j, res (fun i => a • x i) j = a • res x j)
    (stable : ∀ y : ℕ → S, ‖y 0‖ ≤ 1 → (∀ j < t, ‖res y j‖ ≤ 1) → ‖y t‖ ≤ γ)
    (hg : 0 < γ) (r : ℝ) (hr : 0 ≤ r) (x : ℕ → S) (init : ‖x 0‖ ≤ r)
    (hw : ∀ j < t, ‖res x j‖ ≤ r) : ‖x t‖ ≤ γ * r := by
  by_contra! bad
  let p := (‖x t‖ + γ * r) / (2 * γ)
  have rp : r < p := (lt_div_iff₀ (by positivity : 0 < 2*γ)).mpr (by linarith)
  have hp := lt_of_le_of_lt hr rp
  have scale (v : S) : ‖p⁻¹ • v‖ = ‖v‖ / p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
  have unit (v : S) (hv : ‖v‖ ≤ r) : ‖p⁻¹ • v‖ ≤ 1 := by
    rw [scale, div_le_iff₀ hp, one_mul]
    exact hv.trans rp.le
  have result := stable (fun i => p⁻¹ • x i) (unit _ init)
    (fun j hj => by rw [hom]; exact unit _ (hw j hj))
  rw [scale, div_le_iff₀ hp] at result
  have eq : γ * p = (‖x t‖ + γ * r) / 2 := by unfold p; field_simp
  linarith

/-- A quantitative form of the approximation in Lemma 6.7. Work after
folding the fixed feedback into A. F is the target closed loop, and R
is the difference between its gain and the baseline gain. The coefficient
budget and the discarded tail require bounds on R and on the powers of F.
Only the baseline needs a disturbance gain γ. -/
theorem approximate_linear (F A : S →L[ℝ] S) (B : U →L[ℝ] S) (R : S →L[ℝ] U)
    (eq : F = A + B.comp R) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (budget : ρ * K + 1 ≤ K) (hk : 0 ≤ κ) (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ κ * ρ ^ i)
    {x z w : ℕ → S} (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (start : x 0 = 0) (step : ∀ j, x (j+1) = F (x j) + w j)
    (zero : z 0 = 0)
    (dac : ∀ j < t, z (j+1) = A (z j) + B (window (fun i => R.comp (F ^ i)) w h j) + w j)
    (hg : 0 < γ)
    (stable : ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < t, ‖y (j+1) - A (y j)‖ ≤ 1) → ‖y t‖ ≤ γ) :
    let G := ‖R‖ * κ * K
    let W := fun i : ℕ => R.comp (F ^ i)
    (∑ i ∈ range h, ‖W i‖) ≤ G ∧
    ‖R (x t) - window W w h t‖ ≤ G * ρ ^ h ∧
    ‖x t - z t‖ ≤ γ * (‖B‖ * (G * ρ ^ h)) := by
  let W := fun i : ℕ => R.comp (F ^ i)
  let G := ‖R‖ * κ * K
  have bound (i : ℕ) : ‖W i‖ ≤ ‖R‖ * κ * ρ ^ i := by
    refine (R.opNorm_comp_le (F ^ i)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay i) (norm_nonneg _)
  have approx (n : ℕ) (hn : n ≤ t) : ‖R (x n) - window W w h n‖ ≤ G * ρ ^ h := by
    have identity : R (x n) = window W w n n := by
      rw [unroll F w x step n, start, map_zero, zero_add, map_sum]
      simp only [window, min_self, W, ContinuousLinearMap.comp_apply]
    rw [identity]
    refine (window_error hρ hK budget (by positivity) zero_le_one bound
      (fun j hj => hw j (lt_of_lt_of_le hj hn)) h).trans ?_
    unfold G
    exact le_of_eq (by ring)
  refine ⟨coeff_budget hρ hK budget (by positivity) bound h, approx t le_rfl, ?_⟩
  have hp : 0 ≤ ‖B‖ * (G * ρ ^ h) := by unfold G; positivity
  refine homogeneous_gain (fun y j => y (j+1) - A (y j))
    (by intros; rw [map_smul, smul_sub]) stable hg _ hp
    (fun i => x i - z i) (by simpa [start, zero] using hp) ?_
  intro i hi
  have identity : x (i+1) - z (i+1) - A (x i - z i) =
      B (R (x i) - window W w h i) := by
    unfold W
    rw [step i, dac i hi, map_sub A, map_sub B, eq, add_apply, ContinuousLinearMap.comp_apply]
    abel
  simp only [identity]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (approx i hi.le) (norm_nonneg _))


/-- A geometric bound with all map norms explicit. -/
theorem coeff_geom {F : S →L[ℝ] S} (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ κ * ρ ^ i) (i : ℕ) :
    ‖coeff F B C i‖ ≤ ‖C‖ * κ * ‖B‖ * ρ ^ i := by
  calc
    _ ≤ ‖C‖ * ‖(F ^ i).comp B‖ := C.opNorm_comp_le _
    _ ≤ ‖C‖ * (‖F ^ i‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left ((F ^ i).opNorm_comp_le _) (norm_nonneg _)
    _ ≤ ‖C‖ * (κ * ρ ^ i * ‖B‖) := by
      gcongr
      exact decay i
    _ = _ := by ring

/-- The DRC associated to linear output feedback L. Its lag-zero coefficient
is L. Its lag-(i+1) coefficient is LC (A + BLC)^i BL. -/
noncomputable def drc (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (L : Y →L[ℝ] U) (y₀ : ℕ → Y) (h n : ℕ) : U :=
  L (y₀ n) + window (coeff (A + (B.comp L).comp C) (B.comp L) (L.comp C)) y₀ h n

/-- Lemma 14.8 for linear output feedback. Use the open-loop state gain
on the action discrepancy. This does not require moving a supremum past
a matrix sum, which could permit cancellation. The closed-loop power bound
and the open-loop gain are stated separately. -/
theorem approximate_drc (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (L : Y →L[ℝ] U) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (budget : ρ * K + 1 ≤ K)
    (hk : 0 ≤ κ) (hg : 0 < γ)
    (decay : ∀ i : ℕ, ‖(A + (B.comp L).comp C) ^ i‖ ≤ κ * ρ ^ i)
    (stable : ∀ n ≤ t, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - A (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    {x x₀ z w : ℕ → S} (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (init : ‖x₀ 0‖ ≤ 1) (base : ∀ j, x₀ (j+1) = A (x₀ j) + w j)
    (start : x 0 = x₀ 0)
    (step : ∀ j, x (j+1) = A (x j) + B (L (C (x j))) + w j)
    (zero : z 0 = x 0)
    (run : ∀ j < t, z (j+1) = A (z j) + B (drc A B C L (C ∘ x₀) h j) + w j) :
    let W := coeff (A + (B.comp L).comp C) (B.comp L) (L.comp C)
    let G := ‖L.comp C‖ * κ * ‖B.comp L‖ * K
    let err := G * ρ ^ h * (‖C‖ * γ)
    ‖L‖ + (∑ i ∈ range h, ‖W i‖) ≤ ‖L‖ + G ∧
    ‖L (C (x t)) - drc A B C L (C ∘ x₀) h t‖ ≤ err ∧
    ‖C (x t) - C (z t)‖ ≤ ‖C‖ * (γ * (‖B‖ * err)) := by
  let F := A + (B.comp L).comp C
  let W := coeff F (B.comp L) (L.comp C)
  let G := ‖L.comp C‖ * κ * ‖B.comp L‖ * K
  let err := G * ρ ^ h * (‖C‖ * γ)
  have delta (j : ℕ) :
      x (j+1) - x₀ (j+1) = F (x j - x₀ j) + (B.comp L) ((C ∘ x₀) j) := by
    simp only [step, base, F, add_apply, ContinuousLinearMap.comp_apply, map_sub,
      Function.comp_apply]
    abel
  have nature (j : ℕ) (hj : j ≤ t) : ‖(C ∘ x₀) j‖ ≤ ‖C‖ * γ := by
    refine (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine stable j hj x₀ init ?_
    intro i hi
    rw [base, add_sub_cancel_left]
    exact hw _ (lt_of_lt_of_le hi hj)
  have bound := coeff_geom (B.comp L) (L.comp C) decay
  have action (j : ℕ) (hj : j ≤ t) :
      ‖L (C (x j)) - drc A B C L (C ∘ x₀) h j‖ ≤ err := by
    have eq := output_eq F (B.comp L) (L.comp C) (C ∘ x₀) (fun i => x i - x₀ i)
      (sub_eq_zero.mpr start) delta j
    have id : L (C (x j)) - drc A B C L (C ∘ x₀) h j =
        window W (C ∘ x₀) j j - window W (C ∘ x₀) h j := by
      unfold W
      rw [← eq, ContinuousLinearMap.comp_apply, map_sub, map_sub,
        drc, Function.comp_apply, ← sub_sub]
    rw [id]
    refine (window_error hρ hK budget (by positivity) (by positivity) bound
      (fun i hi => nature i (le_trans hi.le hj)) h).trans ?_
    unfold err G
    exact le_of_eq (by ring)
  refine ⟨add_le_add le_rfl (coeff_budget hρ hK budget (by positivity) bound h),
    action t le_rfl, ?_⟩
  rw [← map_sub]
  refine (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have he : 0 ≤ err := (norm_nonneg _).trans (action t le_rfl)
  refine homogeneous_gain (fun y j => y (j+1) - A (y j))
    (by intros; rw [map_smul, smul_sub]) (stable t le_rfl) hg (‖B‖ * err)
    (by positivity) (fun i => x i - z i)
    (by simp [zero]; positivity) ?_
  intro i hi
  have id : x (i+1) - z (i+1) - A (x i - z i) =
      B (L (C (x i)) - drc A B C L (C ∘ x₀) h i) := by
    rw [step i, run i hi, map_sub A, map_sub B]
    abel
  rw [id]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (action i hi.le) (norm_nonneg _))


/-- A finite window is a bounded linear function of a bounded prefix. -/
theorem window_scaled {W : ℕ → Y →L[ℝ] U} {y : ℕ → Y}
    (mass : ∑ i ∈ range h, ‖W i‖ ≤ D) (hp : 0 ≤ P) (hy : ∀ i < t, ‖y i‖ ≤ P) :
    ‖window W y h t‖ ≤ D * P := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (min h t), ‖W i‖ * P := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact ((W i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hy _ (by omega)) (norm_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
          (fun _ _ _ => norm_nonneg _)).trans mass) hp

/-- Apply a finite-memory policy to a trajectory of the hidden state.
The lag-zero coefficient acts on the current observation, so h+1
coefficients cover lags zero through h. -/
noncomputable def gloc (W : ℕ → Y →L[ℝ] U) (C : S →L[ℝ] Y)
    (x : ℕ → S) (h n : ℕ) : U :=
  window W (C ∘ x) (h+1) (n+1)

/-- Subtraction of trajectories commutes with the observation controller. -/
theorem gloc_sub (W : ℕ → Y →L[ℝ] U) (C : S →L[ℝ] Y)
    (x z : ℕ → S) (h n : ℕ) :
    gloc W C (fun i => x i - z i) h n = gloc W C x h n - gloc W C z h n := by
  simp only [gloc, window, Function.comp_apply, map_sub, sum_sub_distrib]

/-- A controller with finite-memory feedback uses its *own* observations.
If its one-step truncation error under states of size 2γ is at most ε,
and ‖B‖ ε ≤ 1, then it remains stable. The gain hypothesis is imposed on
the full-history controller only, with arbitrary additive disturbances. -/
theorem feedback_error (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (W : ℕ → Y →L[ℝ] U)
    (hγ : 0 ≤ γ) (he : 0 ≤ ε) (small : ‖B‖ * ε ≤ 1)
    (gain : ∀ n ≤ t, ∀ r : ℝ, 0 ≤ r → ∀ y : ℕ → S, ‖y 0‖ ≤ r →
      (∀ j < n, ‖y (j+1) - (A (y j) + B (gloc W C y j j))‖ ≤ r) → ‖y n‖ ≤ γ * r)
    (tail : ∀ n ≤ t, ∀ y : ℕ → S, (∀ i ≤ n, ‖y i‖ ≤ 2 * γ) →
      ‖gloc W C y n n - gloc W C y h n‖ ≤ ε)
    {x z w : ℕ → S} (hw : ∀ j < t, ‖w j‖ ≤ 1) (init : ‖x 0‖ ≤ 1)
    (step : ∀ j < t, x (j+1) = A (x j) + B (gloc W C x j j) + w j)
    (zero : z 0 = x 0)
    (run : ∀ j < t, z (j+1) = A (z j) + B (gloc W C z h j) + w j) :
    ∀ n ≤ t, ‖z n‖ ≤ 2 * γ ∧ ‖x n - z n‖ ≤ γ * (‖B‖ * ε) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have exactBound : ‖x n‖ ≤ γ := by
      rw [← mul_one γ]
      refine gain n hn 1 zero_le_one x init ?_
      intro j hj
      rw [step j (lt_of_lt_of_le hj hn), add_sub_cancel_left]
      exact hw j (lt_of_lt_of_le hj hn)
    have diff : ‖x n - z n‖ ≤ γ * (‖B‖ * ε) := by
      refine gain n hn (‖B‖ * ε) (by positivity) (fun i => x i - z i)
        (by simp [zero]; positivity) ?_
      intro j hj
      have jt := lt_of_lt_of_le hj hn
      have id : x (j+1) - z (j+1) - (A (x j - z j) +
          B (gloc W C (fun i => x i - z i) j j)) =
          B (gloc W C z j j - gloc W C z h j) := by
        rw [step j jt, run j jt, map_sub A, gloc_sub, map_sub B, map_sub B]
        abel
      rw [id]
      refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact tail j jt.le z (fun i hi => (ih i (lt_of_le_of_lt hi hj) (by omega)).1)
    refine ⟨?_, diff⟩
    calc
      ‖z n‖ = ‖x n - (x n - z n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x n‖ + ‖x n - z n‖ := norm_sub_le _ _
      _ ≤ γ + γ := add_le_add exactBound (diff.trans (mul_le_of_le_one_right hγ small))
      _ = _ := by ring


/-- Lemma 14.5, with an explicit accuracy condition and constants.
The dynamic controller starts with zero memory and incorporates the
current observation before acting. The full feedback gain is stated for
the equivalent unrolled policy with unit initial state and disturbances. -/
theorem approximate_gloc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (F : V →L[ℝ] V) (I : Y →L[ℝ] V) (O : V →L[ℝ] U)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hg : 1 ≤ γ)
    (size : κ / δ ≤ γ) (params : ‖I‖ + ‖O‖ ≤ κ)
    (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ κ * (1-δ) ^ i)
    (he : 0 ≤ ε) (small : ‖B‖ * ε ≤ 1)
    (cut : γ ^ 3 * (1-δ) ^ (h+1) * (‖C‖ * (2*γ)) ≤ ε)
    (stable : ∀ n ≤ t, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - (A (y j) + B (gloc (coeff F I O) C y j j))‖ ≤ 1) →
        ‖y n‖ ≤ γ)
    {x z w : ℕ → S} {s : ℕ → V}
    (hw : ∀ j < t, ‖w j‖ ≤ 1) (init : ‖x 0‖ ≤ 1)
    (mem : s 0 = 0) (update : ∀ j, s (j+1) = F (s j) + I (C (x j)))
    (step : ∀ j < t, x (j+1) = A (x j) + B (O (s (j+1))) + w j)
    (zero : z 0 = x 0)
    (run : ∀ j < t, z (j+1) = A (z j) + B (gloc (coeff F I O) C z h j) + w j) :
    let W := coeff F I O
    let err := ‖C‖ * (γ * (‖B‖ * ε))
    (∑ i ∈ range (h+1), ‖W i‖) ≤ γ ^ 3 ∧
    ‖z t‖ ≤ 2 * γ ^ 3 ∧ ‖C (x t) - C (z t)‖ ≤ err ∧
    ‖O (s (t+1)) - gloc W C z h t‖ ≤ γ ^ 3 * err + ε := by
  let W := coeff F I O
  let D := ‖O‖ * κ * ‖I‖
  have hk : 0 ≤ κ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans params
  have hγ : 0 ≤ γ := zero_le_one.trans hg
  have hρ := sub_nonneg.mpr hd1
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 ≤ 1/δ := by positivity
  have budget : (1-δ)*(1/δ) + 1 ≤ 1/δ := by
    field_simp
    exact le_of_eq (by ring)
  have massBound : D * (1/δ) ≤ γ ^ 3 := by
    have k : κ ≤ γ := ((div_le_iff₀ hd).mp size).trans
      (mul_le_of_le_one_right hγ hd1)
    have hi : ‖I‖ ≤ γ := (le_add_of_nonneg_right (norm_nonneg O)).trans (params.trans k)
    have ho : ‖O‖ ≤ γ := (le_add_of_nonneg_left (norm_nonneg I)).trans (params.trans k)
    calc
      _ = ‖O‖ * (κ/δ) * ‖I‖ := by unfold D; ring
      _ ≤ γ * γ * γ := by gcongr
      _ = _ := by ring
  have bound := coeff_geom I O decay
  have mass (n : ℕ) : (∑ i ∈ range (n+1), ‖W i‖) ≤ γ ^ 3 :=
    (coeff_budget hρ hK budget hD bound (n+1)).trans massBound
  have tail (n : ℕ) (_hn : n ≤ t) (y : ℕ → S) (hy : ∀ i ≤ n, ‖y i‖ ≤ 2 * γ) :
      ‖gloc W C y n n - gloc W C y h n‖ ≤ ε := by
    have hp : 0 ≤ ‖C‖ * (2*γ) := by positivity
    have input (i : ℕ) (hi : i < n+1) : ‖(C ∘ y) i‖ ≤ ‖C‖ * (2*γ) :=
      (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hy _ (by omega)) (norm_nonneg _))
    refine (window_error hρ hK budget hD hp bound input (h+1)).trans ?_
    calc
      _ = D * (1/δ) * (1-δ) ^ (h+1) * (‖C‖ * (2*γ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right massBound (by positivity)) hp).trans cut
  have eq (n : ℕ) : O (s (n+1)) = gloc W C x n n :=
    output_eq F I O (C ∘ x) s mem update (n+1)
  have full (j : ℕ) (hj : j < t) : x (j+1) = A (x j) + B (gloc W C x j j) + w j := by
    rw [step j hj, eq]
  have gain (n : ℕ) (hn : n ≤ t) := homogeneous_gain
    (fun y j => y (j+1) - (A (y j) + B (gloc W C y j j)))
    (by
      intro y a j
      simp only [gloc, window, Function.comp_apply, map_smul, smul_sub,
        smul_add, ← smul_sum])
    (stable n hn) (zero_lt_one.trans_le hg)
  have compare := feedback_error A B C W hγ he small gain tail hw init full zero run
  have obs (j : ℕ) (hj : j ≤ t) : ‖C (x j - z j)‖ ≤ ‖C‖ * (γ * (‖B‖ * ε)) :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (compare j hj).2 (norm_nonneg _))
  refine ⟨mass h, (compare t le_rfl).1.trans ?_, by rw [← map_sub]; exact obs _ le_rfl, ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_self_pow₀ hg (by decide)) (by norm_num)
  rw [eq, ← sub_add_sub_cancel _ (gloc W C z t t), ← gloc_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ (tail t le_rfl z
    (fun i hi => (compare i hi).1)))
  exact window_scaled (mass t) (by positivity) (fun i hi => obs i (by omega))


/-- Exercise 4.5(b). Unit initial-state and disturbance stability at every
prefix gives geometric decay, including the case γ = 1. Force each step
by a unit vector in the direction of the predicted state (zero if it
vanishes). The resulting trajectory lies on the same rays as F^j x.
The estimate gives κ/δ = γ², without assuming the stronger ratio γ. -/
theorem decay_of_stability (F : S →L[ℝ] S) (hg : 1 ≤ γ)
    (stable : ∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - F (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (t : ℕ) : ‖F ^ t‖ ≤ γ * (1-1/γ) ^ t := by
  have gpos : 0 < γ := by linarith
  have hρ : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ gpos).mpr (by simpa))
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro x hx
  let y : ℕ → S := Nat.rec x (fun _ v => F v + ‖F v‖⁻¹ • F v)
  have step (j : ℕ) : y (j+1) = F (y j) + ‖F (y j)‖⁻¹ • F (y j) := rfl
  have bounded (n : ℕ) : ‖y n‖ ≤ γ := by
    refine stable n y hx.le ?_
    intro j _
    rw [step, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    rcases (norm_nonneg (F (y j))).eq_or_lt with he | hp
    · rw [← he]; simp
    rw [inv_mul_cancel₀ hp.ne']
  have radial (j : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1-1/γ ∧ F (y j) = a • y (j+1) := by
    by_cases hz : F (y j) = 0
    · exact ⟨0, le_rfl, hρ, by rw [zero_smul, hz]⟩
    have pos := norm_pos_iff.mpr hz
    have eq : y (j+1) = (1 + ‖F (y j)‖⁻¹ : ℝ) • F (y j) := by
      rw [step, add_smul, one_smul]
    have size : ‖F (y j)‖ + 1 ≤ γ := by
      have b := bounded (j+1)
      rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul,
        one_mul, inv_mul_cancel₀ pos.ne'] at b
      exact b
    refine ⟨‖F (y j)‖ / (‖F (y j)‖ + 1), by positivity, ?_, ?_⟩
    · field_simp
      nlinarith only [size]
    rw [eq, smul_smul, show ‖F (y j)‖ / (‖F (y j)‖ + 1) *
        (1 + ‖F (y j)‖⁻¹) = 1 by field_simp, one_smul]
  have rays (n : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ (1-1/γ)^n ∧ (F ^ n) x = a • y n := by
    induction n with
    | zero => exact ⟨1, zero_le_one, by simp, by rw [pow_zero, one_apply_eq_self, one_smul]; rfl⟩
    | succ n ih =>
      obtain ⟨a, ha, ba, eq⟩ := ih
      obtain ⟨b, hb, bb, eb⟩ := radial n
      refine ⟨a*b, mul_nonneg ha hb, ?_, ?_⟩
      · rw [pow_succ]
        exact mul_le_mul ba bb hb (by positivity)
      rw [pow_succ', mul_apply_eq_comp, eq, map_smul, eb, smul_smul]
  obtain ⟨a, ha, ba, eq⟩ := rays t
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_comm γ]
  exact mul_le_mul ba (bounded t) (norm_nonneg _) (by positivity)


/-- A square-zero map of norm one has unit-input gain at most two,
but no geometric envelope with κ/δ ≤ 2. Thus the stronger ratio used
in some approximation arguments cannot be inferred from Exercise 4.5. -/
theorem nilpotent_ratio (F : S →L[ℝ] S) (norm : ‖F‖ = 1)
    (nil : ∀ v, F (F v) = 0) :
    (∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - F (y j)‖ ≤ 1) → ‖y n‖ ≤ 2) ∧
    ¬ ∃ k d : ℝ, 0 < d ∧ d ≤ 1 ∧ k/d ≤ 2 ∧
      ∀ i : ℕ, ‖F ^ i‖ ≤ k * (1-d) ^ i := by
  constructor
  · intro n y hy hw
    cases n with
    | zero => exact hy.trans (by norm_num)
    | succ n =>
      have small (v : S) (hv : ‖v‖ ≤ 1) : ‖F v‖ ≤ 1 :=
        (F.unit_le_opNorm v hv).trans norm.le
      have b : ‖F (y n)‖ ≤ 1 := by
        cases n with
        | zero => exact small _ hy
        | succ n =>
          have step := small _ (hw n (by omega))
          rwa [map_sub, nil, sub_zero] at step
      have result := (norm_add_le _ _).trans (add_le_add (hw n (by omega)) b)
      rw [sub_add_cancel] at result
      exact result.trans (by norm_num)
  rintro ⟨k, d, hd, hd1, size, decay⟩
  have bad := (decay 1).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp size) (pow_nonneg (sub_nonneg.mpr hd1) _))
  rw [pow_one, pow_one, norm] at bad
  nlinarith only [bad, sq_nonneg (2*d-1)]

/-- A concrete witness for the obstruction. The same two-coordinate
shift also has norm one in the Euclidean norm. -/
theorem shift_witness :
    ∃ F : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), ‖F‖ = 1 ∧ ∀ v, F (F v) = 0 := by
  let F : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => (v.2, 0)
      map_add' := by intro x y; simp
      map_smul' := by intro r x; simp
      cont := continuous_snd.prodMk continuous_const }
  have applyF (v : ℝ × ℝ) : F v = (v.2, 0) := rfl
  refine ⟨F, le_antisymm ?_ ?_, fun _ => rfl⟩
  · refine F.opNorm_le_bound zero_le_one ?_
    intro x
    rw [applyF, Prod.norm_def, Prod.norm_def, norm_zero, one_mul,
      max_eq_left (norm_nonneg _)]
    exact le_max_right _ _
  have b := F.le_opNorm (0,1)
  simpa [applyF, Prod.norm_def] using b


/-- The logarithmic cutoff for a geometric bound of size D. -/
theorem geometric_cutoff (hm : 1 ≤ M) (hd : 0 < D) (he : 0 < ε)
    (hh : M * Real.log (D/ε) ≤ (h : ℝ)) :
    D * (1-1/M) ^ h ≤ ε := by
  have mp : 0 < M := zero_lt_one.trans_le hm
  have hρ : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_iff₀ mp).mpr (by simpa))
  have hbound : 1-1/M ≤ Real.exp (-(1/M)) := by
    linarith only [Real.add_one_le_exp (-(1/M))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hbound _) hd.le).trans
    (exp_cutoff mp hd he hh)

/-- An explicit horizon and coefficient budget for Lemma 14.8.
Here both the uncontrolled and feedback systems have unit-input state
gain γ. The map norms are bounded by γ. No hypothesis on powers of
the closed-loop map is needed. -/
theorem drc_horizon (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (L : Y →L[ℝ] U) (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ) (hc : ‖C‖ ≤ γ) (hl : ‖L‖ ≤ γ)
    (stable : ∀ n ≤ t, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - A (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (closed : ∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - (A + (B.comp L).comp C) (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    {x x₀ z w : ℕ → S} (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (init : ‖x₀ 0‖ ≤ 1) (base : ∀ j, x₀ (j+1) = A (x₀ j) + w j)
    (start : x 0 = x₀ 0)
    (step : ∀ j, x (j+1) = A (x j) + B (L (C (x j))) + w j)
    (zero : z 0 = x 0)
    (run : ∀ j < t, z (j+1) = A (z j) + B (drc A B C L (C ∘ x₀) h j) + w j)
    (he : 0 < ε) (cut : γ * Real.log (γ ^ 11 / ε) ≤ (h : ℝ)) :
    let W := coeff (A + (B.comp L).comp C) (B.comp L) (L.comp C)
    ‖L‖ + (∑ i ∈ range h, ‖W i‖) ≤ 2 * γ ^ 6 ∧
    ‖L (C (x t)) - drc A B C L (C ∘ x₀) h t‖ ≤ ε ∧
    ‖C (x t) - C (z t)‖ ≤ ε := by
  have hp := zero_lt_one.trans_le hg
  have hρ : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
  have budget : (1-1/γ) * γ + 1 ≤ γ := by field_simp; linarith
  obtain ⟨mass, act, obs⟩ := approximate_drc A B C L hρ hp.le budget hp.le hp
    (decay_of_stability _ hg closed) stable hw init base start step zero run
  have G : ‖L.comp C‖ * γ * ‖B.comp L‖ * γ ≤ γ ^ 6 := by
    have lc := (L.opNorm_comp_le C).trans (mul_le_mul hl hc (norm_nonneg _) hp.le)
    have bl := (B.opNorm_comp_le L).trans (mul_le_mul hb hl (norm_nonneg _) hp.le)
    calc
      _ ≤ γ * γ * γ * (γ * γ) * γ := by gcongr
      _ = _ := by ring
  have err : ‖L.comp C‖ * γ * ‖B.comp L‖ * γ * (1-1/γ)^h * (‖C‖ * γ) ≤
      γ ^ 8 * (1-1/γ)^h := by
    calc
      _ ≤ γ ^ 6 * (1-1/γ)^h * (γ * γ) := by gcongr
      _ = _ := by ring
  have last := geometric_cutoff hg (by positivity) he cut
  refine ⟨mass.trans ?_, act.trans (err.trans ?_), obs.trans ?_⟩
  · rw [two_mul]
    exact add_le_add (hl.trans (le_self_pow₀ hg (by decide))) G
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by decide : 8 ≤ 11))
      (by positivity)).trans last
  calc
    _ ≤ γ * (γ * (γ * (γ ^ 8 * (1-1/γ)^h))) := by gcongr
    _ = γ ^ 11 * (1-1/γ)^h := by ring
    _ ≤ _ := last


/-- Explicit choices for the tolerance in `approximate_gloc`. Under
the normalization ‖B‖, ‖C‖ ≤ γ, the two required inequalities hold
and both resulting errors are at most ε. -/
theorem gloc_tolerance (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    {δ : ℝ} (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ) (hc : ‖C‖ ≤ γ)
    (hk : 1 ≤ κ) (hd : 0 < δ) (hd1 : δ ≤ 1) (size : κ / δ ≤ γ)
    (he : 0 < ε) (he1 : ε ≤ 1)
    (cut : γ * Real.log (4 * γ ^ 11 / ε) ≤ ((h+1 : ℕ) : ℝ)) :
    let η := ε / (2 * γ ^ 6)
    let E := ‖C‖ * (γ * (‖B‖ * η))
    0 ≤ η ∧ ‖B‖ * η ≤ 1 ∧ γ ^ 3 * (1-δ) ^ (h+1) * (‖C‖ * (2*γ)) ≤ η ∧
    E ≤ ε ∧ γ ^ 3 * E + η ≤ ε := by
  let η := ε / (2 * γ ^ 6)
  have hp : 0 < γ := zero_lt_one.trans_le hg
  have hη : 0 ≤ η := by unfold η; positivity
  have eq : γ ^ 6 * η = ε / 2 := by unfold η; field_simp
  have small : ‖B‖ * η ≤ 1 := by
    have step := mul_le_mul_of_nonneg_right (hb.trans (le_self_pow₀ hg
      (by decide : 6 ≠ 0))) hη
    linarith only [step, eq, he1]
  have bound : ‖C‖ * (γ * (‖B‖ * η)) ≤ γ ^ 3 * η := by
    calc
      _ ≤ γ * (γ * (γ * η)) := by gcongr
      _ = _ := by ring
  refine ⟨hη, small, ?_, bound.trans ?_, ?_⟩
  · have d : 1/γ ≤ δ := (div_le_iff₀ hp).mpr
      (by rw [mul_comm]; exact hk.trans ((div_le_iff₀ hd).mp size))
    have hρ : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
    have power := pow_le_pow_left₀ (sub_nonneg.mpr hd1)
      (sub_le_sub_left d 1) (h+1)
    rw [le_div_iff₀ (by positivity : 0 < 2 * γ ^ 6)]
    calc
      _ ≤ γ ^ 3 * (1-1/γ) ^ (h+1) * (γ * (2*γ)) * (2 * γ ^ 6) := by gcongr
      _ = 4 * γ ^ 11 * (1-1/γ) ^ (h+1) := by ring
      _ ≤ _ := geometric_cutoff hg (by positivity) he cut
  · have step := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by decide : 3 ≤ 6)) hη
    linarith only [step, eq, he]
  · have first := mul_le_mul_of_nonneg_left bound (pow_nonneg hp.le 3)
    have second := mul_le_mul_of_nonneg_right (one_le_pow₀ hg (n := 6)) hη
    linarith only [first, second, eq]

omit [NormedSpace ℝ Y] [NormedSpace ℝ U] in
/-- The policy-approximation criterion in Definition 6.2 for costs that
are L-Lipschitz in the maximum of the two component norms. The supplied
first component can be the state or the observation. -/
theorem cost_sum {y z : ℕ → Y} {u v : ℕ → U} {L : ℝ}
    (cost : ℕ → Y → U → ℝ) (hl : 0 ≤ L)
    (lip : ∀ j < T, ∀ a b p q, |cost j a p - cost j b q| ≤ L * max ‖a-b‖ ‖p-q‖)
    (pair : ∀ j < T, ‖y j - z j‖ ≤ ε ∧ ‖u j - v j‖ ≤ ε) :
    (∑ j ∈ range T, |cost j (y j) (u j) - cost j (z j) (v j)|) ≤ T * (L * ε) := by
  calc
    _ ≤ ∑ _j ∈ range T, L * ε := by
      apply sum_le_sum
      intro j hj
      have lt := mem_range.mp hj
      exact (lip j lt _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (max_le (pair j lt).1 (pair j lt).2) hl)
    _ = _ := by simp


/-- Fixed-baseline version of Lemma 6.7 from unit stability alone.
The coefficient budget here is γ³. Reducing it to γ² by the same
argument would need a stronger power-sum estimate. -/
theorem dac_horizon (F A : S →L[ℝ] S) (B : U →L[ℝ] S) (R : S →L[ℝ] U)
    (eq : F = A + B.comp R) (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ) (hr : ‖R‖ ≤ γ)
    (closed : ∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - F (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (stable : ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < t, ‖y (j+1) - A (y j)‖ ≤ 1) → ‖y t‖ ≤ γ)
    {x z w : ℕ → S} (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (start : x 0 = 0) (step : ∀ j, x (j+1) = F (x j) + w j)
    (zero : z 0 = 0)
    (dac : ∀ j < t, z (j+1) = A (z j) + B (window (fun i => R.comp (F ^ i)) w h j) + w j)
    (he : 0 < ε) (cut : γ * Real.log (γ ^ 5 / ε) ≤ (h : ℝ)) :
    let W := fun i : ℕ => R.comp (F ^ i)
    (∑ i ∈ range h, ‖W i‖) ≤ γ ^ 3 ∧
    ‖R (x t) - window W w h t‖ ≤ ε ∧ ‖x t - z t‖ ≤ ε := by
  have hp := zero_lt_one.trans_le hg
  have hρ : 0 ≤ 1-1/γ := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
  have budget : (1-1/γ) * γ + 1 ≤ γ := by field_simp; linarith
  obtain ⟨mass, act, state⟩ := approximate_linear F A B R eq hρ hp.le budget hp.le
    (decay_of_stability _ hg closed) hw start step zero dac hp stable
  have G : ‖R‖ * γ * γ ≤ γ ^ 3 := by
    calc
      _ ≤ γ * γ * γ := by gcongr
      _ = _ := by ring
  have last := geometric_cutoff hg (by positivity) he cut
  refine ⟨mass.trans G, act.trans ?_, state.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right (G.trans (pow_le_pow_right₀ hg (by decide : 3 ≤ 5)))
      (by positivity)).trans last
  calc
    _ ≤ γ * (γ * (γ ^ 3 * (1-1/γ)^h)) := by gcongr
    _ = γ ^ 5 * (1-1/γ)^h := by ring
    _ ≤ _ := last

end LeanOptimization.OnlineControl.FiniteMemory
