module

public import LeanOptimization.OnlineControl.StableRegret
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# What the probe can identify

Hazan and Singh, *Introduction to Online Control*, Algorithm 5 and
Theorem 8.1, Lemmas 8.2, 8.4, 8.5.

A disturbance independent of each current action may still remember the
previous probe. For every positive sample size, a scalar example forces
both the lag-one moment and the fitted dynamics to err by at least one
on at least half the sign strings. This uses exact counting on the uniform
cube. It does not apply when the disturbances are fixed before probing.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Identification

open Finset

noncomputable section

/-- Uniform counting on this product is the law of n independent pairs
of independent fair bits. Coordinate i records actions 2i and 2i+1.
The unused last action has no effect on the recorded states. -/
abbrev Probes (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {n : ℕ}

/-- System A = 0, B = 1. A step overwrites the previous state. -/
def step (u w : ℝ) := u + w

theorem zero_gain (T : ℕ) : HasGain (fun _ => (0 : ℝ →+ ℝ)) T 1 := by
  apply gain_of_contraction (ρ := 0) le_rfl zero_le_one (by simp)
  intro _ _ _
  simp

/-- Perturbations are zero on even steps and copy the last action on odd steps. -/
def disturbance (ω : Probes n) (i : Fin n) : ℝ := sign (ω.1 i)

theorem disturbance_bounded (ω : Probes n) (i : Fin n) :
    |disturbance ω i| = 1 := by simp [disturbance, sign, apply_ite abs]

/-- At the odd step the current action and the perturbation are independent.
For any two scalar tests, the sum of products over all pairs factors into
the product of the separate sums. Divide by the product of the cube sizes
to obtain the expectation identity. -/
theorem independent_current (i : Fin n) (f g : ℝ → ℝ) :
    (∑ ω : Probes n, f (disturbance ω i) * g (sign (ω.2 i))) =
    (∑ e : Fin n → Bool, f (sign (e i))) * (∑ o : Fin n → Bool, g (sign (o i))) := by
  rw [Fintype.sum_prod_type, sum_mul_sum]
  rfl

/-- The lag-zero moment uses the state immediately after the even input. -/
def estimateB (ω : Probes n) : ℝ :=
  (∑ i, step (sign (ω.1 i)) 0 * sign (ω.1 i)) / n

/-- The lag-one moment uses the state immediately after the odd input. -/
def estimateAB (ω : Probes n) : ℝ :=
  (∑ i, step (sign (ω.2 i)) (disturbance ω i) * sign (ω.1 i)) / n

private theorem sign_mul (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

theorem estimateB_exact (hn : 0 < n) (ω : Probes n) : estimateB ω = 1 := by
  simp [estimateB, step, sign_mul, hn.ne']

/-- In this example least squares has a unique solution, exactly the lag-one moment. -/
theorem fit_iff (hn : 0 < n) (ω : Probes n) (a : ℝ) :
    (∀ d : ℝ, |estimateAB ω - a * estimateB ω| ≤ |estimateAB ω - d * estimateB ω|) ↔
    a = estimateAB ω := by
  simp only [estimateB_exact hn, mul_one]
  constructor
  · intro h
    have e := h (estimateAB ω)
    rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at e
    exact e.symm
  · rintro rfl d
    rw [sub_self, abs_zero]
    exact abs_nonneg _

/-- Flip every odd sign, keeping all the disturbances fixed. -/
def flipOdd (ω : Probes n) : Probes n := (ω.1, fun i => !(ω.2 i))

theorem flip_involutive : Function.Involutive (flipOdd (n := n)) := by
  intro ω
  simp [flipOdd]

private theorem paired_term (e o : Bool) :
    step (sign o) (sign e) * sign e + step (sign (!o)) (sign e) * sign e = 2 := by
  cases e <;> cases o <;> norm_num [step, sign]

theorem pair_sum (hn : 0 < n) (ω : Probes n) :
    estimateAB ω + estimateAB (flipOdd ω) = 2 := by
  unfold estimateAB
  rw [← add_div, ← sum_add_distrib]
  simp only [flipOdd, disturbance, paired_term, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')]
  ring

/-- Finite-sample contradiction to a current-action-only reading of 8.1–8.2.
At least half the samples have error at least one in the moment AB (true value 0).
By fit_iff exactly the same lower bound holds for the estimated A. -/
theorem half_fail (hn : 0 < n) :
    Fintype.card (Probes n) ≤ 2 * #{ω : Probes n | 1 ≤ |estimateAB ω - 0|} := by
  let p := fun ω : Probes n => 1 ≤ |estimateAB ω - 0|
  have hle : #{ω : Probes n | ¬p ω} ≤ #{ω : Probes n | p ω} := by
    apply card_le_card_of_injOn flipOdd _ flip_involutive.injective.injOn
    intro ω hω
    have bad := (mem_filter.mp hω).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [p, sub_zero, not_le] at bad ⊢
    exact le_trans (by linarith only [pair_sum hn ω, (le_abs_self _).trans bad.le])
      (le_abs_self _)
  have hcard := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at hcard
  change Fintype.card (Probes n) ≤ 2 * #{ω : Probes n | p ω}
  rw [← hcard, two_mul]
  exact Nat.add_le_add_left hle _

/-! ## Conditioning for the deterministic part of the estimate -/

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Lemma 8.4 with an explicit conditioning certificate. A right inverse R
with norm at most 1/σ certifies that right multiplication by A expands
operator norms by at least σ. The formulation allows rectangular matrices. -/
theorem linear_perturbation {A dA : E →L[ℝ] F} {X dX : F →L[ℝ] G}
    {B dB : E →L[ℝ] G} {σ : ℝ} (R : F →L[ℝ] E)
    (right : A.comp R = ContinuousLinearMap.id ℝ F) (cond : ‖R‖ ≤ 1 / σ)
    (small : ‖dA‖ < σ) (base : X.comp A = B)
    (pert : (X + dX).comp (A + dA) = B + dB) :
    ‖dX‖ ≤ (‖dB‖ + ‖dA‖ * ‖X‖) / (σ - ‖dA‖) := by
  have pos := lt_of_le_of_lt (norm_nonneg _) small
  have lower : ‖dX‖ * σ ≤ ‖dX.comp A‖ := by
    rw [← le_div_iff₀ pos]
    calc
      ‖dX‖ = ‖(dX.comp A).comp R‖ := by
        rw [ContinuousLinearMap.comp_assoc, right, ContinuousLinearMap.comp_id]
      _ ≤ ‖dX.comp A‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖dX.comp A‖ * (1 / σ) := mul_le_mul_of_nonneg_left cond (norm_nonneg _)
      _ = _ := by ring
  have ident : dX.comp A = dB - (X + dX).comp dA := by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, base, add_assoc] at pert
    exact eq_sub_of_add_eq (add_left_cancel pert)
  rw [ident] at lower
  have upper : ‖(X + dX).comp dA‖ ≤ (‖X‖ + ‖dX‖) * ‖dA‖ :=
    ((X + dX).opNorm_comp_le dA).trans
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
  rw [le_div_iff₀ (sub_pos.mpr small)]
  linarith only [lower, upper, norm_sub_le dB ((X + dX).comp dA)]

/-! ## From estimates to control

Write the learner's observed trajectory exactly as a trajectory under the
estimated dynamics with the *computed residual* as disturbance. Compare
a fixed disturbance-action policy on this sequence and on the true
sequence, running each policy on its own trajectory. -/

variable {T : ℕ} {γ ε M R L : ℝ}
variable {A Â : E →L[ℝ] E} {B B' : F →L[ℝ] E}

omit [NormedSpace ℝ E] in
/-- Small errors preserve zero-start gain. This argument works for
time-varying dynamics and does not require one-step contraction. -/
theorem estimated_gain {D D' : ℕ → E →+ E}
    (gain : HasGain D T γ) (hε : 0 ≤ ε)
    (err : ∀ t < T, ∀ s, ‖D' t s - D t s‖ ≤ ε * ‖s‖)
    (small : 2 * γ * ε ≤ 1) :
    HasGain D' T (2 * γ) := by
  intro n hn δ hδ y hy hstep
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have defect (t : ℕ) (ht : t < n) : ‖y (t+1) - D t (y t)‖ ≤ 2 * δ := by
      have prev := ih t ht (le_trans ht.le hn) (fun i hi => hstep i (lt_trans hi ht))
      have h := (err t (lt_of_lt_of_le ht hn) (y t)).trans
        (mul_le_mul_of_nonneg_left prev hε)
      have h' := norm_sub_le_norm_sub_add_norm_sub (y (t+1)) (D' t (y t)) (D t (y t))
      linarith only [h', hstep t ht, h, mul_le_mul_of_nonneg_right small hδ]
    have bound := gain n hn (2 * δ) (by positivity) y hy defect
    linarith only [bound]

/-- Noise reconstructed by the controller after observing the next state. -/
def residual (Â : E →L[ℝ] E) (B' : F →L[ℝ] E) (x : ℕ → E) (u : ℕ → F) (t : ℕ) :=
  x (t+1) - (Â (x t) + B' (u t))

theorem residual_exact (x : ℕ → E) (u : ℕ → F) (t : ℕ) :
    x (t+1) = Â (x t) + B' (u t) + residual Â B' x u t := by
  unfold residual
  abel

private theorem model_error (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) {s : E} {v : F} (h : ‖s‖ + ‖v‖ ≤ R) :
    ‖(Â - A) s + (B' - B) v‖ ≤ ε * R := by
  have he := (Â - A).le_of_opNorm_le hA s
  have hf := (B' - B).le_of_opNorm_le hB v
  refine (norm_add_le _ _).trans ((add_le_add he hf).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h hε

theorem residual_error (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) {x w : ℕ → E} {u : ℕ → F} {t : ℕ}
    (stepX : x (t+1) = A (x t) + B (u t) + w t) (h : ‖x t‖ + ‖u t‖ ≤ R) :
    ‖residual Â B' x u t - w t‖ ≤ ε * R := by
  have eq : residual Â B' x u t - w t = -((Â - A) (x t) + (B' - B) (u t)) := by
    rw [residual, stepX, sub_apply, sub_apply]
    abel
  rw [eq, norm_neg]
  exact model_error hA hB hε h

/-- A strictly causal disturbance-action policy. Here W t i is the
coefficient applied at time t to disturbance i. A finite memory controller
sets coefficients outside its window to zero. -/
def dac (W : ℕ → ℕ → E →L[ℝ] F) (z : ℕ → E) (t : ℕ) :=
  ∑ i ∈ range t, W t i (z i)

theorem dac_error {W : ℕ → ℕ → E →L[ℝ] F} {t : ℕ} {z z' : ℕ → E}
    (budget : (∑ i ∈ range t, ‖W t i‖) ≤ M) {δ : ℝ} (hδ : 0 ≤ δ)
    (noise : ∀ i < t, ‖z' i - z i‖ ≤ δ) :
    ‖dac W z' t - dac W z t‖ ≤ M * δ := by
  rw [dac, dac, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right budget hδ))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [← map_sub]
  exact (W t i).le_opNorm_of_le (noise i (mem_range.mp hi))

/-- Conditional form of Lemma 8.5 for stable systems with zero feedback
gain. Suppose the known-model regret bound holds for the estimated system
on the computed residuals against one fixed disturbance-action policy.
If both true trajectories have state norm plus action norm at most R,
the transfer costs at most a constant times εT. This is a deterministic
statement. The identification step must separately justify its accuracy. -/
theorem transfer_regret (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (small : 2 * γ * ε ≤ 1)
    {c : ℕ → E → F → ℝ} (lip : ∀ t < T, ∀ s s' v v',
      c t s' v' - c t s v ≤ L * (‖s' - s‖ + ‖v' - v‖))
    {x y y' w : ℕ → E} {u : ℕ → F} {W : ℕ → ℕ → E →L[ℝ] F}
    (budget : ∀ t < T, (∑ i ∈ range t, ‖W t i‖) ≤ M)
    (init : y' 0 = y 0)
    (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (comp : ∀ t < T, y (t+1) = A (y t) + B (dac W w t) + w t)
    (est : ∀ t < T, y' (t+1) = Â (y' t) + B' (dac W (residual Â B' x u) t) +
      residual Â B' x u t)
    (hx : ∀ t < T, ‖x t‖ + ‖u t‖ ≤ R)
    (hy : ∀ t < T, ‖y t‖ + ‖dac W w t‖ ≤ R)
    {P : ℝ} (known : (∑ t ∈ range T, (c t (x t) (u t) -
      c t (y' t) (dac W (residual Â B' x u) t))) ≤ P) :
    (∑ t ∈ range T, (c t (x t) (u t) - c t (y t) (dac W w t))) ≤
      P + T * (L * (2 * γ * (2 + ‖B'‖ * M) + M) * (ε * R)) := by
  let v := dac W w
  let z := residual Â B' x u
  let v' := dac W z
  have hz (t : ℕ) (ht : t < T) : ‖z t - w t‖ ≤ ε * R :=
    residual_error hA hB hε (actual t ht) (hx t ht)
  have hv (t : ℕ) (ht : t < T) : ‖v' t - v t‖ ≤ M * (ε * R) :=
    dac_error (budget t ht) (mul_nonneg hε hR) (fun i hi => hz i (lt_trans hi ht))
  have gain' : HasGain (fun _ => Â.toLinearMap.toAddMonoidHom) T (2 * γ) :=
    estimated_gain gain hε (fun _ _ s => (Â - A).le_of_opNorm_le hA s) small
  let δ := (2 + ‖B'‖ * M) * (ε * R)
  have err (t : ℕ) (ht : t < T) : ‖y' (t+1) - y (t+1) - Â (y' t - y t)‖ ≤ δ := by
    have eq : y' (t+1) - y (t+1) - Â (y' t - y t) =
        (Â - A) (y t) + (B' - B) (v t) + (B' (v' t - v t) + (z t - w t)) := by
      rw [est t ht, comp t ht, map_sub, sub_apply, sub_apply, map_sub]
      unfold v' z v
      abel
    rw [eq]
    have h1 := model_error hA hB hε (hy t ht)
    have h2 := (norm_add_le _ _).trans (add_le_add (B'.le_opNorm_of_le (hv t ht)) (hz t ht))
    refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans ?_
    unfold δ
    exact le_of_eq (by ring)
  have state (t : ℕ) (ht : t < T) : ‖y' t - y t‖ ≤ 2 * γ * δ :=
    gain' t ht.le δ (by unfold δ; positivity) (fun i => y' i - y i)
      (sub_eq_zero.mpr init) (fun i hi => err i (lt_trans hi ht))
  calc
    _ ≤ ∑ t ∈ range T, ((c t (x t) (u t) - c t (y' t) (v' t)) +
        L * (2 * γ * (2 + ‖B'‖ * M) + M) * (ε * R)) := by
      apply sum_le_sum
      intro t ht
      have h := mem_range.mp ht
      have a := (lip t h (y t) (y' t) (v t) (v' t)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (state t h) (hv t h)) hL)
      unfold δ v at a
      linarith only [a]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact add_le_add known le_rfl

end
end LeanOptimization.OnlineControl.Identification
