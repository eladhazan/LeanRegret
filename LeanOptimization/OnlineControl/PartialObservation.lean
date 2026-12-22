module

public import LeanOptimization.OnlineControl.FiniteMemory

/-!
# Partial observation and time-varying response

The unit gain for the controller's memory, transfer of the lifted error
bounds to the original plant, and the exercises on noise and time variation.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.PartialObservation

open Finset
variable {S U Y V : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The decay assumed for the dynamic comparator implies exactly the
bounded forcing estimate required for its free memory in the direct lift. -/
theorem internal_gain {F : V →L[ℝ] V} {κ δ γ : ℝ}
    (hk : 1 ≤ κ) (hd : 0 < δ) (hd1 : δ ≤ 1) (size : κ/δ ≤ γ)
    (decay : ∀ i : ℕ, ‖F ^ i‖ ≤ κ * (1-δ) ^ i) :
    ‖F‖ ≤ γ ∧ ∀ (n : ℕ) (r : ℕ → V), ‖r 0‖ ≤ 1 →
      (∀ j < n, ‖r (j+1) - F (r j)‖ ≤ 1) → ‖r n‖ ≤ γ := by
  have hk0 : 0 ≤ κ := zero_le_one.trans hk
  have g : 0 ≤ γ := (div_nonneg hk0 hd.le).trans size
  constructor
  · have bound := decay 1
    rw [pow_one, pow_one] at bound
    exact bound.trans ((mul_le_of_le_one_right hk0 (by linarith only [hd])).trans
      (((div_le_iff₀ hd).mp size).trans (mul_le_of_le_one_right g hd1)))
  intro n r h0 step
  refine FiniteMemory.stable_of_decay (w := fun j => r (j+1) - F (r j))
    hk0 hd hd1 size decay h0 step ?_
  intro j
  abel

omit [NormedSpace ℝ Y] in
/-- Request accuracy ε/γ for the lifted output and lifted action.
The first output block is the physical observation. The physical control
is obtained by applying the controller readout to the lifted action. -/
theorem transfer {γ ε : ℝ} (hg : 1 ≤ γ) (he : 0 < ε)
    (O : V →L[ℝ] U) (ho : ‖O‖ ≤ γ)
    (y z : Y × V) (a b : V)
    (obs : ‖y - z‖ ≤ ε / γ) (act : ‖a - b‖ ≤ ε / γ) :
    ‖y.1 - z.1‖ ≤ ε ∧ ‖O a - O b‖ ≤ ε := by
  have hp := zero_lt_one.trans_le hg
  rw [Prod.norm_def] at obs
  constructor
  · exact (max_le_iff.mp obs).1.trans (div_le_self he.le hg)
  rw [← map_sub]
  exact (O.le_opNorm _).trans ((mul_le_mul ho act (norm_nonneg _) hp.le).trans_eq
    (by field_simp))

/-- Exercise 14.2. Put the current pair of noises into the state. The
innovation at a transition is just the next intact pair embedded linearly.
No splitting across two different times is needed. -/
theorem augment_noise (A : ℕ → S →L[ℝ] S) (B : ℕ → U →L[ℝ] S)
    (C : ℕ → S →L[ℝ] Y) (u : ℕ → U) (x w : ℕ → S) (v : ℕ → Y)
    (step : ∀ j, x (j+1) = A j (x j) + B j (u j) + w j) (t : ℕ) :
    let z := fun j => (x j, w j, v j)
    let F := fun (j : ℕ) (p : S × S × Y) => (A j p.1 + p.2.1, (0:S), (0:Y))
    let H := fun (j : ℕ) (p : S × S × Y) => C j p.1 + p.2.2
    z (t+1) = F t (z t) + (B t (u t), 0, 0) + (0, w (t+1), v (t+1)) ∧
      H t (z t) = C t (x t) + v t := by
  dsimp only
  refine ⟨?_, rfl⟩
  apply Prod.ext
  · change x (t+1) = A t (x t) + w t + B t (u t) + 0
    rw [step]
    abel
  · change (w (t+1), v (t+1)) = (0 : S × Y) + 0 + (w (t+1), v (t+1))
    simp

/-- Propagate an impulse from state time j forward through k transitions. -/
noncomputable def propagate (A : ℕ → S →L[ℝ] S) (j : ℕ) (v : S) : ℕ → S
  | 0 => v
  | k+1 => A (j+k) (propagate A j v k)

/-- Exercise 15.1. Index the sum by input time. The last input at time
t-1 undergoes zero extra transitions. -/
theorem time_response (A : ℕ → S →L[ℝ] S) (B : ℕ → U →L[ℝ] S)
    (u : ℕ → U) (z : ℕ → S) (start : z 0 = 0)
    (step : ∀ j, z (j+1) = A j (z j) + B j (u j)) (t : ℕ) :
    z t = ∑ j ∈ range t, propagate A (j+1) (B j (u j)) (t-1-j) := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    rw [step t, ih, map_sum, sum_range_succ]
    congr 1
    · refine sum_congr rfl ?_
      intro j hj
      have lt := mem_range.mp hj
      rw [show t+1-1-j = (t-1-j)+1 by omega, propagate,
        show j+1+(t-1-j) = t by omega]
    · rw [show t+1-1-t = 0 by omega, propagate]

end LeanOptimization.OnlineControl.PartialObservation
