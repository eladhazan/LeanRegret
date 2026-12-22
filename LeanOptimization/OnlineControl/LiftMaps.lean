module

public import LeanOptimization.OnlineControl.FiniteMemory

/-!
# A dynamic controller as a static feedback on a larger plant

The added state records the previous memory. An action of the lifted plant
is the updated memory, which both drives the original plant and replaces
the memory block. With zero input this extra block stays zero.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Lift

open Finset FiniteMemory
noncomputable section

variable {S U Y : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {γ : ℝ} {t : ℕ}

section Plant

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

def plant (A : S →L[ℝ] S) : (S × V) →L[ℝ] (S × V) :=
  (A.comp (ContinuousLinearMap.fst ℝ S V)).prod 0

def readout (C : S →L[ℝ] Y) : (S × V) →L[ℝ] (Y × V) :=
  (C.comp (ContinuousLinearMap.fst ℝ S V)).prod (ContinuousLinearMap.snd ℝ S V)

@[simp] theorem plant_apply (A : S →L[ℝ] S) (p : S × V) :
    plant V A p = (A p.1, 0) := rfl

@[simp] theorem readout_apply (C : S →L[ℝ] Y) (p : S × V) :
    readout V C p = (C p.1, p.2) := rfl

theorem norm_readout (C : S →L[ℝ] Y) : ‖readout V C‖ ≤ max ‖C‖ 1 := by
  refine (readout V C).opNorm_le_bound (zero_le_one.trans (le_max_right _ _)) ?_
  intro p
  rw [readout_apply, Prod.norm_def, Prod.norm_def]
  apply max_le
  · exact (C.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (norm_nonneg _) (zero_le_one.trans (le_max_right _ _)))
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left
      ((norm_nonneg _).trans (le_max_right _ _)) (le_max_right _ _))

/-- Lifting preserves the open-loop state bound, even for perturbations
in the memory block. -/
theorem open_stable (A : S →L[ℝ] S) (hg : 1 ≤ γ)
    (stable : ∀ n ≤ t, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - A (y j)‖ ≤ 1) → ‖y n‖ ≤ γ) :
    ∀ n ≤ t, ∀ y : ℕ → S × V, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - plant V A (y j)‖ ≤ 1) → ‖y n‖ ≤ γ := by
  intro n hn y init step
  rw [Prod.norm_def] at init ⊢
  apply max_le
  · refine stable n hn (fun j => (y j).1) ((le_max_left _ _).trans init) ?_
    intro j hj
    have r := step j hj
    rw [Prod.norm_def] at r
    exact (le_max_left _ _).trans r
  · cases n with
    | zero => exact ((le_max_right _ _).trans init).trans hg
    | succ k =>
      have r := step k (Nat.lt_succ_self k)
      rw [Prod.norm_def] at r
      have h : ‖(y (k+1)).2 - (0 : V)‖ ≤ 1 := (le_max_right _ _).trans r
      rw [sub_zero] at h
      exact h.trans hg

/-- The uncontrolled output arriving at the lifted filter has zero
memory block, including on the first round. -/
theorem nature (C : S →L[ℝ] Y) (x₀ : ℕ → S) :
    readout V C ∘ (fun j => (x₀ j, (0 : V))) = fun j => (C (x₀ j), 0) := rfl

end Plant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def drive (B : U →L[ℝ] S) (O : V →L[ℝ] U) : V →L[ℝ] (S × V) :=
  (B.comp O).prod (ContinuousLinearMap.id ℝ V)

def feedback (F : V →L[ℝ] V) (I : Y →L[ℝ] V) : (Y × V) →L[ℝ] V :=
  F.comp (ContinuousLinearMap.snd ℝ Y V) + I.comp (ContinuousLinearMap.fst ℝ Y V)

@[simp] theorem drive_apply (B : U →L[ℝ] S) (O : V →L[ℝ] U) (s : V) :
    drive B O s = (B (O s), s) := rfl

@[simp] theorem feedback_apply (F : V →L[ℝ] V) (I : Y →L[ℝ] V) (p : Y × V) :
    feedback F I p = F p.2 + I p.1 := rfl

@[simp] theorem closed_apply (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (F : V →L[ℝ] V) (I : Y →L[ℝ] V) (O : V →L[ℝ] U) (p : S × V) :
    (plant V A + ((drive B O).comp (feedback F I)).comp (readout V C)) p =
      (A p.1 + B (O (F p.2 + I (C p.1))), F p.2 + I (C p.1)) := by
  change (A p.1 + B (O (F p.2 + I (C p.1))), (0 : V) + (F p.2 + I (C p.1))) = _
  rw [zero_add]

theorem norm_drive (B : U →L[ℝ] S) (O : V →L[ℝ] U) :
    ‖drive B O‖ ≤ max (‖B‖ * ‖O‖) 1 := by
  refine (drive B O).opNorm_le_bound (zero_le_one.trans (le_max_right _ _)) ?_
  intro s
  rw [drive_apply, Prod.norm_def]
  apply max_le
  · exact ((B.comp O).le_opNorm s).trans (mul_le_mul_of_nonneg_right
      ((B.opNorm_comp_le O).trans (le_max_left _ _)) (norm_nonneg _))
  · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)

theorem norm_feedback (F : V →L[ℝ] V) (I : Y →L[ℝ] V) :
    ‖feedback F I‖ ≤ ‖I‖ + ‖F‖ := by
  refine (feedback F I).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro p
  rw [feedback_apply, add_comm ‖I‖ ‖F‖, add_mul, Prod.norm_def]
  exact (norm_add_le _ _).trans (add_le_add
    ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
    ((I.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))))

/-- Restrict a lifted filter to the original natural observations and
convert its action back to the plant control. -/
def tap (O : V →L[ℝ] U) (M : (Y × V) →L[ℝ] V) : Y →L[ℝ] U :=
  O.comp (M.comp (ContinuousLinearMap.inl ℝ Y V))

@[simp] theorem tap_apply (O : V →L[ℝ] U) (M : (Y × V) →L[ℝ] V) (y : Y) :
    tap O M y = O (M (y, 0)) := rfl

theorem norm_tap (O : V →L[ℝ] U) (M : (Y × V) →L[ℝ] V) :
    ‖tap O M‖ ≤ ‖O‖ * ‖M‖ := by
  refine (tap O M).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro y
  rw [tap_apply, mul_assoc]
  refine (O.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg y)] using
    M.le_opNorm (y, 0)

theorem tap_mass (O : V →L[ℝ] U) (L : (Y × V) →L[ℝ] V)
    (W : ℕ → (Y × V) →L[ℝ] V) (h : ℕ) :
    ‖tap O L‖ + (∑ i ∈ range h, ‖tap O (W i)‖) ≤
      ‖O‖ * (‖L‖ + ∑ i ∈ range h, ‖W i‖) := by
  rw [mul_add, mul_sum]
  exact add_le_add (norm_tap _ _) (sum_le_sum fun i _ => norm_tap _ _)

theorem tap_response (O : V →L[ℝ] U) (L : (Y × V) →L[ℝ] V)
    (W : ℕ → (Y × V) →L[ℝ] V) (y : ℕ → Y) (h t : ℕ) :
    tap O L (y t) + window (fun i => tap O (W i)) y h t =
      O (L (y t, 0) + window W (fun j => (y j, 0)) h t) := by
  simp only [tap_apply, window, map_add, map_sum]

end
end LeanOptimization.OnlineControl.Lift
