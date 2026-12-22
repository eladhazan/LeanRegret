module

public import LeanOptimization.OnlineControl.FiniteMemory
public import LeanOptimization.OnlineControl.Guarantees

/-!
# Disturbance response with the current natural observation

Exercise 14.5 and the bounds in Theorem 15.1 and Lemma 15.3.
Round zero here corresponds to round one in the algorithms.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.GRC

open Finset

variable {S U Y : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {t T h : ℕ} {γ : ℝ}

/-- Exercise 14.5. The uncontrolled state x₀ and controlled state x
have the same initial condition and disturbances. The signal includes
the current observation, so there are h+1 blocks starting at lag zero. -/
theorem drc_stability (A : S →L[ℝ] S) (B : U →L[ℝ] S) (C : S →L[ℝ] Y)
    (M : Fin (h+1) → Y →L[ℝ] U) {x x₀ w : ℕ → S}
    (stable : ∀ n ≤ t, ∀ z : ℕ → S, ‖z 0‖ ≤ 1 →
      (∀ j < n, ‖z (j+1) - A (z j)‖ ≤ 1) → ‖z n‖ ≤ γ)
    (mass : (∑ i, ‖M i‖) ≤ γ) (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (init : ‖x₀ 0‖ ≤ 1) (start : x 0 = x₀ 0)
    (base : ∀ j < t, x₀ (j+1) = A (x₀ j) + w j)
    (step : ∀ j < t, x (j+1) =
      A (x j) + B (∑ i, M i (delay (C ∘ x₀) 0 j i.val)) + w j) :
    ‖x t‖ ≤ γ * (1 + ‖B‖ * ‖C‖ * γ^2) := by
  have hg : 0 ≤ γ := (sum_nonneg fun i _ => norm_nonneg (M i)).trans mass
  have nature (j : ℕ) (hj : j < t) : ‖(C ∘ x₀) j‖ ≤ ‖C‖ * γ := by
    refine (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine stable j hj.le x₀ init ?_
    intro k hk
    rw [base k (hk.trans hj), add_sub_cancel_left]
    exact hw k (hk.trans hj)
  have action (j : ℕ) (hj : j < t) :
      ‖∑ i, M i (delay (C ∘ x₀) 0 j i.val)‖ ≤ ‖C‖ * γ^2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ‖M i‖ * (‖C‖ * γ) := by
        apply sum_le_sum
        intro i _
        refine ((M i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        unfold delay
        split
        · exact nature _ (lt_of_le_of_lt (Nat.sub_le _ _) hj)
        · rw [norm_zero]
          positivity
      _ ≤ γ * (‖C‖ * γ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right mass (by positivity)
      _ = _ := by ring
  have hx : ‖x 0‖ ≤ 1 := by rwa [start]
  refine FiniteMemory.scale_gain (F := fun _ => A) (stable t le_rfl) (by positivity)
    (hx.trans (le_add_of_nonneg_right (by positivity))) ?_
  intro j hj
  rw [step j hj, add_assoc, add_sub_cancel_left, add_comm (1 : ℝ), mul_assoc ‖B‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hw j hj))
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (action j hj) (norm_nonneg _))

/-- A = 0 and B = C = 1. The uncontrolled system has gain one.
With unit disturbances and a single lag-zero coefficient m = 1 the
controlled state reaches two after two transitions. -/
theorem drc_unit_counterexample :
    (∀ n : ℕ, ∀ z : ℕ → ℝ, |z 0| ≤ 1 →
      (∀ j < n, |z (j+1) - 0 * z j| ≤ 1) → |z n| ≤ 1) ∧
    ∃ (m : ℝ) (x₀ x : ℕ → ℝ), |m| ≤ 1 ∧ x₀ 0 = 0 ∧ x 0 = 0 ∧
      (∀ j, x₀ (j+1) = 1 ∧ x (j+1) = m * x₀ j + 1) ∧ |x 2| > (1 : ℝ)^2 := by
  constructor
  · intro n z hz hw
    cases n with
    | zero => exact hz
    | succ j => simpa using hw j (Nat.lt_succ_self j)
  · let z : ℕ → ℝ := fun j => if j = 0 then 0 else 1
    refine ⟨1, z, fun j => if j = 0 then 0 else z (j-1) + 1,
      by norm_num, by simp [z], by simp, ?_, ?_⟩
    · intro j
      simp [z]
    · norm_num [z]

/-- Theorem 15.1 and Lemma 15.3 with one bound b on B, C and the natural
observations. The infimum is over one parameter for the whole horizon.
The gain hypothesis is imposed on the sequence of transitions. -/
theorem grc_guarantee {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : ℕ → S →ₗ[ℝ] S} {B : ℕ → U →ₗ[ℝ] S} {C : ℕ → S →ₗ[ℝ] Y}
    {M : Fin (h+1) → E →ₗ[ℝ] Y →ₗ[ℝ] U} {y : ℕ → Y} {c : ℕ → Y × U → ℝ}
    {K : Set E} {x g : ℕ → E} {L b D G : ℝ}
    (hg : 0 ≤ γ) (hb : 0 ≤ b)
    (gain : HasGain (fun j => (A j).toAddMonoidHom) T γ)
    (input : ∀ j < T, ∀ v, ‖B j v‖ ≤ b * ‖v‖)
    (observe : ∀ j < T, ∀ s, ‖C j s‖ ≤ b * ‖s‖)
    (op : ∀ i m v, ‖M i m v‖ ≤ ‖m‖ * ‖v‖) (signal : ∀ j < T, ‖y j‖ ≤ b)
    (diam : ∀ m ∈ K, ∀ n ∈ K, ‖m-n‖ ≤ D)
    (hG : G = L * (h+1 : ℝ) * b * (1 + γ * b^2))
    (r : ReplayRun (grc A B C (history M y 0) y) c K x g T L D G) :
    let P := grc A B C (history M y 0) y
    (∀ j < T, ‖g j‖ ≤ G ∧
      |P.unary c j (x j) - P.paid c x j| ≤ γ * G * D / Real.sqrt T) ∧
    (∑ j ∈ range T, P.paid c x j) - (⨅ m : K, ∑ j ∈ range T, P.unary c j m) ≤
      (1 + γ) * G * D * Real.sqrt T := by
  have bounds : (grc A B C (history M y 0) y).Bounds T γ
      (b * ((h+1 : ℝ) * b)) b ((h+1 : ℝ) * b) := by
    apply grc_bounds hg hb hb (by positivity) gain input observe
    simpa using history_bound op hb signal 0
  have scale : L * (b * γ * (b * ((h+1 : ℝ) * b)) + (h+1 : ℝ) * b) = G := by
    rw [hG]
    ring
  have grad (j : ℕ) (hj : j < T) : ‖g j‖ ≤ G :=
    (bounds.gradient r.cost_nn r.lip j hj _ _ (r.support j hj)).trans_eq scale
  have hD := r.radius
  have hL := r.cost_nn
  have slack : 0 ≤ γ * L * (h+1 : ℝ) * b * D := by positivity
  constructor
  · intro j hj
    refine ⟨grad j hj, ?_⟩
    have ht := r.horizon
    have hp := r.scale
    have hs : 0 < Real.sqrt T := by positivity
    refine (bounds.gap hL r.lip r.run r.convex (by positivity) hp.le grad j hj).trans ?_
    calc
      _ = L * b * γ ^ 2 * (b * ((h+1 : ℝ) * b)) * D / Real.sqrt T := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hs.le
        rw [hG]
        linarith only [slack]
  · have hx := r.run.mem 0 (Nat.zero_le _)
    let _ : Nonempty K := ⟨⟨x 0, hx⟩⟩
    apply sub_le_comm.mp
    apply le_ciInf
    intro m
    apply sub_le_comm.mp
    rw [← sum_sub_distrib]
    refine (r.regret bounds scale.le m.property (diam _ hx _ m.property)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [hG]
    linarith only [slack]

end LeanOptimization.OnlineControl.GRC
