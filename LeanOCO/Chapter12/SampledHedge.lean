module

public import LeanOCO.Chapter01.Experts

/-!
# The two constant experts in §12.2.2

For a fixed sequence of linear losses, the probabilities of Hedge depend
only on the previous full loss vectors. Chapter 1's recursive expectation
therefore takes an independent categorical draw at each round.
-/

@[expose] public section

namespace LeanOCO.Chapter12.SampledHedge

open Finset LeanOCO.Chapter01 LeanOCO.Chapter05

/-- The two constant policies on the interval. -/
noncomputable def expert (b : Bool) : ℝ := if b then 1 else -1

/-- Both experts' losses are observed after the draw. -/
noncomputable def loss (a : ℕ → ℝ) (t : ℕ) (b : Bool) : ℝ := a t * expert b

/-- For a linear loss, the expected loss of the draw is the loss of the mean. -/
theorem mean_loss (η : ℝ) (a : ℕ → ℝ) (T : ℕ) :
    sampledLoss (egPlay η (loss a)) (loss a) T =
      ∑ t ∈ range T, a t * (∑ b, egPlay η (loss a) t b * expert b) := by
  rw [sampledLoss_eq (egPlay_mem η (loss a))]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- Shifting both costs by one half has no effect on the sampling law. -/
theorem play_shift (η : ℝ) (g : ℕ → Bool → ℝ) :
    egPlay η (fun t i => g t i + 1/2) = egPlay η g := by
  funext t
  induction t with
  | zero => exact funext fun i => by rw [egPlay_initial, egPlay_initial]
  | succ t ih =>
    rw [egPlay_next, egPlay_next, ih]
    have he (i : Bool) :
        multUpdate η (egPlay η g t) (fun j => g t j + 1/2) i =
          multUpdate η (egPlay η g t) (g t) i * Real.exp (-η / 2) := by
      unfold multUpdate
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    funext i
    unfold expUpdate LeanOCO.Chapter05.normalize
    simp_rw [he]
    rw [← sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

private theorem unit_regret {g : ℕ → Bool → ℝ} {T : ℕ} (hT : 0 < T)
    (hg : ∀ t < T, ∀ i, 0 ≤ g t i ∧ g t i ≤ 1) (j : Bool) :
    sampledLoss (egPlay (1 / Real.sqrt T) g) g T ≤
      (∑ t ∈ range T, g t j) + 2 * Real.sqrt T := by
  let η := 1 / Real.sqrt T
  have hη : 0 < η := by unfold η; positivity
  have hsq : (∑ t ∈ range T, ∑ i, egPlay η g t i * (g t i)^2) ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ range T, (1 : ℝ) := by
        refine sum_le_sum fun t ht => ?_
        refine le_trans ?_ (le_of_eq (egPlay_mem η g t).2)
        refine sum_le_sum fun i _ => ?_
        have hp := (egPlay_mem η g t).1 i
        obtain ⟨hl,hu⟩ := hg t (mem_range.mp ht) i
        exact mul_le_of_le_one_right hp (pow_le_one₀ hl hu)
      _ = _ := by simp
  have hlog : Real.log (Fintype.card Bool) ≤ 1 := by
    have hcard : (Fintype.card Bool : ℝ) = 2 := by
      norm_num [show Fintype.card Bool = 2 by decide]
    rw [hcard]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht : η * (T : ℝ) = Real.sqrt T := by
    unfold η
    rw [one_div, inv_mul_eq_div, div_eq_iff (by positivity), ← pow_two,
      Real.sq_sqrt (by positivity)]
  have hr : 1 / η = Real.sqrt T := by unfold η; rw [one_div_one_div]
  rw [sampledLoss_eq (egPlay_mem _ _)]
  refine (hedge (g := g) (T := T) hη (fun t ht' i => (hg t ht' i).1) j).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hsq hη.le,
    div_le_div_of_nonneg_right hlog hη.le, ht, hr]

/-- The fixed-sequence guarantee in §12.2.2 with γ = 1. Only the two
endpoints are needed to check the range of each linear loss. -/
theorem fixed_sequence {T : ℕ} (hT : 0 < T) (a : ℕ → ℝ)
    (hr : ∀ t < T, ∀ i j, loss a t i - loss a t j ≤ 1) (j : Bool) :
    sampledLoss (egPlay (1 / Real.sqrt T) (loss a)) (loss a) T ≤
      (∑ t ∈ range T, loss a t j) + 2 * Real.sqrt T := by
  let g := loss a
  let η := 1 / Real.sqrt T
  have hg (t : ℕ) (ht : t < T) (i : Bool) :
      0 ≤ g t i + 1/2 ∧ g t i + 1/2 ≤ 1 := by
    have hp := hr t ht true false
    have hn := hr t ht false true
    cases i <;> norm_num [g, loss, expert] at hp hn ⊢ <;> constructor <;> linarith
  have h := unit_regret (g := fun t i => g t i + 1/2) hT hg j
  rw [play_shift, sampledLoss_eq (egPlay_mem _ _)] at h
  change (∑ t ∈ range T, ∑ i, egPlay η g t i * (g t i + 1/2)) ≤
    (∑ t ∈ range T, (g t j + 1/2)) + 2 * Real.sqrt T at h
  have he (t : ℕ) : (∑ i, egPlay η g t i * (g t i + 1/2)) =
      (∑ i, egPlay η g t i * g t i) + 1/2 := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, (egPlay_mem η g t).2, one_mul]
  simp_rw [he] at h
  rw [sum_add_distrib, sum_add_distrib] at h
  rw [sampledLoss_eq (egPlay_mem _ _)]
  change (∑ t ∈ range T, ∑ i, egPlay η g t i * g t i) ≤
    (∑ t ∈ range T, g t j) + 2 * Real.sqrt T
  linarith only [h]

/-- Returning the mean lets the learner stay at zero. The zero
subgradient leaves both weights unchanged at every round. -/
theorem zero_feedback (η : ℝ) (t : ℕ) :
    (∀ b, egPlay η (loss (fun _ => 0)) t b = 1/2) ∧
    (∑ b, egPlay η (loss (fun _ => 0)) t b * expert b) = 0 := by
  let g := loss (fun _ => 0)
  have hg (s : ℕ) (b : Bool) : g s b = 0 := zero_mul _
  have hw (s : ℕ) (b : Bool) : egWeights η g s b = 1 := by
    induction s with
    | zero => rfl
    | succ s ih => simp [egWeights, multUpdate, hg, ih]
  have hp (b : Bool) : egPlay η g t b = 1/2 := by
    norm_num [egPlay, LeanOCO.Chapter05.normalize, hw, Fintype.sum_bool]
  refine ⟨hp, ?_⟩
  change (∑ b, egPlay η g t b * expert b) = 0
  norm_num [Fintype.sum_bool, hp, expert]

end LeanOCO.Chapter12.SampledHedge
