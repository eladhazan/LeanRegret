module

public import LeanOCO.Chapter05.Exponentiated
public import LeanOCO.Chapter06.Exp3

/-!
# Learning from expert advice

Hazan, *Introduction to Online Convex Optimization*, §1.3. We use zero-based
rounds. For a fixed loss table the draws affect the loss incurred, while
the weights depend only on full feedback.
-/

@[expose] public section

namespace LeanOCO.Chapter01

open Finset LeanOCO.Chapter05
open Real (log)

/-- A loss of one for an incorrect bit, and zero otherwise. -/
def mistake (a b : Bool) : ℝ := if a = b then 0 else 1

/-- Two constant experts always disagree. The history is stored latest first. -/
def opposite (A : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | t+1 => let h := opposite A t; (!A h) :: h

/-- Theorem 1.1. On the constructed outcome sequence, the learner loses
every round and the better constant expert loses at most half the rounds.
The policy already knows both experts' advice. -/
theorem deterministic_lower_bound (A : List Bool → Bool) (T : ℕ) :
    ∃ y : ℕ → Bool,
      (∀ t, opposite A (t+1) = y t :: opposite A t) ∧
      (∑ t ∈ range T, mistake (A (opposite A t)) (y t)) = T ∧
      2 * min (∑ t ∈ range T, mistake false (y t))
        (∑ t ∈ range T, mistake true (y t)) ≤ T := by
  let y (t : ℕ) := !(A (opposite A t))
  refine ⟨y, fun _ => rfl, ?_, ?_⟩
  · have hm (t : ℕ) : mistake (A (opposite A t)) (y t) = 1 := by
      unfold y
      cases A (opposite A t) <;> simp [mistake]
    simp [hm]
  · have h : (∑ t ∈ range T, mistake false (y t)) +
        (∑ t ∈ range T, mistake true (y t)) = T := by
      rw [← sum_add_distrib]
      have hsum (t : ℕ) : mistake false (y t) + mistake true (y t) = 1 := by
        cases y t <;> norm_num [mistake]
      simp [hsum]
    generalize (∑ t ∈ range T, mistake false (y t)) = a at *
    generalize (∑ t ∈ range T, mistake true (y t)) = b at *
    linarith only [h, min_le_left a b, min_le_right a b]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {p g : ℕ → ι → ℝ} {η : ℝ} {T : ℕ}

/-- An independent categorical choice on each round. The sum over its
possible outcomes also includes the expected cost of earlier draws. -/
noncomputable def sampledLoss (p g : ℕ → ι → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => ∑ i, p t i * (sampledLoss p g t + g t i)

omit [Nonempty ι] in
theorem sampledLoss_eq (hp : ∀ t, InSimplex (p t)) (g : ℕ → ι → ℝ) (T : ℕ) :
    sampledLoss p g T = ∑ t ∈ range T, ∑ i, p t i * g t i := by
  induction T with
  | zero => simp [sampledLoss]
  | succ t ih =>
    rw [sampledLoss, sum_range_succ, ih]
    simp only [mul_add, sum_add_distrib, ← sum_mul, (hp t).2, one_mul]

omit [Nonempty ι] in
theorem log_nonpos_of_simplex {q : ι → ℝ} (hq : InSimplex q) (i : ι) :
    log (q i) ≤ 0 := by
  have h := single_le_sum (f := q) (fun j _ => hq.1 j) (mem_univ i)
  exact Real.log_nonpos (hq.1 _) (h.trans_eq hq.2)

omit [Nonempty ι] in
/-- A common potential calculation for both updates. We retain the
terminal log probability to distinguish strict and weak bounds. -/
theorem sum_potential {loss charge : ℕ → ℝ} (i : ι)
    (hinit : p 0 i = 1 / Fintype.card ι)
    (hstep : ∀ t < T, loss t - log (p (t+1) i) ≤ -log (p t i) + charge t) :
    ∑ t ∈ range T, loss t ≤ log (Fintype.card ι) +
      (∑ t ∈ range T, charge t) + log (p T i) := by
  have h : ∑ t ∈ range T, loss t ≤
      ∑ t ∈ range T, (charge t + (log (p (t+1) i) - log (p t i))) := by
    refine sum_le_sum fun t ht => ?_
    linarith only [hstep t (mem_range.mp ht)]
  rw [sum_add_distrib, sum_range_sub (fun t => log (p t i)), hinit, one_div, Real.log_inv] at h
  linarith

/-- Theorem 1.5. Algorithm 1 has exactly the Chapter 5 exponential
weights. The coefficient on the second moment improves to η/2. -/
theorem hedge_second_order (hη : 0 < η) (hg : ∀ t < T, ∀ i, 0 ≤ g t i) (j : ι) :
    sampledLoss (egPlay η g) g T ≤
      (∑ t ∈ range T, g t j) +
      η / 2 * (∑ t ∈ range T, ∑ i, egPlay η g t i * (g t i)^2) +
      log (Fintype.card ι) / η := by
  let q := egPlay η g
  let sq (t : ℕ) := ∑ i, q t i * (g t i)^2
  have hs := sum_potential (T := T) (p := q)
    (loss := fun t => η * (∑ i, q t i * g t i))
    (charge := fun t => η * g t j + η^2 / 2 * sq t) j (egPlay_initial η g j)
    (fun t ht => by
      have hh := Chapter06.Exp3.potential_step (normalize_pos (egWeights_pos η g t))
        (egPlay_mem η g t) hη.le (hg t ht) j
      rw [show q (t+1) = expUpdate η (q t) (g t) from egPlay_next η g t]
      exact hh.trans_eq (by simp only [sq, q, egPlay]; ring))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  rw [sampledLoss_eq (egPlay_mem η g)]
  have he := log_nonpos_of_simplex (egPlay_mem η g T) j
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, mul_div_cancel₀ _ hη.ne']
  unfold sq q at hs
  linarith only [hs,he]

/-- The displayed estimate of Theorem 1.5, for every fixed expert. -/
theorem hedge (hη : 0 < η) (hg : ∀ t < T, ∀ i, 0 ≤ g t i) (j : ι) :
    (∑ t ∈ range T, ∑ i, egPlay η g t i * g t i) ≤
      (∑ t ∈ range T, g t j) +
      η * (∑ t ∈ range T, ∑ i, egPlay η g t i * (g t i)^2) +
      log (Fintype.card ι) / η := by
  rw [← sampledLoss_eq (egPlay_mem η g)]
  refine (hedge_second_order hη hg j).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun t _ => sum_nonneg fun i _ =>
      mul_nonneg ((egPlay_mem η g t).1 i) (sq_nonneg _))

end LeanOCO.Chapter01
