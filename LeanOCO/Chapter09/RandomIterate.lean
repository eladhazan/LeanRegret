module

public import LeanOCO.Chapter09.Generalization
public import LeanOCO.Chapter09.NoFreeLunch

/-!
# Chapter 9, Exercise 5

Draw an independent seed for the online learner, then return one of its
pre-update predictions at a uniformly random time. The reduction only
needs the observed predictions. The population minimizer in the proof is
used for comparison and is never computed by the learner.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset Real
open scoped Classical

variable {Z H Ω : Type*} [Fintype Z] {T : ℕ}

/-- Fresh examples make empirical excess loss unbiased at every round. -/
theorem expected_excess (p : Law Z) (loss : H → Z → ℝ)
    {x : Fin T → (Fin T → Z) → H} (hx : Predictable x) (u : H) :
    (iid p T).avg (fun s => ∑ t, (risk p loss (x t s) - risk p loss u)) =
    (iid p T).avg (fun s => ∑ t, (loss (x t s) (s t) - loss u (s t))) := by
  rw [Law.avg_sum (iid p T) univ (fun t s => risk p loss (x t s) - risk p loss u),
    Law.avg_sum (iid p T) univ (fun t s => loss (x t s) (s t) - loss u (s t))]
  apply sum_congr rfl
  intro t _
  have h := discrepancy_centered p loss hx u t (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul, discrepancy, div_eq_inv_mul] at h
  rw [Law.avg_mul, Law.avg_sub] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

variable [Fintype H] [Nonempty H] [Fintype Ω] [NeZero T]

/-- For each fixed sample the regret bound averages over the learner's seed.
If expected regret per round is at most ε/2, a uniform iterate fails to
attain excess risk at most ε with probability at most one half. -/
theorem random_iterate (p : Law Z) (q : Law Ω) (loss : H → Z → ℝ)
    {x : Ω → Fin T → (Fin T → Z) → H} (hx : ∀ ω, Predictable (x ω))
    {R ε : ℝ} (hε : 0 < ε)
    (hr : ∀ (s : Fin T → Z) (u : H),
      q.avg (fun ω => ∑ t, (loss (x ω t s) (s t) - loss u (s t))) ≤ R)
    (hs : R ≤ T * ε / 2) :
    q.avg (fun ω => (iid p T).avg (fun s => (uniform (Fin T)).prob
      (fun t => ∃ v, risk p loss v + ε < risk p loss (x ω t s)))) ≤ 1/2 := by
  have ht : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  obtain ⟨u, _, hu⟩ := exists_min_image univ (risk p loss) univ_nonempty
  let bad := fun ω s => (uniform (Fin T)).prob
    (fun t => ∃ v, risk p loss v + ε < risk p loss (x ω t s))
  let emp := fun ω s => ∑ t, (loss (x ω t s) (s t) - loss u (s t))
  have hbad (ω : Ω) (s : Fin T → Z) :
      ε * T * bad ω s ≤ ∑ t, (risk p loss (x ω t s) - risk p loss u) := by
    simp only [bad, Law.prob, Law.avg, uniform, Fintype.card_fin]
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    rw [← mul_assoc, mul_assoc ε (T : ℝ), mul_inv_cancel₀ ht.ne', mul_one]
    unfold ind
    split
    · next h =>
        obtain ⟨v,hv⟩ := h
        rw [mul_one]
        linarith only [hu v (mem_univ v), hv]
    · rw [mul_zero]
      exact sub_nonneg.mpr (hu _ (mem_univ _))
  have hseed (ω : Ω) :
      ε * T * (iid p T).avg (bad ω) ≤ (iid p T).avg (emp ω) := by
    have h := (iid p T).avg_mono (hbad ω)
    rw [Law.avg_mul, expected_excess p loss (hx ω) u] at h
    exact h
  have h := q.avg_mono hseed
  rw [Law.avg_mul, Law.avg_comm q (iid p T) emp] at h
  have hR := (iid p T).avg_mono (fun s => hr s u)
  rw [Law.avg_const] at hR
  apply le_of_mul_le_mul_left _ (mul_pos hε ht)
  exact (h.trans hR).trans (hs.trans_eq (by ring))

/-- The expected regret rate C √(T log |H|) gives the claimed polynomial
sample size. The loss may, in particular, be the zero-one loss. -/
theorem random_iterate_rate (p : Law Z) (q : Law Ω) (loss : H → Z → ℝ)
    {x : Ω → Fin T → (Fin T → Z) → H} (hx : ∀ ω, Predictable (x ω))
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hr : ∀ (s : Fin T → Z) (u : H),
      q.avg (fun ω => ∑ t, (loss (x ω t s) (s t) - loss u (s t))) ≤
        C * √(T * log (Fintype.card H)))
    (hs : 4 * C^2 * log (Fintype.card H) / ε^2 ≤ T) :
    q.avg (fun ω => (iid p T).avg (fun s => (uniform (Fin T)).prob
      (fun t => ∃ v, risk p loss v + ε < risk p loss (x ω t s)))) ≤ 1/2 := by
  refine random_iterate p q loss hx hε hr ?_
  have hl := log_nonneg (show (1 : ℝ) ≤ Fintype.card H by exact_mod_cast Fintype.card_pos)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hs
  calc
    _ = (T : ℝ) / 4 * (4 * C^2 * log (Fintype.card H)) := by ring
    _ ≤ (T : ℝ) / 4 * (T * ε^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end LeanOCO.Chapter09
