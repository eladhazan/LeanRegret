module

public import LeanOCO.Chapter01.Experts
public import LeanOCO.OracleRegret.FTPL

/-! # Comparing full-information Hedge with the perturbed oracle on cube vertices -/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset LeanOCO.Chapter01 LeanOCO.Chapter05

/-- On the same vertices as Corollary 14.4, Hedge with rate 1/4 needs only 16d
rounds for expected average regret at most 1/2 against each fixed expert. -/
theorem cube_hedge_half {d T : ℕ} (hd : 0 < d) (hT : T = 16 * d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ t < T, ∀ x ∈ cube d, f t x ∈ Set.Icc (0 : ℝ) 1) {x} (hx : x ∈ cube d) :
    let g := fun t (b : Fin d → Bool) => f t (vertex b)
    (sampledLoss (egPlay (1/4) g) g T - past f T x) / T ≤ 1 / 2 := by
  intro g
  obtain ⟨b, rfl⟩ := hx
  have hg (t) (ht : t < T) (i) : g t i ∈ Set.Icc (0 : ℝ) 1 := hf t ht _ ⟨i, rfl⟩
  have h := hedge (η := 1/4) (by norm_num) (fun t ht i => (hg t ht i).1) b
  have hs : (∑ t ∈ range T, ∑ i, egPlay (1/4) g t i * (g t i)^2) ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range T, (1 : ℝ) := by
        refine sum_le_sum fun t ht => le_trans ?_ (egPlay_mem (1/4) g t).2.le
        refine sum_le_sum fun i _ => mul_le_of_le_one_right ((egPlay_mem (1/4) g t).1 i) ?_
        obtain ⟨hl, hu⟩ := hg t (mem_range.mp ht) i
        simpa using pow_le_pow_left₀ hl hu 2
      _ = _ := by simp
  have hl : Real.log (Fintype.card (Fin d → Bool)) ≤ (d : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht : (T : ℝ) = 16 * d := by exact_mod_cast hT
  rw [sampledLoss_eq (egPlay_mem (1/4) g), div_le_iff₀ (by rw [ht]; positivity)]
  change (∑ t ∈ range T, ∑ i, egPlay (1/4) g t i * g t i) - (∑ t ∈ range T, g t b) ≤ _
  linarith only [h, hs, hl, ht]

/-- Updating one weight per vertex on every round of the usual implementation. -/
theorem cube_hedge_updates (d : ℕ) :
    (∑ _ ∈ range (16 * d), (cube d).ncard) = 16 * d * 2 ^ d := by
  rw [sum_const, card_range, smul_eq_mul, cube_card]

/-- Unit-operation budget at the accuracy guaranteed by `oracle_cube_half`. -/
theorem cube_oracle_work (d : ℕ) :
    (∑ t ∈ range (16 * d ^ 2), (d + d + t + 2)) ≤ 544 * d ^ 4 := by
  refine (cube_input_work _ _).trans ?_
  have h : d ^ 3 ≤ d ^ 4 := by
    cases d with
    | zero => simp
    | succ k => exact Nat.pow_le_pow_right (by omega) (by omega)
  linarith only [h]

end LeanOCO.OracleRegret
