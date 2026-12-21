module

public import LeanOCO.OracleRegret.Cube
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A Euclidean packing for the regret lower bound

A closed ball of radius D/2 cannot be covered by fewer than 2^d balls
of radius D/4. Insert a new point outside all previous small balls.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory Metric Finset

variable {d : ℕ} {D : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem uncovered_point (hD : 0 < D) (s : Finset E) (hs : s.card < 2 ^ d) :
    ∃ x ∈ closedBall (0 : E) (D / 2), ∀ y ∈ s, D / 4 < dist x y := by
  by_contra! h
  have hc : closedBall (0 : E) (D / 2) ⊆ ⋃ y ∈ s, closedBall y (D / 4) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact Set.mem_iUnion₂.mpr ⟨y, hy, mem_closedBall.mpr hxy⟩
  have hf : volume (⋃ y ∈ s, closedBall y (D / 4)) < ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top)
  have hv := (measureReal_mono hc hf.ne).trans
    (measureReal_biUnion_finset_le (μ := volume) s (fun y => closedBall y (D / 4)))
  have hr : 0 ≤ D / 4 := by positivity
  rw [show D / 2 = 2 * (D / 4) by ring,
    Measure.addHaar_real_closedBall volume _ (by positivity), mul_pow] at hv
  simp only [Measure.addHaar_real_closedBall volume _ hr, finrank_euclideanSpace_fin,
    sum_const, nsmul_eq_mul, mul_assoc] at hv
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hlt : (s.card : ℝ) < 2 ^ d := by exact_mod_cast hs
  exact (not_lt_of_ge hv) (mul_lt_mul_of_pos_right hlt (by positivity))

private theorem packing_induction (hD : 0 < D) (n : ℕ) (hn : n ≤ 2 ^ d) :
    ∃ s : Finset E, s.card = n ∧ (∀ x ∈ s, x ∈ closedBall (0 : E) (D / 2)) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → D / 4 < dist x y := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hb, hp⟩ := ih (by omega)
    obtain ⟨x, hx, hxy⟩ := uncovered_point hD s (by omega)
    have hxs : x ∉ s := by
      intro hin
      have := hxy x hin
      rw [dist_self] at this
      linarith
    refine ⟨insert x s, by rw [card_insert_of_notMem hxs, hs], ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hb _ hy
    · intro y hy z hz hne
      rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
      · exact (hne rfl).elim
      · exact hxy _ hz'
      · rw [dist_comm]; exact hxy _ hy'
      · exact hp _ hy' _ hz' hne

/-- Label 2^d well-separated decisions by all binary strings of length d. -/
theorem expert_packing_ball (hD : 0 < D) :
    ∃ p : (Fin d → Bool) → E, Function.Injective p ∧
      (∀ b, p b ∈ closedBall (0 : E) (D / 2)) ∧
      (∀ b c, b ≠ c → D / 4 ≤ ‖p b - p c‖) := by
  classical
  obtain ⟨s, hs, hb, hp⟩ := packing_induction (d := d) hD _ le_rfl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin d → Bool) (β := ↥s) (by simp [hs])
  let p := fun b => (e b).val
  have hi : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨p, hi, fun b => hb _ (e b).property, ?_⟩
  intro b c hbc
  rw [← dist_eq_norm]
  exact (hp _ (e b).property _ (e c).property (hi.ne hbc)).le

/-- Diameter form of the Euclidean packing. -/
theorem expert_packing (hD : 0 < D) :
    ∃ p : (Fin d → Bool) → E, Function.Injective p ∧
      (∀ b c, ‖p b - p c‖ ≤ D) ∧ (∀ b c, b ≠ c → D / 4 ≤ ‖p b - p c‖) := by
  obtain ⟨p, hi, hb, hp⟩ := expert_packing_ball (d := d) hD
  refine ⟨p, hi, ?_, hp⟩
  intro b c
  have h (a) : ‖p a‖ ≤ D / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hb a
  exact (norm_sub_le _ _).trans (by linarith [h b, h c])

end LeanOCO.OracleRegret
