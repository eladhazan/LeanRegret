module

public import LeanOptimization.OnlineControl.ContractiveTail
public import LeanOptimization.OnlineControl.CyclicObserver

/-!
# One model for every initial state of a contraction

The transition, readout and observer gain depend on the length and rate
alone. Only the autonomous model's initialization uses the future orbit.
The prefix is exact and both the tail and initial energy bounds are uniform.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.ContractiveModel

open ContractiveTail CyclicObserver Finset

variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Chapter 13, the linear representation for contractions. The list bound
is independent of m. We count the estimate separately from the list. -/
theorem approximation (f : X → X) (h : X → Y) (x : X) {q r : ℝ}
    (hq : 0 ≤ q) (hlt : q < 1) (hr : r = (1 + q) / 2)
    (hf : ∀ a b, dist (f a) (f b) ≤ q * dist a b)
    (hh : ∀ a b, ‖h a - h b‖ ≤ dist a b) (m : ℕ) [NeZero m] :
    let y := fun t => h (f^[t] x)
    let D := dist x (f x)
    let B := D / (r - q)
    ∃ z : ℕ → State Y m,
      (∀ t, z (t+1) = dynamics r (z t)) ∧
      ‖(z 0).1‖ ≤ ‖y 0‖ + B ∧
      (∑ i : Fin m, ‖(z 0).2 i‖^2) ≤
        B^2 / (1 - (q/r)^2) ∧
      (∀ t < m, output (z t) = y t) ∧
      (∀ t ≥ m, ‖output (z t) - y t‖ ≤ 3 * D * r^m / (1-q)) := by
  intro y D B
  have step : ∀ i, ‖y i - y (i+1)‖ ≤ D * q^i := increments f h x hq hf hh
  have hqr : q < r := by linarith
  have pos := hq.trans_lt hqr
  have hD : 0 ≤ D := dist_nonneg
  have hB : 0 ≤ B := div_nonneg hD (sub_pos.mpr hqr).le
  obtain ⟨d, last, back, small⟩ := corrections y m hq hqr hD step
  have blk (i : ℕ) (hi : i < m) : ‖(r^i)⁻¹ • d i‖ ≤ B :=
    block_bound hq hqr hB (small i hi.le)
  refine ⟨trajectory m r y d, fun t => by rw [trajectory], ?_, ?_,
    exact_prefix pos back, ?_⟩
  · rw [trajectory]
    have hd : ‖d 0‖ ≤ B := by simpa only [pow_zero, mul_one] using small 0 (Nat.zero_le _)
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hd)
  · change (∑ i : Fin m, ‖(r^i.val)⁻¹ • d i.val‖^2) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖(r^i)⁻¹ • d i‖^2)]
    exact list_energy hq hqr small
  · intro t ht
    exact tail_error (s := fun j => (trajectory m r y d j).1)
      (w := fun j => (trajectory m r y d j).2 0) hq hlt hr hD step
      (endpoint pos back last) (base_step m r y d) (front_bound pos y blk) ht

end LeanOptimization.OnlineControl.ContractiveModel
