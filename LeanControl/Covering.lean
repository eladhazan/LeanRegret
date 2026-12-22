module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring

/-!
Chapter 13. A finite net with centers in the state space and a nearest-center selector.
The packing argument works for every finite-dimensional real normed space.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Covering

open Metric MeasureTheory Module
open scoped Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {R ε : ℝ} {a : E}

/-- Count the disjoint balls of radius ε/2 contained in a ball of radius R+ε/2. -/
theorem packing (s : Finset E) (hR : 0 ≤ R) (he : 0 < ε)
    (inside : ∀ x ∈ s, dist x a ≤ R)
    (apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have half : 0 < ε / 2 := half_pos he
  have outer : 0 < ε / 2 + R := add_pos_of_pos_of_nonneg half hR
  have disj : Set.Pairwise (s : Set E) (Disjoint on fun x => ball x (ε / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [add_halves]
    exact (apart x hx y hy hxy).le
  have incl : (⋃ x ∈ s, ball x (ε / 2)) ⊆ ball a (ε / 2 + R) := by
    refine Set.iUnion₂_subset fun x hx => ?_
    exact ball_subset_ball' (add_le_add le_rfl (inside x hx))
  have pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have scale (x : E) {r : ℝ} (hr : 0 < r) :
      μ.real (ball x r) = r ^ finrank ℝ E * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, μ.addHaar_ball_of_pos _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), measureReal_def]
  have bound : (s.card : ℝ) * (ε / 2) ^ finrank ℝ E ≤ (ε / 2 + R) ^ finrank ℝ E := by
    apply le_of_mul_le_mul_right _ pos
    have volumes := measureReal_mono (μ := μ) incl measure_ball_lt_top.ne
    rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), scale a outer] at volumes
    simp only [scale _ half, Finset.sum_const, nsmul_eq_mul] at volumes
    rw [mul_assoc]
    exact volumes
  have ratio : (1 + 2 * R / ε) * (ε / 2) = ε / 2 + R := by
    calc
      _ = ε / 2 + (2 * R / ε * ε) / 2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ he.ne']; ring
  apply le_of_mul_le_mul_right _ (pow_pos half (finrank ℝ E))
  rw [← mul_pow, ratio]
  exact bound

/-- A bounded state space admits an internal ε-net. No closedness is required. -/
theorem finite_net (X : Set E) (hR : 0 ≤ R) (he : 0 < ε) (inside : X ⊆ closedBall a R) :
    ∃ s : Finset E, (∀ x ∈ s, x ∈ X) ∧
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E ∧
      ∀ x : X, ∃ z ∈ s, dist x.val z ≤ ε := by
  classical
  by_contra fail
  have grow (n : ℕ) : ∃ s : Finset E, s.card = n ∧ (∀ x ∈ s, x ∈ X) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < dist x y := by
    induction n with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨s, card, sub, apart⟩ := ih
      have bound := packing s hR he (a := a)
        (fun x hx => Metric.mem_closedBall.mp (inside (sub x hx))) apart
      have miss : ¬ ∀ x : X, ∃ z ∈ s, dist x.val z ≤ ε :=
        fun cover => fail ⟨s, sub, bound, cover⟩
      obtain ⟨x, hx⟩ := not_forall.mp miss
      have far (z : E) (hz : z ∈ s) : ε < dist x.val z :=
        lt_of_not_ge fun h => hx ⟨z, hz, h⟩
      have fresh : x.val ∉ s := fun h => hx ⟨x.val, h, by rw [dist_self]; exact he.le⟩
      refine ⟨insert x.val s, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem fresh, card]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact x.property
        · exact sub _ h
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (huv rfl).elim
          · exact far _ hv
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · rw [dist_comm]
            exact far _ hu
          · exact apart u hu v hv huv
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / ε) ^ finrank ℝ E)
  obtain ⟨s, hs, sub, apart⟩ := grow n
  have bound := packing s hR he (a := a)
    (fun x hx => Metric.mem_closedBall.mp (inside (sub x hx))) apart
  rw [hs] at bound
  exact (not_le_of_gt hn) bound

/-- The net comes with the nearest-neighbor map used in Theorems 13.1 and 13.3. -/
theorem nearest_net (X : Set E) (hR : 0 ≤ R) (he : 0 < ε) (inside : X ⊆ closedBall a R) :
    ∃ s : Finset E, (∀ x ∈ s, x ∈ X) ∧
      (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ finrank ℝ E ∧
      ∃ q : X → ↥s, ∀ x : X, dist x.val (q x).val ≤ ε ∧
        ∀ z ∈ s, dist x.val (q x).val ≤ dist x.val z := by
  obtain ⟨s, sub, card, cover⟩ := finite_net X hR he inside
  have nearest (x : X) : ∃ i : ↥s, dist x.val i.val ≤ ε ∧
      ∀ z ∈ s, dist x.val i.val ≤ dist x.val z := by
    obtain ⟨z, hz, hz'⟩ := cover x
    obtain ⟨w, hw, best⟩ := s.exists_min_image (dist x.val) ⟨z, hz⟩
    exact ⟨⟨w, hw⟩, (best z hz).trans hz', best⟩
  exact ⟨s, sub, card, fun x => Classical.choose (nearest x),
    fun x => Classical.choose_spec (nearest x)⟩

end LeanOptimization.OnlineControl.Covering
