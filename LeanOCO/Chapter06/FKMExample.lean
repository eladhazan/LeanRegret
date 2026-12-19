module

public import LeanOCO.Chapter06.FKMBound

/-!
# The coefficient in Theorem 6.9

On the unit interval about zero, an affine loss with small positive
slope makes every update small. The bound below works for every direction
law, including the uniform sphere distribution of Algorithm 23.
-/

@[expose] public section

namespace LeanOCO.Chapter06.FKM

open MeasureTheory Metric LeanOCO.Chapter02
open scoped NNReal

noncomputable def flatLoss (y : ℝ) : ℝ := (y + 1) / 16384

local notation "K" => closedBall (0 : ℝ) 1
local notation "C" => shrink K (1/32)

theorem flatLoss_spec :
    ConvexOn ℝ K flatLoss ∧ LipschitzWith (1/16384 : ℝ≥0) flatLoss ∧
    ∀ x ∈ K, 0 ≤ flatLoss x ∧ flatLoss x ≤ 1 ∧ flatLoss (-1) ≤ flatLoss x := by
  refine ⟨⟨convex_closedBall _ _, ?_⟩, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x _ y _ a b _ _ h
    simp only [flatLoss, smul_eq_mul]
    linarith
  · intro x y
    rw [Real.dist_eq, Real.dist_eq, flatLoss, flatLoss, ← sub_div, add_sub_add_right_eq_sub,
      abs_div]
    norm_num
    exact le_of_eq (by ring)
  · intro x hx
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    unfold flatLoss
    constructor
    · linarith
    constructor <;> linarith

variable {p : ℝ → ℝ} (σ : Measure (sphere (0 : ℝ) 1)) [IsProbabilityMeasure σ]

/-- At time t the distance from zero is at most t/2^22. All queries
are at distance at least 23/32 from the best comparator. -/
theorem flatLoss_lower (hp : ∀ y, IsProjection C y (p y))
    {x : ℝ} {t k : ℕ} (ht : t+k ≤ 32^4) (hx : x ∈ C)
    (hd : ‖x‖ ≤ (t : ℝ) / 4194304) :
    (k : ℝ) * (23/32/16384) ≤ regret σ p (1/32) (1/16384) (fun _ => flatLoss) (-1) t k x := by
  induction k generalizing t x with
  | zero => rw [regret, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hc : Convex ℝ K := convex_closedBall _ _
    have hc' := shrink_convex hc (1/32)
    have hfc := fun _ : ℕ => flatLoss_spec.2.1.continuous
    rw [regret]
    refine le_trans (le_of_eq ?_) (integral_mono
      (integrable_const ((↑(k+1 : ℕ) : ℝ) * (23/32/16384)))
      (integrable_round σ (projection_continuous hc' hp)
        (f := fun _ => flatLoss) hfc (1/32) (1/16384) (-1) t k x) ?_)
    · rw [integral_const, probReal_univ, one_smul]
    intro v
    let y := query (1/32) x v
    let z := step p (1/32) (1/16384) flatLoss x v
    have hy : y ∈ K := query_feasible hc (Set.Subset.refl K) (by norm_num) (by norm_num) hx v
    have hg : ‖estimate (1/32) flatLoss x v‖ ≤ 1/256 := by
      have hy' := hy
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy'
      rw [estimate, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
      change |(Module.finrank ℝ ℝ : ℝ) / (1 / 32) * flatLoss y| ≤ _
      norm_num [flatLoss, abs_le]
      rw [abs_of_nonneg (by linarith : 0 ≤ (y+1)/16384)]
      linarith
    have hz : IsProjection C (x - (1/16384 : ℝ) • estimate (1/32) flatLoss x v) z := hp _
    have hd' : ‖z‖ ≤ (↑(t+1 : ℕ) : ℝ) / 4194304 := by
      have h := hz.norm_sub_le hc' (zero_mem (Set.Subset.refl K) _)
      rw [sub_zero, sub_zero] at h
      refine h.trans ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/16384), Nat.cast_succ]
      linarith
    have hnext := ih (t := t+1) (by omega) hz.mem hd'
    have hq : 23/32/16384 ≤ flatLoss y - flatLoss (-1) := by
      have ht' : (t : ℝ) ≤ 32^4 := by exact_mod_cast (show t ≤ 32^4 by omega)
      have hv := norm_eq_of_mem_sphere v
      rw [Real.norm_eq_abs] at hd hv
      unfold y query flatLoss
      rw [smul_eq_mul]
      linarith only [(abs_le.mp hd).1, (abs_le.mp hv.le).1, ht']
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add hq hnext

/-- D = 2, n = 1, G = 1/16384, T = 32^4. The prescribed radius
is 1/32 and the step 2/32^3 is 1/16384. -/
theorem printed_counterexample :
    (9 : ℝ) * 1 * 2 * (1/16384) * 32^3 <
      regret (uniformSphere (volume : Measure ℝ))
        (projector (isCompact_closedBall _ _) (convex_closedBall _ _) (Set.Subset.refl K) (1/32))
        (1/32) (1/16384) (fun _ => flatLoss) (-1) 0 (32^4) 0 := by
  refine lt_of_lt_of_le ?_ (flatLoss_lower _ (t := 0) (k := 32^4)
    (projection_spec _ _ _) (by norm_num) (zero_mem (Set.Subset.refl K) _) (by norm_num))
  norm_num

end LeanOCO.Chapter06.FKM
