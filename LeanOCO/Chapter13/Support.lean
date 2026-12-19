module

public import LeanOCO.Chapter03.OGD
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Combination

/-!
# Support functions and the distance formula

Hazan, *Introduction to Online Convex Optimization*, §13.2.
Projection supplies an explicit maximizing direction for Lemma 13.5.
For Algorithm 38 the payoff at round t is used in that round's
objective, after the row player and the opponent have played.
-/

@[expose] public section

namespace LeanOCO.Chapter13

open Metric Finset LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {u w : E}

/-- The support function, used only for nonempty compact targets. -/
noncomputable def support (S : Set E) (w : E) : ℝ :=
  sSup ((fun z => inner ℝ w z) '' S)

theorem support_le (hne : S.Nonempty) {c : ℝ} (h : ∀ z ∈ S, inner ℝ w z ≤ c) :
    support S w ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨z,hz,rfl⟩; exact h z hz)

theorem le_support (hk : IsCompact S) (hu : u ∈ S) (w : E) :
    inner ℝ w u ≤ support S w :=
  le_csSup (hk.image (continuous_const.inner continuous_id)).bddAbove ⟨u,hu,rfl⟩

theorem support_max (hne : S.Nonempty) (hk : IsCompact S) (w : E) :
    ∃ z ∈ S, support S w = inner ℝ w z := by
  obtain ⟨z, hz, hm⟩ := hk.exists_isMaxOn hne
    (continuous_const.inner continuous_id : Continuous (fun z => inner ℝ w z)).continuousOn
  exact ⟨z, hz, le_antisymm (support_le hne (isMaxOn_iff.mp hm)) (le_support hk hz w)⟩

theorem support_convex (hne : S.Nonempty) (hk : IsCompact S) :
    ConvexOn ℝ Set.univ (support S) := by
  refine ⟨convex_univ, ?_⟩
  intro w₁ _ w₂ _ a b ha hb _
  apply support_le hne
  intro z hz
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_support hk hz _) ha)
    (mul_le_mul_of_nonneg_left (le_support hk hz _) hb)

omit [InnerProductSpace ℝ E] in
theorem projection_distance {p : E} (hp : IsProjection S u p) :
    infDist u S = ‖u - p‖ := by
  simp only [← dist_eq_norm]
  exact le_antisymm (infDist_le_dist_of_mem hp.mem)
    ((le_infDist ⟨p,hp.mem⟩).2 fun z hz => by simpa only [dist_eq_norm] using hp.minimizes z hz)

/-- Lemma 13.5, with attainment on the closed unit ball. -/
theorem distance_duality [CompleteSpace E] (hne : S.Nonempty) (hk : IsCompact S)
    (hc : Convex ℝ S) (u : E) :
    IsGreatest ((fun w => inner ℝ w u - support S w) '' closedBall 0 1) (infDist u S) := by
  obtain ⟨p,hp⟩ := exists_projection hne hk.isClosed hc u
  rw [projection_distance hp]
  have upper (v : E) (hv : v ∈ closedBall (0 : E) 1) :
      inner ℝ v u - support S v ≤ ‖u - p‖ := by
    rw [mem_closedBall, dist_zero_right] at hv
    refine le_trans (sub_le_sub_left (le_support hk hp.mem v) _) ?_
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  refine ⟨?_, by rintro _ ⟨v,hv,rfl⟩; exact upper v hv⟩
  let v := ‖u - p‖⁻¹ • (u - p)
  have hv : v ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right]
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases h : ‖u - p‖ = 0
    · simp [h]
    rw [inv_mul_cancel₀ h]
  have hs : support S v ≤ inner ℝ v p := by
    apply support_le hne
    intro z hz
    rw [← sub_nonpos, ← inner_sub_right]
    unfold v
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hp.inner_le_zero hc hz)
  refine ⟨v, hv, le_antisymm (upper v hv) (le_trans ?_ (sub_le_sub_left hs _))⟩
  rw [← inner_sub_right]
  unfold v
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
  by_cases h : ‖u - p‖ = 0
  · simp [h]
  rw [inv_mul_cancel_left₀ h]

/-- Average reward after T rounds. -/
noncomputable def average (z : ℕ → E) (T : ℕ) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ range T, z t

/-- The loss minimized by the OCO player. The book maximizes its negative. -/
noncomputable def dualLoss (S : Set E) (z v : E) : ℝ := support S v - inner ℝ v z

/-- Theorem 13.7. A separating oracle at the current direction gives
nonnegative incurred dual loss. Regret bounds the remaining separation. -/
theorem approach_of_regret [CompleteSpace E] (hne : S.Nonempty) (hk : IsCompact S)
    (hc : Convex ℝ S) {T : ℕ} (hT : 0 < T) {R : ℝ} {w z : ℕ → E}
    (ho : ∀ t < T, inner ℝ (w t) (z t) ≤ support S (w t))
    (hr : ∀ v ∈ closedBall (0 : E) 1,
      ∑ t ∈ range T, (dualLoss S (z t) (w t) - dualLoss S (z t) v) ≤ R) :
    infDist (average z T) S ≤ R / T := by
  obtain ⟨v, hv, he⟩ := (distance_duality hne hk hc (average z T)).1
  have hh : ∑ t ∈ range T, (inner ℝ v (z t) - support S v) ≤ R := by
    refine le_trans (sum_le_sum ?_) (hr v hv)
    intro t ht
    unfold dualLoss
    linarith only [ho t (mem_range.mp ht)]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hh
  dsimp only at he
  rw [← he, average, real_inner_smul_right, inner_sum, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity : 0 < (T : ℝ)), sub_mul, div_mul_cancel₀ _ (by positivity : (T : ℝ) ≠ 0)]
  linarith only [hh]

end LeanOCO.Chapter13
