module

public import LeanOCO.Chapter13.Approach
public import LeanOCO.Chapter06.Explore

/-!
# Finite payoff tables and the scope of the characterization

Definition 13.1 and the hypotheses of Theorem 13.4 and Lemma 13.6.
-/

@[expose] public section

namespace LeanOCO.Chapter13

open Metric Finset Filter LeanOCO.Chapter06.Explore
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n : ℕ}

/-- Definition 13.1. Independent mixed strategies on a finite payoff table. -/
noncomputable def mixed (U : Fin n → Fin m → E) (x : Point n) (y : Point m) : E :=
  ∑ i, ∑ j, (x i * y j) • U i j

theorem simplex_compact (n : ℕ) : IsCompact (simplex n) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Point n) 1) simplex_closed ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, one_pow, ← hx.2]
  apply sum_le_sum
  intro i _
  have hi : x i ≤ 1 := (single_le_sum (f := fun j => x j)
    (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2
  rw [sq]
  exact mul_le_of_le_one_left (hx.1 i) hi

/-- The expected reward of a matrix game satisfies all the game
hypotheses, with no regularity assumption on the finite table. -/
theorem mixed_game [NeZero n] [NeZero m] (U : Fin n → Fin m → E) :
    IsGame (simplex n) (simplex m) (mixed U) where
  row := ⟨_,uniform_mem⟩
  col := ⟨_,uniform_mem⟩
  row_compact := simplex_compact _
  col_compact := simplex_compact _
  row_convex := simplex_convex
  col_convex := simplex_convex
  continuous := by
    apply Continuous.continuousOn
    unfold Function.uncurry mixed
    fun_prop
  affine_row := by
    intro x _ x' _ y _ a b _ _ _
    simp only [mixed, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      add_smul, sum_add_distrib, Finset.smul_sum, smul_smul]
  affine_col := by
    intro y _ y' _ x _ a b _ _ _
    simp only [mixed, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      add_smul, sum_add_distrib, Finset.smul_sum, smul_smul]
    simp only [mul_left_comm]

/-- The proof of Lemma 13.6 cannot demand a single row that hits the
target for all columns. The affine game x-y already rules that out. -/
theorem no_common_response :
    Responsive (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1) (fun x y => x-y) {0} ∧
    ∀ x : ℝ, ∃ y ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ)/2 ≤ infDist (x-y) {0} := by
  refine ⟨fun y hy => ⟨y,hy,by simp⟩, ?_⟩
  intro x
  by_cases hx : 1/2 ≤ x
  · exact ⟨0,by simp,by simpa [Real.dist_eq] using hx.trans (le_abs_self x)⟩
  · refine ⟨1,by simp,?_⟩
    rw [infDist_singleton, Real.dist_eq, sub_zero]
    linarith only [hx,neg_le_abs (x-1)]

/-- Binary matching game. The expectation is the difference of the
probabilities of playing action zero. -/
noncomputable def matching (i j : Fin 2) : ℝ :=
  (if i = 0 then 1 else 0) - (if j = 0 then 1 else 0)

theorem mixed_matching {x y : Point 2} (hx : x ∈ simplex 2) (hy : y ∈ simplex 2) :
    mixed matching x y = x 0 - y 0 := by
  have hx' := hx.2
  have hy' := hy.2
  simp only [Fin.sum_univ_two] at hx' hy'
  simp [mixed,matching,Fin.sum_univ_two]
  linarith only [congrArg (fun r : ℝ => r * y 0) hx', congrArg (fun r : ℝ => x 0 * r) hy']

/-- Exercise 13.1. The target is approachable, yet every fixed mixed
row misses by at least 1/2 against some pure column. -/
theorem approachable_no_common_row :
    Approachable (simplex 2) (simplex 2) (mixed matching) {0} ∧
      ∀ x ∈ simplex 2, ∃ j, (1 : ℝ)/2 ≤ infDist (mixed matching x (arm j)) {0} := by
  constructor
  · apply (blackwell (mixed_game matching) (Set.singleton_nonempty (0 : ℝ))
      isCompact_singleton (convex_singleton _)).2
    intro y hy
    exact ⟨y,hy,by simp [mixed_matching hy hy]⟩
  · intro x hx
    by_cases h : 1/2 ≤ x 0
    · refine ⟨1,?_⟩
      rw [mixed_matching hx (arm_mem 1), infDist_singleton, Real.dist_eq]
      simpa [arm,PiLp.single_apply] using h.trans (le_abs_self (x 0))
    · refine ⟨0,?_⟩
      rw [mixed_matching hx (arm_mem 0), infDist_singleton, Real.dist_eq]
      simpa [arm,PiLp.single_apply] using show (1 : ℝ)/2 ≤ |x 0 - 1| by
        linarith only [h,neg_le_abs (x 0 - 1)]

namespace Counterexample

local notation "I" => Set.Icc (0 : ℝ) 1

/-- The counterexample uses a continuous loss but no separate affinity. -/
noncomputable def payoff (x y : ℝ) : ℝ := (x-y)^2

/-- The squared-error example still satisfies Definition 13.2. -/
theorem generalized : GeneralizedGame I I payoff where
  row := ⟨0, by simp⟩
  col := ⟨0, by simp⟩
  row_compact := isCompact_Icc
  col_compact := isCompact_Icc
  row_convex := convex_Icc _ _
  col_convex := convex_Icc _ _

private noncomputable def far (x : ℝ) : ℝ := if x < 1/2 then 1 else 0

private theorem far_mem (x : ℝ) : far x ∈ I := by
  unfold far
  split <;> simp

private theorem far_le (x : ℝ) : 1/4 ≤ payoff x (far x) := by
  unfold payoff far
  split
  · next hx => nlinarith [sq_nonneg (x-1/2)]
  · next hx => nlinarith [sq_nonneg (x-1/2)]

/-- A fixed sequence built recursively from a given causal policy. -/
private noncomputable def defeat (a : (ℕ → ℝ) → ℕ → ℝ) (t : ℕ) : ℝ :=
  far (a (fun s => if _h : s < t then defeat a s else 0) t)
termination_by t

/-- The hypotheses of Definition 13.2 alone do not imply sufficiency
in Theorem 13.4 and the forward direction of Lemma 13.6. -/
theorem squared_error :
    Responsive I I payoff {0} ∧ ¬ Separable I I payoff {0} ∧
      ¬ Approachable I I payoff {0} := by
  refine ⟨fun y hy => ⟨y,hy,by simp [payoff]⟩, ?_, ?_⟩
  · intro hs
    obtain ⟨x, _, h⟩ := hs 1 (by simp [mem_closedBall])
    have hh := h (far x) (far_mem x)
    have hzero : support ({0} : Set ℝ) 1 ≤ 0 := support_le (by simp) (by simp)
    simp only [Real.inner_apply, one_mul] at hh
    linarith only [hh,hzero,far_le x]
  · rintro ⟨a,ha,hA⟩
    have hh (t : ℕ) : defeat a t = far (a (defeat a) t) := by
      conv_lhs => rw [defeat]
      congr 1
      apply ha
      intro s hs
      simp only [dite_eq_left hs]
    have hmem (t : ℕ) : defeat a t ∈ I := by rw [hh t]; exact far_mem _
    have ht := (hA (defeat a) hmem).2
    have hlim : (1 : ℝ)/4 ≤ 0 := by
      apply ge_of_tendsto ht
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [infDist_singleton, Real.dist_eq, sub_zero]
      refine le_trans ?_ (le_abs_self _)
      rw [average, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < (T : ℝ))]
      have hsum : ∑ _ ∈ range T, (1 : ℝ) / 4 = 1/4 * (T : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      rw [← hsum]
      apply sum_le_sum
      intro t _
      conv_rhs => arg 2; rw [hh t]
      exact far_le _
    norm_num at hlim

end Counterexample

end LeanOCO.Chapter13
