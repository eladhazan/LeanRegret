module

public import LeanOptimization.OnlineControl.Baseline
public import LeanOptimization.OnlineControl.Learning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

/-!
# Regret and disturbance-action policies in Chapter 6

Use the supremum of individual regret differences, including when one of
the extrema in the definition is not attained. The index Ω ranges over
admissible histories. The policy approximating a comparator is chosen
before that history. Times in this file are numbered from zero.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.ChapterSix

open Finset FiniteMemory

variable {T t h : ℕ} {D G ε γ : ℝ}

/-- Theorem 6.1, taking the supremum over all admissible loss sequences.
The decisions and supporting gradients may vary with the sequence. -/
theorem ogd_worst_case {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x g : Ω → ℕ → E} {f : Ω → ℕ → E → ℝ}
    (run : ∀ ω, IsProjectedRun K T (convexRate D G) (x ω) (g ω))
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (diam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (grad : ∀ ω, ∀ j < T, ‖g ω j‖ ≤ G)
    (supp : ∀ ω, ∀ j < T, ∀ u ∈ K, f ω j (x ω j) + inner ℝ (g ω j) (u - x ω j) ≤ f ω j u) :
    (⨆ ω, (((∑ j ∈ range T, f ω j (x ω j)) -
        (⨅ u : K, ∑ j ∈ range T, f ω j u) : ℝ) : EReal)) ≤
      ((3 / 2 * G * D * Real.sqrt T : ℝ) : EReal) := by
  exact iSup_le fun ω => EReal.coe_le_coe_iff.mpr
    (ogd (run ω) hK hD hG diam (grad ω) (supp ω))

/-- Regret with respect to a class P, written as a single supremum
over histories and comparator policies. -/
noncomputable def regret {Ω P : Type*} (T : ℕ) (alg : Ω → ℕ → ℝ) (cost : Ω → ℕ → P → ℝ) :
    EReal :=
  ⨆ ω, ⨆ p, ((∑ j ∈ range T, (alg ω j - cost ω j p) : ℝ) : EReal)

/-- Lemma 6.3 with the quantifier order and absolute errors of Definition 6.2.
No boundedness of the comparator class or attainment of extrema is needed. -/
theorem transfer_regret {Ω P Q : Type*} (alg : Ω → ℕ → ℝ)
    {a : Ω → ℕ → P → ℝ} {b : Ω → ℕ → Q → ℝ}
    (approx : ∀ q, ∃ p, ∀ ω, (∑ j ∈ range T, |a ω j p - b ω j q|) ≤ ε * T) :
    regret T alg b ≤ regret T alg a + ((ε * T : ℝ) : EReal) := by
  refine iSup_le fun ω => iSup_le fun q => ?_
  obtain ⟨p, hp⟩ := approx q
  have cap : (∑ j ∈ range T, (a ω j p - b ω j q)) ≤ ε * T :=
    (sum_le_sum fun _ _ => le_abs_self _).trans (hp ω)
  have step : (∑ j ∈ range T, (alg ω j - b ω j q)) ≤
      (∑ j ∈ range T, (alg ω j - a ω j p)) + ε * T := by
    rw [sum_sub_distrib] at cap
    rw [sum_sub_distrib, sum_sub_distrib]
    linarith only [cap]
  refine (EReal.coe_le_coe_iff.mpr step).trans ?_
  rw [EReal.coe_add]
  exact add_le_add (le_iSup_of_le ω (le_iSup_of_le p le_rfl)) le_rfl

/-- Exercise 6.1, used in the proof of Theorem 7.2, for arbitrary
fixed comparators and the horizon-dependent step size. -/
theorem tuned_ogd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x g : ℕ → E} {f : ℕ → E → ℝ} {u : E}
    (run : IsProjectedRun K T (fun _ => D / (G * Real.sqrt T)) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hu : u ∈ K) (hd : ‖x 0 - u‖ ≤ D) (grad : ∀ j < T, ‖g j‖ ≤ G)
    (supp : ∀ j < T, f j (x j) + inner ℝ (g j) (u - x j) ≤ f j u) :
    (∑ j ∈ range T, (f j (x j) - f j u)) ≤ G * D * Real.sqrt T := by
  have hs : 0 < D / (G * Real.sqrt T) := by positivity
  refine (fixed_regret run hK hs hu grad supp).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (mul_nonneg (by norm_num) hs.le)) le_rfl).trans ?_
  have hr : 0 < Real.sqrt T := by positivity
  conv_lhs => rhs; lhs; rw [← Real.sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]
  field_simp
  exact le_of_eq (by ring)

/-- The rescaling remark after Lemma 6.3. For each disturbance path,
the two comparator trajectories are fixed while the costs are rescaled.
This holds for both linear and disturbance-action policies. -/
theorem transfer_lipschitz {Ω P Q Y : Type*} [NormedAddCommGroup Y] {L : ℝ}
    (alg : Ω → ℕ → ℝ) (a : Ω → ℕ → P → Y) (b : Ω → ℕ → Q → Y)
    (approx : ∀ q, ∃ p, ∀ ω, ∀ f : ℕ → Y → ℝ,
      (∀ j < T, ∀ x y, |f j x - f j y| ≤ ‖x - y‖) →
      (∑ j ∈ range T, |f j (a ω j p) - f j (b ω j q)|) ≤ ε * T)
    (cost : Ω → ℕ → Y → ℝ) (hL : 0 ≤ L)
    (lip : ∀ ω, ∀ j < T, ∀ x y, |cost ω j x - cost ω j y| ≤ L * ‖x - y‖) :
    regret T alg (fun ω j q => cost ω j (b ω j q)) ≤
      regret T alg (fun ω j p => cost ω j (a ω j p)) + ((L * ε * T : ℝ) : EReal) := by
  apply transfer_regret
  intro q
  obtain ⟨p,hp⟩ := approx q
  refine ⟨p, fun ω => ?_⟩
  rcases hL.eq_or_lt with hz | hpL
  · subst L
    simp only [zero_mul] at lip ⊢
    exact sum_nonpos fun j hj => lip ω j (mem_range.mp hj) _ _
  have normalized := hp ω (fun j y => cost ω j y / L) (by
    intro j hj x y
    rw [← sub_div, abs_div, abs_of_pos hpL, div_le_iff₀ hpL, mul_comm]
    exact lip ω j hj x y)
  simp_rw [← sub_div, abs_div, abs_of_pos hpL] at normalized
  rw [← sum_div, div_le_iff₀ hpL] at normalized
  exact normalized.trans_eq (by ring)

section Dynamics

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Lemma 6.6 and Exercise 6.3 with a coefficient radius independent of
the stability gain. F is the closed-loop sequence A + BK₀, or Aⱼ + BⱼKⱼ. -/
theorem dac_stability {F : ℕ → S →L[ℝ] S} {B : ℕ → U →L[ℝ] S}
    {W : ℕ → S →L[ℝ] U} {x w : ℕ → S} {β r : ℝ}
    (stable : ∀ z : ℕ → S, ‖z 0‖ ≤ 1 →
      (∀ j < t, ‖z (j+1) - F j (z j)‖ ≤ 1) → ‖z t‖ ≤ γ)
    (hβ : 0 ≤ β) (bound : ∀ j < t, ‖B j‖ ≤ β)
    (mass : ∑ i ∈ range h, ‖W i‖ ≤ r) (hw : ∀ j < t, ‖w j‖ ≤ 1)
    (init : ‖x 0‖ ≤ 1)
    (step : ∀ j < t, x (j+1) = F j (x j) + B j (window W w h j) + w j) :
    ‖x t‖ ≤ γ * (1 + β * r) := by
  have hr : 0 ≤ r := (sum_nonneg fun i _ => norm_nonneg (W i)).trans mass
  refine scale_gain stable (by positivity)
    (init.trans (le_add_of_nonneg_right (mul_nonneg hβ hr))) ?_
  intro j hj
  rw [step j hj, add_assoc, add_sub_cancel_left, add_comm (1 : ℝ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hw j hj))
  exact ((B j).le_opNorm _).trans (mul_le_mul (bound j hj)
    (window_bound mass (fun i hi => hw i (lt_trans hi hj))) (norm_nonneg _) hβ)

/-- Lemma 6.8, including the identification of the two state recursions.
The signals u and v denote the original controls before restoring K₀. -/
theorem restore_feedback (A : S →L[ℝ] S) (B : U →L[ℝ] S) (K₀ : S →L[ℝ] U)
    {x z w : ℕ → S} {u v : ℕ → U}
    (hx : ∀ j < T, x (j+1) = (A + B.comp K₀) (x j) + B (u j) + w j)
    (hz : ∀ j < T, z (j+1) = (A + B.comp K₀) (z j) + B (v j) + w j)
    (pair : ∀ j < T, max ‖x j - z j‖ ‖u j - v j‖ ≤ ε) :
    ∀ j < T, x (j+1) = A (x j) + B (K₀ (x j) + u j) + w j ∧
      z (j+1) = A (z j) + B (K₀ (z j) + v j) + w j ∧
      max ‖x j - z j‖ ‖K₀ (x j) + u j - (K₀ (z j) + v j)‖ ≤ (1 + ‖K₀‖) * ε := by
  intro j hj
  rw [fold_feedback, fold_feedback]
  obtain ⟨hs,ha⟩ := max_le_iff.mp (pair j hj)
  exact ⟨hx j hj, hz j hj, move_system K₀ _ _ _ _ hs ha⟩

end Dynamics

variable {S U : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- In an orthonormal basis, the sum of squared column lengths is
the squared Frobenius norm. This gives the operator bound used below. -/
theorem gain_bound {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ S)
    (K : S →L[ℝ] U) (hf : Real.sqrt (∑ i, ‖K (e i)‖ ^ 2) ≤ γ) : ‖K‖ ≤ γ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm ((Real.sqrt_nonneg _).trans hf) ?_
  intro x hx
  calc
    ‖K x‖ = ‖∑ i, e.repr x i • K (e i)‖ := by
      simp_rw [← map_smul, ← map_sum, e.sum_repr]
    _ ≤ ∑ i, ‖e.repr x i‖ * ‖K (e i)‖ := by
      simpa only [norm_smul] using norm_sum_le univ (fun i => e.repr x i • K (e i))
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖e.repr x i‖) (fun i => ‖K (e i)‖)
      rw [← EuclideanSpace.norm_eq, LinearIsometryEquiv.norm_map, hx, one_mul] at h
      exact h.trans hf

/-- The zero-start trajectory under a specified gain and disturbance filter. -/
noncomputable def trajectory (A : S →L[ℝ] S) (B : U →L[ℝ] S) (K : S →L[ℝ] U)
    (W : ℕ → S →L[ℝ] U) (h : ℕ) (w : ℕ → S) : ℕ → S
  | 0 => 0
  | j+1 =>
    let x := trajectory A B K W h w j
    A x + B (K x + window W w h j) + w j

/-- Lemma 6.7 with the cumulative absolute cost error of Definition 6.2.
The coefficients are chosen once, before the disturbances, costs or horizon.
The case L = 1 is the stated definition. -/
theorem dac_approximation {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ S)
    (A : S →L[ℝ] S) (B : U →L[ℝ] S) (K K₀ : S →L[ℝ] U)
    (hg : 1 ≤ γ) (hb : ‖B‖ ≤ γ)
    (hk : Real.sqrt (∑ i, ‖K (e i)‖ ^ 2) ≤ γ)
    (hk₀ : Real.sqrt (∑ i, ‖K₀ (e i)‖ ^ 2) ≤ γ)
    (closed : ∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - (A + B.comp K) (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (base : ∀ n, ∀ y : ℕ → S, ‖y 0‖ ≤ 1 →
      (∀ j < n, ‖y (j+1) - (A + B.comp K₀) (y j)‖ ≤ 1) → ‖y n‖ ≤ γ)
    (he : 0 < ε) (cut : γ * Real.log (4 * γ ^ 6 / ε) ≤ (h : ℝ)) :
    ∃ W : ℕ → S →L[ℝ] U, (∑ i ∈ range h, ‖W i‖) ≤ 2 * γ ^ 3 ∧
      ∀ (T : ℕ) (w : ℕ → S) (cost : ℕ → S → U → ℝ) (L : ℝ), 0 ≤ L →
      (∀ j < T, ‖w j‖ ≤ 1) →
      (∀ j < T, ∀ a b p q, |cost j a p - cost j b q| ≤ L * max ‖a-b‖ ‖p-q‖) →
      let x := trajectory A B K 0 0 w
      let z := trajectory A B K₀ W h w
      (∑ j ∈ range T, |cost j (z j) (K₀ (z j) + window W w h j) -
          cost j (x j) (K (x j))|) ≤ T * (L * ε) := by
  let W := fun i : ℕ => (K - K₀).comp ((A + B.comp K) ^ i)
  have point (w : ℕ → S) (t : ℕ) (hw : ∀ j < t, ‖w j‖ ≤ 1) :
      let x := trajectory A B K 0 0 w
      let z := trajectory A B K₀ W h w
      (∑ i ∈ range h, ‖W i‖) ≤ 2 * γ ^ 3 ∧
      max ‖x t - z t‖ ‖K (x t) - (K₀ (z t) + window W w h t)‖ ≤ ε := by
    refine Baseline.common_baseline A B K K₀ hg hb (gain_bound e K hk) (gain_bound e K₀ hk₀)
      closed (base t) hw ?_ ?_ ?_ ?_ he cut
    · rw [trajectory]
    · intro j
      rw [trajectory]
      simp [window]
    · rw [trajectory]
    · intro j _
      rw [trajectory]
  refine ⟨W, (point 0 0 (by simp)).1, ?_⟩
  intro T w cost L hL hw lip
  apply cost_sum cost hL lip
  intro j hj
  obtain ⟨hs,ha⟩ := max_le_iff.mp (point w j (fun i hi => hw i (hi.trans hj))).2
  exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩

end LeanOptimization.OnlineControl.ChapterSix
