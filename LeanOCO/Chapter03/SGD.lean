module

meta import LeanOCO.BookAliases

public import LeanOCO.Chapter03.OGD
public import LeanOptimization.FirstOrder.Uniform

/-!
# Stochastic gradient descent on a finite sample space

Algorithm 9 and Theorem 3.4 in Hazan, *Introduction to Online Convex
Optimization*, §3.4 (arXiv:1909.05207v3).

An outcome specifies an entire trajectory. The oracle is unbiased conditional
on the point queried. Only the expected squared norm of the noisy gradient
is bounded, so the proof retains the realized squared norm until averaging.
-/

@[expose] public section

namespace LeanOCO.Chapter03

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {D G : ℝ} {u : E} {f : E → ℝ}

/-- Algorithm 9 returns the average of the plays before the updates. -/
noncomputable def sgdAverage (T : ℕ) (x : ℕ → E) : E :=
  LeanOptimization.uniformAverage T x

run_cmd LeanOCO.bookAliases `LeanOptimization.uniformAverage `LeanOCO.Chapter03.sgdAverage [`eq_1]

/-- Run Algorithm 8 with a realized noisy oracle and return the average. -/
noncomputable def sgd (proj : E → E) (x₀ : E) (η : ℕ → ℝ)
    (oracle : ℕ → E → E) (T : ℕ) : E :=
  sgdAverage T (ogd proj x₀ η oracle)

theorem sgdAverage_mem {x : ℕ → E} (hK : Convex ℝ K)
    (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) : sgdAverage T x ∈ K := by
  exact LeanOptimization.uniformAverage_mem hK hT hx

/-- The output of Algorithm 9 is feasible for every realized oracle. -/
theorem sgd_mem {proj : E → E} (hp : ∀ y, LeanOCO.Chapter02.IsProjection K y (proj y))
    {x₀ : E} (h₀ : x₀ ∈ K) (hK : Convex ℝ K) (hT : 0 < T)
    (η : ℕ → ℝ) (oracle : ℕ → E → E) : sgd proj x₀ η oracle T ∈ K :=
  sgdAverage_mem hK hT (fun t ht => (ogd_isRun hp h₀ T η oracle).mem t ht.le)

theorem jensen_gap {x : ℕ → E} (hf : ConvexOn ℝ K f)
    (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) (z : E) :
    T * (f (sgdAverage T x) - f z) ≤ ∑ t ∈ range T, (f (x t) - f z) := by
  exact LeanOptimization.uniformAverage_gap hf hT hx z

/-- Pathwise OGD for linearized losses, retaining every squared oracle norm. -/
theorem IsOGDRun.linear_second_moment {x g : ℕ → E}
    (run : IsOGDRun K T (ogdRate D G) x g) (hK : Convex ℝ K)
    (hD : 0 < D) (hG : 0 < G) (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hu : u ∈ K) :
    2 * (∑ t ∈ range T, inner ℝ (g t) (x t - u)) ≤
      D * G * Real.sqrt T + ∑ t ∈ range T, ogdRate D G t * ‖g t‖ ^ 2 := by
  have h := run.projected.convex_observed hK hD hG hu
    (fun t ht => hd _ (run.mem t ht.le) u hu)
  simp only [div_mul_eq_mul_div, ← sum_div] at h
  unfold ogdRate
  linarith only [h]

theorem sum_steps_le (hD : 0 < D) (hG : 0 < G) (T : ℕ) :
    (∑ t ∈ range T, ogdRate D G t * G ^ 2) ≤ 2 * D * G * Real.sqrt T := by
  have h := LeanOptimization.convex_budget hD hG T
  simp only [div_mul_eq_mul_div, ← sum_div] at h
  unfold ogdRate
  linarith only [h]

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {x g : Ω → ℕ → E}

/-- On each set of outcomes having the same query `z`, the total weighted
oracle error is zero. This also handles zero-probability queries. -/
def UnbiasedAt (p : Ω → ℝ) (X Y : Ω → E) (grad : E → E) : Prop := by
  classical
  exact ∀ z : E, (∑ ω with X ω = z, p ω • (Y ω - grad z)) = 0

/-- Conditional unbiasedness allows testing against any function of the query. -/
theorem UnbiasedAt.pairing {X Y : Ω → E} {grad : E → E}
    (h : UnbiasedAt p X Y grad) (v : E → E) :
    (∑ ω, p ω * inner ℝ (grad (X ω)) (v (X ω))) =
      ∑ ω, p ω * inner ℝ (Y ω) (v (X ω)) := by
  classical
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem X)]
  refine sum_eq_zero fun z _ => ?_
  calc
    _ = -inner ℝ (∑ ω with X ω = z, p ω • (Y ω - grad z)) (v z) := by
      rw [sum_inner, ← sum_neg_distrib]
      apply sum_congr rfl
      intro ω hω
      rw [(mem_filter.mp hω).2, real_inner_smul_left, inner_sub_left]
      ring
    _ = 0 := by rw [h z, inner_zero_left, neg_zero]

private theorem expected_sum (p : Ω → ℝ) (T : ℕ) (a : Ω → ℕ → ℝ) :
    (∑ ω, p ω * ∑ t ∈ range T, a ω t) = ∑ t ∈ range T, ∑ ω, p ω * a ω t := by
  simp_rw [mul_sum]
  exact sum_comm

/-- Linearized regret in expectation. The hypothesis on `g` bounds its
second moment in each round and permits arbitrarily large individual draws. -/
theorem expected_linear_regret (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (run : ∀ ω, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hg : ∀ t < T, ∑ ω, p ω * ‖g ω t‖ ^ 2 ≤ G ^ 2) (hu : u ∈ K) :
    2 * (∑ ω, p ω * ∑ t ∈ range T, inner ℝ (g ω t) (x ω t - u)) ≤
      3 * D * G * Real.sqrt T := by
  have hcost : (∑ ω, p ω * ∑ t ∈ range T, ogdRate D G t * ‖g ω t‖ ^ 2) ≤
      2 * D * G * Real.sqrt T := by
    rw [expected_sum p T (fun ω t => ogdRate D G t * ‖g ω t‖ ^ 2)]
    apply le_trans _ (sum_steps_le hD hG T)
    refine sum_le_sum fun t ht => ?_
    have hη : 0 ≤ ogdRate D G t := by unfold ogdRate LeanOptimization.convexRate; positivity
    calc
      _ = ogdRate D G t * ∑ ω, p ω * ‖g ω t‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg t (mem_range.mp ht)) hη
  calc
    _ = ∑ ω, p ω * (2 * ∑ t ∈ range T, inner ℝ (g ω t) (x ω t - u)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ ω, p ω * (D * G * Real.sqrt T +
        ∑ t ∈ range T, ogdRate D G t * ‖g ω t‖ ^ 2) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        ((run ω).linear_second_moment hK hD hG hd hu) (hp ω)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, hp1, one_mul]
      linarith only [hcost]

/-- Theorem 3.4 on a finite sample space. The statement compares the
expected value at the average play to any fixed feasible decision. -/
theorem sgd_bound (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (run : ∀ ω, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    {grad : E → E}
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, UnbiasedAt p (fun ω => x ω t) (fun ω => g ω t) grad)
    (hg : ∀ t < T, ∑ ω, p ω * ‖g ω t‖ ^ 2 ≤ G ^ 2) (hu : u ∈ K) :
    ∑ ω, p ω * f (sgdAverage T (x ω)) ≤ f u + 3 * G * D / (2 * Real.sqrt T) := by
  have hlin : (T : ℝ) * ((∑ ω, p ω * f (sgdAverage T (x ω))) - f u) ≤
      ∑ ω, p ω * ∑ t ∈ range T, inner ℝ (g ω t) (x ω t - u) := by
    calc
      _ = ∑ ω, p ω * (T * (f (sgdAverage T (x ω)) - f u)) := by
        simp_rw [mul_left_comm (p _) (T : ℝ), ← mul_sum, mul_sub]
        rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, mul_sub]
      _ ≤ ∑ ω, p ω * ∑ t ∈ range T, (f (x ω t) - f u) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (jensen_gap (x := x ω) hf hT (fun t ht => (run ω).mem t ht.le) u) (hp ω)
      _ ≤ ∑ ω, p ω * ∑ t ∈ range T, inner ℝ (g ω t) (x ω t - u) := by
        rw [expected_sum p T (fun ω t => f (x ω t) - f u),
          expected_sum p T (fun ω t => inner ℝ (g ω t) (x ω t - u))]
        refine sum_le_sum fun t ht => ?_
        apply le_trans _ ((hunb t (mem_range.mp ht)).pairing (fun y => y - u)).le
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        have hs := hsub (x ω t) ((run ω).mem t (mem_range.mp ht).le) u hu
        rw [show u - x ω t = -(x ω t - u) by abel, inner_neg_right] at hs
        linarith only [hs]
  have hr := expected_linear_regret hp hp1 run hf.1 hD hG hd hg hu
  have hc : (T : ℝ) * (3 * G * D / (2 * Real.sqrt T)) = 3 / 2 * D * G * Real.sqrt T := by
    field_simp
    rw [Real.sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (T : ℝ) by positivity)
  rw [mul_add, hc]
  linarith only [hlin, hr]

/-- The best fixed decision version of Theorem 3.4. No minimizer need be chosen. -/
theorem sgd_bound_best (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (run : ∀ ω, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    {grad : E → E}
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, UnbiasedAt p (fun ω => x ω t) (fun ω => g ω t) grad)
    (hg : ∀ t < T, ∑ ω, p ω * ‖g ω t‖ ^ 2 ≤ G ^ 2) :
    ∑ ω, p ω * f (sgdAverage T (x ω)) ≤
      (⨅ z : K, f z.val) + 3 * G * D / (2 * Real.sqrt T) := by
  have hne : Nonempty Ω := by
    by_contra! h
    simp at hp1
  obtain ⟨ω⟩ := hne
  let _ : Nonempty K := ⟨⟨x ω 0, (run ω).start⟩⟩
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro z
  exact sub_le_iff_le_add.mpr (sgd_bound hp hp1 run hf hD hG hT hd hsub hunb hg z.property)

end LeanOCO.Chapter03
