module

public import LeanOptimization.FirstOrder.Convex

/-!
# Comparator transfer and prediction

Hazan and Singh, *Introduction to Online Control*, §§6, 9 and 11.
All comparisons are pathwise. The same argument can be applied to each
realized sequence before taking a worst case. The infimum form requires
no compactness or tie breaking.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl
open Finset

variable {T : ℕ} {R G D ε : ℝ}

/-- Lemma 6.3, for each comparator with an aggregate cost approximation.
The approximating comparator is fixed across all rounds. -/
theorem transfer {P : Type*} {alg target : ℕ → ℝ} {cost : ℕ → P → ℝ}
    (reg : ∀ p, (∑ t ∈ range T, (alg t - cost t p)) ≤ R)
    (approx : ∃ p, (∑ t ∈ range T, (cost t p - target t)) ≤ T * ε) :
    (∑ t ∈ range T, (alg t - target t)) ≤ R + T * ε := by
  obtain ⟨p,h⟩ := approx
  have h₁ := reg p
  rw [sum_sub_distrib] at h₁ h ⊢
  linarith only [h₁, h]

/-- Absolute cost approximation as in Definition 6.2. -/
theorem transfer_abs {P : Type*} {alg target : ℕ → ℝ} {cost : ℕ → P → ℝ}
    (reg : ∀ p, (∑ t ∈ range T, (alg t - cost t p)) ≤ R)
    (approx : ∃ p, (∑ t ∈ range T, |cost t p - target t|) ≤ T * ε) :
    (∑ t ∈ range T, (alg t - target t)) ≤ R + T * ε := by
  obtain ⟨p,h⟩ := approx
  exact transfer reg ⟨p, (sum_le_sum fun _ _ => le_abs_self _).trans h⟩

/-- Lemma 9.2, approximation in prediction norm before applying the loss. -/
theorem prediction_transfer {Y P : Type*} [NormedAddCommGroup Y]
    {alg target : ℕ → Y} {pred : ℕ → P → Y} {cost : ℕ → Y → ℝ}
    (hG : 0 ≤ G)
    (lip : ∀ t < T, ∀ p, cost t (pred t p) - cost t (target t) ≤ G * ‖pred t p - target t‖)
    (reg : ∀ p, (∑ t ∈ range T, (cost t (alg t) - cost t (pred t p))) ≤ R)
    (approx : ∃ p, (∑ t ∈ range T, ‖pred t p - target t‖) ≤ T * ε) :
    (∑ t ∈ range T, (cost t (alg t) - cost t (target t))) ≤ R + G * ε * T := by
  obtain ⟨p,h⟩ := approx
  rw [mul_comm (G * ε)]
  refine transfer (alg := fun t => cost t (alg t)) (cost := fun t q => cost t (pred t q))
    (target := fun t => cost t (target t)) reg ⟨p, ?_⟩
  calc
    _ ≤ ∑ t ∈ range T, G * ‖pred t p - target t‖ :=
      sum_le_sum fun t ht => lip t (mem_range.mp ht) p
    _ ≤ _ := by
      rw [← mul_sum, mul_left_comm (T : ℝ)]
      exact mul_le_mul_of_nonneg_left h hG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {x g : ℕ → E} {f : ℕ → E → ℝ}

/-- Theorem 6.1 with the original time-varying learning rate. -/
theorem ogd (run : IsProjectedRun K T (convexRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (diam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (grad : ∀ t < T, ‖g t‖ ≤ G)
    (supp : ∀ t < T, ∀ u ∈ K, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    (∑ t ∈ range T, f t (x t)) - (⨅ u : K, ∑ t ∈ range T, f t u) ≤
      3 / 2 * G * D * Real.sqrt T := by
  apply regret_inf ⟨x 0,run.mem 0 (Nat.zero_le _)⟩
  intro u hu
  exact run.convex_regret hK hD hG hu
    (fun t ht => diam _ (run.mem t ht.le) _ hu) grad (fun t ht => supp t ht u hu)

/-- Corollary 9.7. The history used by each predictor is fixed when the
parameter varies. This works for any feature map and supporting oracle. -/
theorem prediction_regret {Y : Type*} (pred : ℕ → E → Y) (cost : ℕ → Y → ℝ)
    (run : IsProjectedRun K T (convexRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (diam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (grad : ∀ t < T, ‖g t‖ ≤ G)
    (supp : ∀ t < T, ∀ u ∈ K, cost t (pred t (x t)) + inner ℝ (g t) (u - x t) ≤
      cost t (pred t u)) :
    (∑ t ∈ range T, cost t (pred t (x t))) - (⨅ u : K, ∑ t ∈ range T, cost t (pred t u)) ≤
      2 * G * D * Real.sqrt T := by
  refine (ogd (f := fun t m => cost t (pred t m)) run hK hD hG diam grad supp).trans ?_
  linarith only [show 0 ≤ G * D * Real.sqrt T by positivity]

/-- Theorem 11.5 for the scalar filter bank. The features can depend on the
observed history. The support inequality for squared loss is derived here. -/
theorem filter_regret (z : ℕ → E) (y : ℕ → ℝ)
    (run : IsProjectedRun K T (convexRate D G) x
      (fun t => (2 * (inner ℝ (z t) (x t) - y t)) • z t))
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (diam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (grad : ∀ t < T, ‖(2 * (inner ℝ (z t) (x t) - y t)) • z t‖ ≤ G) :
    (∑ t ∈ range T, (y t - inner ℝ (z t) (x t)) ^ 2) -
      (⨅ u : K, ∑ t ∈ range T, (y t - inner ℝ (z t) (u : E)) ^ 2) ≤
      2 * G * D * Real.sqrt T := by
  refine prediction_regret (fun t m => inner ℝ (z t) m) (fun t q => (y t - q)^2)
    run hK hD hG diam grad ?_
  intro t _ u _
  rw [real_inner_smul_left, inner_sub_right]
  linarith only [sq_nonneg (inner ℝ (z t) u - inner ℝ (z t) (x t))]

end LeanOptimization.OnlineControl
