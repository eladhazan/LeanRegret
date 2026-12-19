module

public import LeanOptimization.SecondOrder.OnlineNewton
public import LeanOCO.Chapter04.Newton

/-!
# Theorem 4.5 and Lemma 4.6

The parameters below are exactly those of §4.4. The proof first gives a
data-dependent result at every horizon. The book's bound follows for
T ≥ 4, including the one-dimensional case.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open Matrix Finset

noncomputable def onsGamma (α G D : ℝ) : ℝ := min (1 / (G * D)) α / 2

noncomputable def onsEpsilon (α G D : ℝ) : ℝ := 1 / ((onsGamma α G D)^2 * D^2)

variable {α G D : ℝ} {T : ℕ}

theorem onsGamma_pos (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) : 0 < onsGamma α G D :=
  div_pos (lt_min (by positivity) ha) (by norm_num)

theorem onsEpsilon_pos (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) :
    0 < onsEpsilon α G D := by
  have := onsGamma_pos ha hG hD
  rw [onsEpsilon]
  positivity

theorem onsGamma_scale (α : ℝ) (hG : 0 < G) (hD : 0 < D) :
    2 * onsGamma α G D * (G * D) ≤ 1 :=
  LeanOptimization.OnlineNewton.onsGamma_scale α hG hD

theorem onsGamma_inv (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) :
    1 / (2 * onsGamma α G D) ≤ 1 / α + G * D := by
  rw [onsGamma, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rcases min_choice (1 / (G * D)) α with h | h
  · rw [h, one_div, one_div, inv_inv]
    exact le_add_of_nonneg_left (by positivity)
  · rw [h]
    exact le_add_of_nonneg_right (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}
variable {A : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ} {u : ι → ℝ}
variable {f : ℕ → (ι → ℝ) → ℝ}

section Tuned

variable (run : IsONSRun K (onsGamma α G D) (onsEpsilon α G D) T x g A)
  (hK : Convex ℝ K) (ha : 0 < α) (hG : 0 < G) (hD : 0 < D)
  (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D^2)
  (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G^2)
  (hf : ∀ t < T, ExpConcaveOn K α (f t))

section Subgradients

variable (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + g t ⬝ᵥ (z - x t) ≤ f t z)

include run hK ha hG hD hd hg hf hsub

/-- Lemma 4.6, with the smaller factor 1/(2γ) retained. -/
theorem IsONSRun.regret_le_leverage_of_subgradient (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) *
        (1 + ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t)) :=
  run.onlineNewton.regret_le_leverage_of_subgradient hK ha hG hD hd hg hf hsub hu

variable [Nonempty ι]

/-- A version using the sum of the realized squared gradient norms. -/
theorem IsONSRun.regret_le_data_of_subgradient (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) * (1 + (Fintype.card ι : ℝ) *
        Real.log (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) /
          ((Fintype.card ι : ℝ) * onsEpsilon α G D))) :=
  run.onlineNewton.regret_le_data_of_subgradient hK ha hG hD hd hg hf hsub hu

/-- Theorem 4.5 against every feasible comparator. -/
theorem IsONSRun.regret_le_of_subgradient (hT : 4 ≤ T) (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T :=
  run.onlineNewton.regret_le_of_subgradient hK ha hG hD hd hg hf hsub hT hu

/-- The book's best-in-hindsight form, using an infimum to allow any domain. -/
theorem IsONSRun.regret_le_best_of_subgradient (hT : 4 ≤ T) :
    (∑ t ∈ range T, f t (x t)) - (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T :=
  run.onlineNewton.regret_le_best_of_subgradient hK ha hG hD hd hg hf hsub hT

end Subgradients

variable (hgrad : ∀ t < T, ∀ z ∈ K,
    HasDerivAt (fun a : ℝ => f t (x t + a • (z - x t))) (g t ⬝ᵥ (z - x t)) 0)

include run hK ha hG hD hd hg hf hgrad

/-- Directional derivative version of `IsONSRun.regret_le_leverage_of_subgradient`. -/
theorem IsONSRun.regret_le_leverage (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) *
        (1 + ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t)) :=
  run.onlineNewton.regret_le_leverage hK ha hG hD hd hg hf hgrad hu

variable [Nonempty ι]

/-- Directional derivative version of `IsONSRun.regret_le_data_of_subgradient`. -/
theorem IsONSRun.regret_le_data (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) * (1 + (Fintype.card ι : ℝ) *
        Real.log (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) /
          ((Fintype.card ι : ℝ) * onsEpsilon α G D))) :=
  run.onlineNewton.regret_le_data hK ha hG hD hd hg hf hgrad hu

/-- Directional derivative version of `IsONSRun.regret_le_of_subgradient`. -/
theorem IsONSRun.regret_le (hT : 4 ≤ T) (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T :=
  run.onlineNewton.regret_le hK ha hG hD hd hg hf hgrad hT hu

/-- Directional derivative version of `IsONSRun.regret_le_best_of_subgradient`. -/
theorem IsONSRun.regret_le_best (hT : 4 ≤ T) :
    (∑ t ∈ range T, f t (x t)) - (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T :=
  run.onlineNewton.regret_le_best hK ha hG hD hd hg hf hgrad hT

end Tuned

end LeanOCO.Chapter04
