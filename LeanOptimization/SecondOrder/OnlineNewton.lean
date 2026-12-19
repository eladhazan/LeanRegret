module

public import LeanOptimization.SecondOrder.OnlineRun
public import LeanOptimization.FirstOrder.Weighted

/-!
# Online Newton step for exp-concave losses

A one-sided bound on the linearized regret against the comparator
controls curvature. The resulting step has length `1/α + B`, where
`B = GD` suffices under uniform gradient and diameter bounds. We also
derive the original schedule and constants in LeanOCO Chapter 4.
-/

@[expose] public section

namespace LeanOptimization.OnlineNewton

open Matrix Finset LeanOptimization.Adaptive

noncomputable def onsGamma (α G D : ℝ) : ℝ := min (1 / (G * D)) α / 2

noncomputable def onsEpsilon (α G D : ℝ) : ℝ := 1 / ((onsGamma α G D)^2 * D^2)

variable {α G D : ℝ} {T : ℕ}

theorem onsGamma_pos (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) : 0 < onsGamma α G D :=
  div_pos (lt_min (by positivity) ha) (by norm_num)

theorem onsEpsilon_pos (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) :
    0 < onsEpsilon α G D := by
  have := onsGamma_pos ha hG hD
  unfold onsEpsilon
  positivity

theorem onsGamma_scale (α : ℝ) (hG : 0 < G) (hD : 0 < D) :
    2 * onsGamma α G D * (G * D) ≤ 1 := by
  apply (le_div_iff₀ (mul_pos hG hD)).mp
  unfold onsGamma
  linarith only [min_le_left (1 / (G * D)) α]

theorem onsGamma_inv (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) :
    1 / (2 * onsGamma α G D) ≤ 1 / α + G * D := by
  rw [onsGamma, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rcases min_choice (1 / (G * D)) α with h | h
  · rw [h, one_div, one_div, inv_inv]
    exact le_add_of_nonneg_left (by positivity)
  · rw [h]
    exact le_add_of_nonneg_right (by positivity)

private theorem log_budget (ha : 0 < α) (hG : 0 < G) (hD : 0 < D) (hT : 4 ≤ T)
    {n : ℝ} (hn : 1 ≤ n) :
    1 + n * Real.log (1 + T * G^2 / onsEpsilon α G D) ≤ 2 * n * Real.log T := by
  have ht : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hfour : 1 ≤ Real.log (T : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < 4) ht)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hg := onsGamma_pos ha hG hD
  have he := onsEpsilon_pos ha hG hD
  have hs : (2 * onsGamma α G D * (G * D))^2 ≤ 1^2 :=
    pow_le_pow_left₀ (by positivity) (onsGamma_scale α hG hD) 2
  have harg : 1 + T * G^2 / onsEpsilon α G D ≤ T := by
    rw [onsEpsilon, div_div_eq_mul_div, div_one]
    linarith only [ht, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) T)]
  have hm := Real.log_le_log (by positivity) harg
  have hn' : 0 ≤ n := by linarith
  linarith only [one_le_mul_of_one_le_of_one_le hn hfour, mul_le_mul_of_nonneg_left hm hn']

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)}
variable {A : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ} {u : ι → ℝ}
variable {f : ℕ → (ι → ℝ) → ℝ}

section Harmonic

variable {γ ε B : ℝ}

/-- The reciprocal is the step size `1 / α + B`. -/
noncomputable def curvature (α B : ℝ) : ℝ := α / (1 + α * B)

theorem curvature_pos (ha : 0 < α) (hb : 0 ≤ B) : 0 < curvature α B := by
  unfold curvature
  positivity

theorem Run.regret_exp (r : Run K γ T x g A) (hK : Convex ℝ K)
    (ha : 0 < α) (hγ : 0 < γ) (hB : 0 ≤ B) (had : γ * (1 + α * B) ≤ α)
    (hu : u ∈ K) (hf : ∀ t < T, ExpConcaveOn K α (f t))
    (hs : ∀ t < T, ∀ z ∈ K, f t (x t) + g t ⬝ᵥ (z - x t) ≤ f t z)
    (hb : ∀ t < T, g t ⬝ᵥ (x t - u) ≤ B) :
    2 * γ * (∑ t ∈ range T, (f t (x t) - f t u)) + γ^2 * energy (A T) (x T - u) +
      (∑ t ∈ range T, leverage A g t ^ 2) / 2 ≤
      γ^2 * energy (A 0) (x 0 - u) + (Real.log (A T).det - Real.log (A 0).det) := by
  refine r.regret_logdet hK hγ hu ?_
  intro t ht
  have hx : x t ∈ K := by
    cases t with
    | zero => exact r.start
    | succ t => exact (r.project t (Nat.le_of_succ_le ht)).mem
  refine lower_of_tangent ((hf t ht).tangent_of_subgradient hx hu ha (hs t ht)) hB ?_ ha had
  rw [← neg_sub (x t) u, dotProduct_neg, neg_le_neg_iff]
  exact hb t ht

variable [Nonempty ι]

/-- Data-dependent regret with curvature `α / (1 + αGD)`. This needs a
bound on the distance to one comparator at the plays. The dimension in
the logarithm is retained, including for a single round. -/
theorem IsONSRun.regret_harmonic
    (r : IsONSRun K (curvature α (G*D)) (1 / (curvature α (G*D)^2 * D^2)) T x g A)
    (hK : Convex ℝ K) (ha : 0 < α) (hG : 0 < G) (hD : 0 < D)
    (hu : u ∈ K) (h0 : (x 0 - u) ⬝ᵥ (x 0 - u) ≤ D^2)
    (hd : ∀ t < T, (x t - u) ⬝ᵥ (x t - u) ≤ D^2)
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G^2)
    (hf : ∀ t < T, ExpConcaveOn K α (f t))
    (hs : ∀ t < T, ∀ z ∈ K, f t (x t) + g t ⬝ᵥ (z - x t) ≤ f t z) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (1 / α + G * D) / 2 * (1 + (Fintype.card ι : ℝ) *
        Real.log (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) /
          ((Fintype.card ι : ℝ) * (1 / (curvature α (G*D)^2 * D^2))))) := by
  have hp := curvature_pos ha (mul_pos hG hD).le
  have he : 0 < 1 / (curvature α (G*D)^2 * D^2) := by positivity
  have h := r.regret_le_potential (f := f) hK hp he hu (by
    intro t ht
    have hx := r.mem t ht.le
    refine lower_of_tangent ((hf t ht).tangent_of_subgradient hx hu ha (hs t ht))
      (show 0 ≤ G*D by positivity) ?_ ha ?_
    · rw [← neg_sub (x t) u, dotProduct_neg, neg_le_neg_iff]
      exact (le_abs_self _).trans (dot_bound hG hD (hg t ht) (hd t ht))
    · exact (div_mul_cancel₀ α (by positivity : 1 + α*(G*D) ≠ 0)).le)
  have hinit : curvature α (G*D)^2 * (1 / (curvature α (G*D)^2 * D^2)) * D^2 = 1 := by
    field_simp
  rw [show (1 / α + G * D) / 2 = (2 * curvature α (G*D))⁻¹ by
        unfold curvature
        field_simp, le_inv_mul_iff₀ (by positivity)]
  exact h.trans (add_le_add (le_trans
    (mul_le_mul_of_nonneg_left h0 (by positivity)) hinit.le)
    (ons_leverage_sum_data he r.initial r.update))

end Harmonic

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
        (1 + ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t)) := by
  have hp := onsGamma_pos ha hG hD
  have he := onsEpsilon_pos ha hG hD
  have hc : 2 * onsGamma α G D ≤ α := by
    unfold onsGamma
    linarith only [min_le_right (1 / (G * D)) α]
  have h := run.regret_le_potential (f := f) hK hp he hu (by
    intro t ht
    have hx := run.mem t ht.le
    exact expConcave_lower_of_subgradient (hf t ht) hx hu (hsub t ht)
      (dot_bound hG hD (hg t ht) (hd _ hu _ hx)) hp hc (onsGamma_scale α hG hD))
  have hinit : onsGamma α G D ^ 2 * onsEpsilon α G D * D ^ 2 = 1 := by
    unfold onsEpsilon
    field_simp
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  exact h.trans (add_le_add (le_trans
    (mul_le_mul_of_nonneg_left (hd _ run.start _ hu) (by positivity)) hinit.le) le_rfl)

variable [Nonempty ι]

/-- A version using the sum of the realized squared gradient norms. -/
theorem IsONSRun.regret_le_data_of_subgradient (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) * (1 + (Fintype.card ι : ℝ) *
        Real.log (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) /
          ((Fintype.card ι : ℝ) * onsEpsilon α G D))) := by
  have hp := onsGamma_pos ha hG hD
  exact (run.regret_le_leverage_of_subgradient hK ha hG hD hd hg hf hsub hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ons_leverage_sum_data
      (onsEpsilon_pos ha hG hD) run.initial run.update)) (by positivity))

/-- Theorem 4.5 against every feasible comparator. -/
theorem IsONSRun.regret_le_of_subgradient (hT : 4 ≤ T) (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T := by
  have hp := onsGamma_pos ha hG hD
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hl := ons_leverage_sum (onsEpsilon_pos ha hG hD) run.initial run.update hg
  have hb := (add_le_add (le_refl (1 : ℝ)) hl).trans (log_budget ha hG hD hT hn)
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hlog := Real.log_nonneg ht
  refine (run.regret_le_leverage_of_subgradient hK ha hG hD hd hg hf hsub hu).trans ?_
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (2 * onsGamma α G D))).trans ?_
  refine (mul_le_mul_of_nonneg_right (onsGamma_inv ha hG hD) (by positivity)).trans_eq ?_
  ring

/-- The book's best-in-hindsight form, using an infimum to allow any domain. -/
theorem IsONSRun.regret_le_best_of_subgradient (hT : 4 ≤ T) :
    (∑ t ∈ range T, f t (x t)) - (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T := by
  exact regret_inf ⟨_, run.start⟩ fun _ hu =>
    run.regret_le_of_subgradient hK ha hG hD hd hg hf hsub hT hu

end Subgradients

variable (hgrad : ∀ t < T, ∀ z ∈ K,
    HasDerivAt (fun a : ℝ => f t (x t + a • (z - x t))) (g t ⬝ᵥ (z - x t)) 0)

include run hK ha hG hD hd hg hf hgrad

/-- Directional derivative version of `IsONSRun.regret_le_leverage_of_subgradient`. -/
theorem IsONSRun.regret_le_leverage (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) *
        (1 + ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t)) :=
  run.regret_le_leverage_of_subgradient hK ha hG hD hd hg hf
    (fun t ht z hz => (hf t ht).support_of_deriv (run.mem t ht.le) hz ha (hgrad t ht z hz)) hu

variable [Nonempty ι]

/-- Directional derivative version of `IsONSRun.regret_le_data_of_subgradient`. -/
theorem IsONSRun.regret_le_data (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      1 / (2 * onsGamma α G D) * (1 + (Fintype.card ι : ℝ) *
        Real.log (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) /
          ((Fintype.card ι : ℝ) * onsEpsilon α G D))) :=
  run.regret_le_data_of_subgradient hK ha hG hD hd hg hf
    (fun t ht z hz => (hf t ht).support_of_deriv (run.mem t ht.le) hz ha (hgrad t ht z hz)) hu

/-- Directional derivative version of `IsONSRun.regret_le_of_subgradient`. -/
theorem IsONSRun.regret_le (hT : 4 ≤ T) (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T :=
  run.regret_le_of_subgradient hK ha hG hD hd hg hf
    (fun t ht z hz => (hf t ht).support_of_deriv (run.mem t ht.le) hz ha (hgrad t ht z hz)) hT hu

/-- Directional derivative version of `IsONSRun.regret_le_best_of_subgradient`. -/
theorem IsONSRun.regret_le_best (hT : 4 ≤ T) :
    (∑ t ∈ range T, f t (x t)) - (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      2 * (1 / α + G * D) * (Fintype.card ι : ℝ) * Real.log T :=
  run.regret_le_best_of_subgradient hK ha hG hD hd hg hf
    (fun t ht z hz => (hf t ht).support_of_deriv (run.mem t ht.le) hz ha (hgrad t ht z hz)) hT

end Tuned

end LeanOptimization.OnlineNewton
