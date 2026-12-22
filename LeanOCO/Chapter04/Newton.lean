module

meta import LeanOCO.BookAliases

public import LeanOptimization.SecondOrder.OnlineRun
public import LeanOCO.Chapter04.WeightedProjection
public import LeanOCO.Chapter04.Determinant
public import LeanOCO.Chapter04.ExpConcave

/-!
# Algorithm 12, online Newton step

Hazan, *Introduction to Online Convex Optimization*, §4.4. Index zero
represents the initial play. The rank-one update precedes both the inverse
and the projection. Every bound applies to each feasible comparator.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Set (ι → ℝ)} {A : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ}
variable {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {γ ε α G D : ℝ} {T : ℕ}

/-- The algorithm as a recursion on the play and the current matrix. -/
noncomputable def ons (proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ))
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (γ ε : ℝ) :
    ℕ → (ι → ℝ) × Matrix ι ι ℝ :=
  LeanOptimization.OnlineNewton.ons proj grad x₀ γ ε

run_cmd
  bookAliases `LeanOptimization.OnlineNewton.ons `LeanOCO.Chapter04.ons
    [`match_1, `eq_1, `eq_2, `eq_def]

/-- Algorithm 12 with the weighted projection defined by minimization. -/
abbrev IsONSRun (K : Set (ι → ℝ)) (γ ε : ℝ) (T : ℕ)
    (x g : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ) : Prop :=
  LeanOptimization.OnlineNewton.IsONSRun K γ ε T x g A

run_cmd
  bookAliases `LeanOptimization.OnlineNewton.IsONSRun `LeanOCO.Chapter04.IsONSRun
    [`mk, `start, `initial, `update, `project, `rec, `recOn, `casesOn]
    [(`LeanOptimization.Adaptive.IsWeightedProjection, `LeanOCO.IsWeightedProjection)]

/-- Algorithm 12 supplies the shared trajectory without choosing a new projection. -/
theorem IsONSRun.onlineNewton (run : IsONSRun K γ ε T x g A) :
    LeanOptimization.OnlineNewton.IsONSRun K γ ε T x g A :=
  run

theorem ons_isRun {proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ)}
    (hp : ∀ H y, IsWeightedProjection K H y (proj H y))
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {x₀ : ι → ℝ} (hx : x₀ ∈ K)
    (γ ε : ℝ) (T : ℕ) :
    let s := ons proj grad x₀ γ ε
    IsONSRun K γ ε T (fun t => (s t).1) (fun t => grad t (s t).1) (fun t => (s t).2) :=
  LeanOptimization.OnlineNewton.ons_isRun hp grad hx γ ε T

theorem exists_onsRun (hc : IsCompact K) {x₀ : ι → ℝ} (hx : x₀ ∈ K)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (T : ℕ) :
    ∃ x A, x 0 = x₀ ∧ IsONSRun K γ ε T x (fun t => grad t (x t)) A :=
  LeanOptimization.OnlineNewton.exists_onsRun hc hx grad γ ε T

theorem IsONSRun.mem (run : IsONSRun K γ ε T x g A) : ∀ t ≤ T, x t ∈ K :=
  run.onlineNewton.mem

omit [DecidableEq ι] in
theorem energy_update (M : Matrix ι ι ℝ) (v w : ι → ℝ) :
    energy (M + vecMulVec v v) w = energy M w + (v ⬝ᵥ w)^2 :=
  LeanOptimization.OnlineNewton.energy_update M v w

omit [DecidableEq ι] in
theorem dot_bound {v w : ι → ℝ} (hG : 0 < G) (hD : 0 < D)
    (hv : v ⬝ᵥ v ≤ G^2) (hw : w ⬝ᵥ w ≤ D^2) : |v ⬝ᵥ w| ≤ G * D :=
  LeanOptimization.OnlineNewton.dot_bound hG hD hv hw

/-- The rank-one term cancels the curvature in Lemma 4.3. -/
theorem IsONSRun.one_step (run : IsONSRun K γ ε T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hε : 0 < ε) (hu : u ∈ K)
    {t : ℕ} (ht : t < T)
    (hl : f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (f t (x t) - f t u) ≤
      γ^2 * energy (A t) (x t - u) - γ^2 * energy (A (t+1)) (x (t+1) - u) +
        g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) :=
  run.onlineNewton.one_step hK hγ hε hu ht hl

/-- A parameter-free form of Lemma 4.6 before specializing ε and γ. -/
theorem IsONSRun.regret_le_potential (run : IsONSRun K γ ε T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hε : 0 < ε) (hu : u ∈ K)
    (hl : ∀ t < T, f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (∑ t ∈ range T, (f t (x t) - f t u)) ≤
      γ^2 * ε * ((x 0 - u) ⬝ᵥ (x 0 - u)) +
        ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) :=
  run.onlineNewton.regret_le_potential hK hγ hε hu hl

end LeanOCO.Chapter04
