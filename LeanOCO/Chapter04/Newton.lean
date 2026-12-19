module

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
    ℕ → (ι → ℝ) × Matrix ι ι ℝ
  | 0 => (x₀, ε • 1)
  | t + 1 =>
    let s := ons proj grad x₀ γ ε t
    let d := grad t s.1
    let M := s.2 + vecMulVec d d
    (proj M (s.1 - γ⁻¹ • (M⁻¹ *ᵥ d)), M)

/-- Algorithm 12 with the weighted projection defined by minimization. -/
structure IsONSRun (K : Set (ι → ℝ)) (γ ε : ℝ) (T : ℕ)
    (x g : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ) : Prop where
  start : x 0 ∈ K
  initial : A 0 = ε • (1 : Matrix ι ι ℝ)
  update : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)
  project : ∀ t < T, IsWeightedProjection K (A (t+1))
    (x t - γ⁻¹ • ((A (t+1))⁻¹ *ᵥ g t)) (x (t+1))

/-- Algorithm 12 supplies the shared trajectory without choosing a new projection. -/
theorem IsONSRun.onlineNewton (run : IsONSRun K γ ε T x g A) :
    LeanOptimization.OnlineNewton.IsONSRun K γ ε T x g A :=
  ⟨run.start, run.initial, run.update, fun t ht => (run.project t ht).adaptive⟩

theorem ons_isRun {proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ)}
    (hp : ∀ H y, IsWeightedProjection K H y (proj H y))
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) {x₀ : ι → ℝ} (hx : x₀ ∈ K)
    (γ ε : ℝ) (T : ℕ) :
    let s := ons proj grad x₀ γ ε
    IsONSRun K γ ε T (fun t => (s t).1) (fun t => grad t (s t).1) (fun t => (s t).2) := by
  dsimp only
  constructor
  · simpa only [ons] using hx
  · rw [ons]
  · intro t _
    rw [ons]
  · intro t _
    rw [ons]
    exact hp _ _

theorem exists_onsRun (hc : IsCompact K) {x₀ : ι → ℝ} (hx : x₀ ∈ K)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (γ ε : ℝ) (T : ℕ) :
    ∃ x A, x 0 = x₀ ∧ IsONSRun K γ ε T x (fun t => grad t (x t)) A := by
  choose proj hp using exists_weightedProjection hc ⟨x₀, hx⟩
  let s := ons proj grad x₀ γ ε
  exact ⟨fun t => (s t).1, fun t => (s t).2, by simp only [s, ons],
    ons_isRun hp grad hx γ ε T⟩

theorem IsONSRun.mem (run : IsONSRun K γ ε T x g A) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t + 1, ht => (run.project t ht).mem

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
