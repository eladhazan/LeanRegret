module

public import LeanOptimization.SecondOrder.LogDet

/-!
# Online Newton step with a general positive definite prior

The rank-one update precedes the solve and the projection. The same
projected step as in AdaGrad controls displacement in the updated metric.
The quadratic part of the loss model then cancels the rank-one change.
Adapted from LeanOCO Chapter 4.
-/

@[expose] public section

namespace LeanOptimization.OnlineNewton

open Matrix Finset LeanOptimization.Adaptive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Set (ι → ℝ)} {A : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ}
variable {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ} {γ ε α G D : ℝ} {T : ℕ}

omit [DecidableEq ι] in
theorem energy_update (M : Matrix ι ι ℝ) (v w : ι → ℝ) :
    energy (M + vecMulVec v v) w = energy M w + (v ⬝ᵥ w)^2 := by
  have he : vecMulVec v v *ᵥ w = (v ⬝ᵥ w) • v := by
    ext i
    rw [vecMulVec_mulVec]
    change v i * (v ⬝ᵥ w) = (v ⬝ᵥ w) * v i
    exact mul_comm _ _
  rw [energy, add_mulVec, he, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, sq, energy]

omit [DecidableEq ι] in
theorem dot_bound {v w : ι → ℝ} (hG : 0 < G) (hD : 0 < D)
    (hv : v ⬝ᵥ v ≤ G^2) (hw : w ⬝ᵥ w ≤ D^2) : |v ⬝ᵥ w| ≤ G * D := by
  have h : (v ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ v w
  have hn : 0 ≤ w ⬝ᵥ w := by
    unfold dotProduct
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_pos hG hD).le, sq_abs, mul_pow]
  exact h.trans (mul_le_mul hv hw hn (sq_nonneg _))

/-- The algorithm only needs its initial point, its rank-one updates and
its projection rule. The prior can be any positive definite matrix. -/
structure Run (K : Set (ι → ℝ)) (γ : ℝ) (T : ℕ)
    (x g : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ) : Prop where
  start : x 0 ∈ K
  initial : (A 0).PosDef
  update : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)
  project : ∀ t < T, IsWeightedProjection K (A (t+1))
    (x t - γ⁻¹ • ((A (t+1))⁻¹ *ᵥ g t)) (x (t+1))

/-- The rank-one term cancels the curvature in Lemma 4.3. -/
theorem Run.one_step (run : Run K γ T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hu : u ∈ K)
    {t : ℕ} (ht : t < T)
    (hl : f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (f t (x t) - f t u) ≤
      γ^2 * energy (A t) (x t - u) - γ^2 * energy (A (t+1)) (x (t+1) - u) +
        g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) := by
  have hm := posDef run.initial run.update (t+1) ht
  have hi : A (t+1) *ᵥ ((A (t+1))⁻¹ *ᵥ g t) = g t := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hm.isUnit), one_mulVec]
  have he := (run.project t ht).step hm.posSemidef hK hu hi
  rw [show energy (A (t+1)) (x t - u) = energy (A t) (x t - u) +
    (g t ⬝ᵥ (x t - u))^2 by rw [run.update t ht, energy_update]] at he
  field_simp at he
  linarith only [he, mul_le_mul_of_nonneg_left hl hγ.le]

/-- The cumulative estimate for a fixed comparator, with terminal energy. -/
theorem Run.potential (run : Run K γ T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hu : u ∈ K)
    (hl : ∀ t < T, f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (∑ t ∈ range T, (f t (x t) - f t u)) + γ^2 * energy (A T) (x T - u) ≤
      γ^2 * energy (A 0) (x 0 - u) + ∑ t ∈ range T, leverage A g t := by
  have h := sum_le_sum (s := range T) fun t ht =>
    run.one_step hK hγ hu (mem_range.mp ht) (hl t (mem_range.mp ht))
  rw [← mul_sum, sum_add_distrib, sum_range_sub' (fun t => γ^2 * energy (A t) (x t - u))] at h
  unfold leverage
  linarith only [h]

/-- General-prior regret with a squared-leverage correction. The estimate
does not require a dimension, gradient or diameter bound. -/
theorem Run.regret_logdet (run : Run K γ T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hu : u ∈ K)
    (hl : ∀ t < T, f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (∑ t ∈ range T, (f t (x t) - f t u)) + γ^2 * energy (A T) (x T - u) +
      (∑ t ∈ range T, leverage A g t ^ 2) / 2 ≤
      γ^2 * energy (A 0) (x 0 - u) + (Real.log (A T).det - Real.log (A 0).det) := by
  linarith only [run.potential hK hγ hu hl, leverage_sum_corrected run.initial run.update]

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

theorem IsONSRun.toRun (run : IsONSRun K γ ε T x g A) (hε : 0 < ε) : Run K γ T x g A :=
  ⟨run.start, by rw [run.initial]; exact PosDef.one.smul hε, run.update, run.project⟩

/-- The rank-one term cancels the curvature in Lemma 4.3. -/
theorem IsONSRun.one_step (run : IsONSRun K γ ε T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hε : 0 < ε) (hu : u ∈ K)
    {t : ℕ} (ht : t < T)
    (hl : f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (f t (x t) - f t u) ≤
      γ^2 * energy (A t) (x t - u) - γ^2 * energy (A (t+1)) (x (t+1) - u) +
        g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) := by
  exact (run.toRun hε).one_step hK hγ hu ht hl

/-- A parameter-free form of Lemma 4.6 before specializing ε and γ. -/
theorem IsONSRun.regret_le_potential (run : IsONSRun K γ ε T x g A)
    (hK : Convex ℝ K) (hγ : 0 < γ) (hε : 0 < ε) (hu : u ∈ K)
    (hl : ∀ t < T, f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - γ / 2 * (g t ⬝ᵥ (x t - u))^2) :
    2 * γ * (∑ t ∈ range T, (f t (x t) - f t u)) ≤
      γ^2 * ε * ((x 0 - u) ⬝ᵥ (x 0 - u)) +
        ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) := by
  have h := (run.toRun hε).potential hK hγ hu hl
  have hn := energy_nonneg (ons_posDef hε run.initial run.update T le_rfl).posSemidef (x T - u)
  have h' := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg γ) hn)).trans h
  rw [run.initial, energy, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc] at h'
  exact h'

end LeanOptimization.OnlineNewton
