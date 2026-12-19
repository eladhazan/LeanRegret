module

public import LeanOptimization.Adaptive.Full

/-!
# Diagonal and full-matrix AdaGrad

The diagonal formulation adapted from LeanOCO Chapter 5 has a coordinatewise
diameter hypothesis. Embedding it as a metric run allows both algorithms to
use the same projection and regret proof without a dimension factor.
-/

@[expose] public section

namespace LeanOptimization.Adaptive

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- Diagonal of the square root of the diagonal accumulated squared gradients. -/
noncomputable def diagScale (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  Real.sqrt (∑ s ∈ range t, g s i ^ 2)

/-- Trace of the diagonal matrix after `t` gradients. -/
noncomputable def diagTrace (g : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ i, diagScale g t i

/-- Squared distance in a diagonal metric, possibly degenerate. -/
noncomputable def diagDistSq (h a b : ι → ℝ) : ℝ :=
  ∑ i, h i * (a i - b i) ^ 2

/-- Unprojected update. Lean's division by zero agrees here with setting
the inverse of an unused coordinate to zero. -/
noncomputable def diagStep (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (a : ι → ℝ) : ι → ℝ :=
  fun i => a i - η * g t i / diagScale g (t + 1) i

/-- The diagonal branch of Algorithm 19 with exact weighted projection. -/
structure IsDiagRun (K : Set (ι → ℝ)) (η : ℝ) (T : ℕ) (x g : ℕ → ι → ℝ) : Prop where
  mem : ∀ t ≤ T, x t ∈ K
  project : ∀ t < T, ∀ u ∈ K,
    diagDistSq (diagScale g (t + 1)) (x (t + 1)) (diagStep η g t (x t)) ≤
    diagDistSq (diagScale g (t + 1)) u (diagStep η g t (x t))

variable {K : Set (ι → ℝ)} {η D : ℝ} {T : ℕ} {x g : ℕ → ι → ℝ} {u : ι → ℝ}
  {f : ℕ → (ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem diagScale_nonneg (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) : 0 ≤ diagScale g t i :=
  Real.sqrt_nonneg _

omit [Fintype ι] in
theorem diagScale_sq (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    diagScale g t i ^ 2 = ∑ s ∈ range t, g s i ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [Fintype ι] in
@[simp] theorem diagScale_zero (g : ℕ → ι → ℝ) (i : ι) : diagScale g 0 i = 0 := by
  simp [diagScale]

@[simp] theorem diagTrace_zero (g : ℕ → ι → ℝ) : diagTrace g 0 = 0 := by
  simp [diagTrace]

omit [Fintype ι] in
theorem diagScale_succ_sq (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    diagScale g (t + 1) i ^ 2 = diagScale g t i ^ 2 + g t i ^ 2 := by
  rw [diagScale_sq, diagScale_sq, sum_range_succ]

omit [Fintype ι] in
theorem diagScale_le_succ (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    diagScale g t i ≤ diagScale g (t + 1) i := by
  rw [← sq_le_sq₀ (diagScale_nonneg _ _ _) (diagScale_nonneg _ _ _), diagScale_succ_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [Fintype ι] in
theorem grad_zero_of_diagScale_zero (t : ℕ) (i : ι) (h : diagScale g (t + 1) i = 0) :
    g t i = 0 := by
  have he := diagScale_succ_sq g t i
  rw [h] at he
  nlinarith only [he, sq_nonneg (diagScale g t i), sq_nonneg (g t i)]

/-- Canonical solution of the diagonal system, set to zero in unused coordinates. -/
noncomputable def diagDirection (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  g t i / diagScale g (t + 1) i

theorem diagonal_energy [DecidableEq ι] (h a b : ι → ℝ) :
    energy (diagonal h) (a - b) = diagDistSq h b a := by
  simp only [energy, dotProduct, mulVec_diagonal, Pi.sub_apply, diagDistSq]
  apply sum_congr rfl
  intro i _
  ring

/-- Every minimizing diagonal projection is a metric projection. -/
theorem IsDiagRun.toMetricRun [DecidableEq ι] (run : IsDiagRun K η T x g) :
    IsMetricRun K η T x g (fun t => diagonal (diagScale g t)) (diagDirection g) := by
  refine ⟨run.mem _ (Nat.zero_le T), fun t _ => PosSemidef.diagonal (diagScale_nonneg g t),
    ?_, ?_, ?_⟩
  · rw [show diagScale g 0 = (fun _ => 0) by funext i; exact diagScale_zero _ _, diagonal_zero]
  · intro t _
    funext i
    rw [mulVec_diagonal, diagDirection]
    by_cases h : diagScale g (t + 1) i = 0
    · simp [h, grad_zero_of_diagScale_zero t i h]
    · exact mul_div_cancel₀ _ h
  · intro t ht
    refine ⟨run.mem _ ht, fun a ha => ?_⟩
    have hstep : x t - η • diagDirection g t = diagStep η g t (x t) := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagDirection, diagStep, mul_div_assoc]
    rw [diagonal_energy, diagonal_energy, hstep]
    exact run.project t ht a ha

/-- The local energy certificate needs no positivity assumption on the history. -/
theorem diag_energy (g : ℕ → ι → ℝ) (t : ℕ) :
    g t ⬝ᵥ diagDirection g t ≤ 2 * (diagTrace g (t + 1) - diagTrace g t) := by
  simp only [dotProduct, diagDirection, ← mul_div_assoc, ← sq]
  unfold diagTrace
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rcases (diagScale_nonneg g (t+1) i).eq_or_lt with h | h
  · rw [← h, div_zero]
    linarith only [h, diagScale_le_succ g t i]
  · apply (div_le_iff₀ h).mpr
    linarith only [diagScale_succ_sq g t i, sq_nonneg (diagScale g (t+1) i - diagScale g t i)]

theorem IsDiagRun.drift_step [DecidableEq ι] (run : IsDiagRun K η T x g)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K) (t : ℕ) (ht : t < T) :
    drift (fun s => diagonal (diagScale g s)) x u t ≤
      D ^ 2 * (diagTrace g (t + 1) - diagTrace g t) := by
  rw [drift, diagonal_energy, diagonal_energy]
  unfold diagDistSq diagTrace
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sub_mul, mul_comm (D ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (diagScale_le_succ g t i))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hd _ hu _ (run.mem t ht.le) i) _

theorem IsDiagRun.regret_le (run : IsDiagRun K η T x g) (hK : Convex ℝ K) (hη : 0 < η)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (η + D ^ 2 / (2 * η)) * diagTrace g T := by
  classical
  have he (t : ℕ) (_ : t < T) :
      g t ⬝ᵥ diagDirection g t ≤ 2 * ((diagonal (diagScale g (t+1))).trace -
        (diagonal (diagScale g t)).trace) := by
    rw [trace_diagonal, trace_diagonal]
    exact diag_energy g t
  have h := run.toMetricRun.regret_le (D := D) he (fun t ht => by
    rw [trace_diagonal, trace_diagonal]
    exact run.drift_step hd hu t ht) hK hη hu (f := f) hsub
  rw [trace_diagonal] at h
  exact h

theorem IsDiagRun.regret_le_tuned (run : IsDiagRun K (D / Real.sqrt 2) T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ Real.sqrt 2 * D * diagTrace g T := by
  refine (run.regret_le hK (by positivity) hd hu hsub).trans_eq ?_
  rw [tuned_coefficient hD]

theorem IsDiagRun.regret_le_diameter (run : IsDiagRun K D T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * D * diagTrace g T := by
  refine (run.regret_le hK hD hd hu hsub).trans_eq ?_
  rw [diameter_coefficient hD]

end LeanOptimization.Adaptive
