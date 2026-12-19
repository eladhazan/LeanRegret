module

public import LeanOptimization.Adaptive.Benchmark
public import LeanOCO.Chapter05.Full
public import LeanOCO.Chapter05.DiagonalOpt

/-!
# Optimization for Machine Learning · Chapter 6

The full and diagonal runs are LeanOCO's Algorithm 19. Time zero is the
first decision. In a full run, `G t` is the positive semidefinite root
after t gradients, and `v t` is any solution of `G (t+1) *ᵥ v t = g t`.
All these solutions have the same dual cost. In both fixed benchmarks
each gradient must belong to the range of the candidate metric.
-/

@[expose] public section

namespace LeanOptML.Chapter06

open LeanOCO.Chapter05 Matrix Finset

variable {ι : Type*} [Fintype ι]

section Matrices

variable {S C P B H V : Matrix ι ι ℝ}

/-- Proposition 6.1. Take S = √A, C = √(A-B) and P = S⁺. Any positive
semidefinite generalized inverse of S works, including in the singular case. -/
theorem trace_increment [DecidableEq ι] (hs : S.PosSemidef) (hc : C.PosSemidef)
    (hp : P.PosSemidef) (hsp : S * P * S = S)
    (hb : B.PosSemidef) (he : S * S - C * C = B) :
    2 * C.trace + (P * B).trace ≤ 2 * S.trace := by
  exact LeanOptimization.Adaptive.trace_increment hs hc hp hsp hb he

/-- For A = S², solving H V = S expresses the range condition. The
quadratic cost is exactly tr(H⁺ A) for any generalized inverse P of H. -/
theorem solved_cost (hs : S.PosSemidef) (hh : H.PosSemidef)
    (hv : H * V = S) (hp : H * P * H = H) :
    (P * (S * S)).trace = (Vᴴ * H * V).trace := by
  exact LeanOptimization.Adaptive.solved_cost hs hh hv hp

/-- Proposition 6.2. The normalized root attains the minimum, whose
value is tr(S)². If S = 0 then Lean's total inverse gives the zero optimizer. -/
theorem trace_optimum [DecidableEq ι] (hs : S.PosSemidef) :
    let M := (S.trace)⁻¹ • S
    M.PosSemidef ∧ M.trace ≤ 1 ∧
    (∃ W : Matrix ι ι ℝ, M * W = S ∧ (Wᴴ * M * W).trace = S.trace ^ 2) ∧
    ∀ H V : Matrix ι ι ℝ, H.PosSemidef → H.trace ≤ 1 → H * V = S →
      S.trace ^ 2 ≤ (Vᴴ * H * V).trace := by
  exact LeanOptimization.Adaptive.trace_optimum hs

end Matrices

section Runs

variable {K : Set (ι → ℝ)} {D η : ℝ} {T : ℕ} {x g v : ℕ → ι → ℝ}
  {G : ℕ → Matrix ι ι ℝ} {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ}

section Full

variable [DecidableEq ι]

/-- Corollary 6.4. The optimum is attained. Its square root is the
trace of the terminal metric, also when the gradients span a proper subspace. -/
theorem full_benchmark (run : IsFullRun K η T x g G v) :
    IsLeast (fullDualCosts g T) ((G T).trace ^ 2) ∧
    Real.sqrt (sInf (fullDualCosts g T)) = (G T).trace :=
  ⟨full_cost_minimum (run.psd T le_rfl) (run.square T le_rfl),
   full_trace_eq_sqrt_min (run.psd T le_rfl) (run.square T le_rfl)⟩

/-- Lemma 6.6. The second inequality of the lemma is an equality.
The witness w solves all the systems in the terminal metric. -/
theorem full_energy (run : IsFullRun K η T x g G v) :
    ∃ w : ℕ → ι → ℝ, (∀ t < T, G T *ᵥ w t = g t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ v t) ≤ 2 * (∑ t ∈ range T, g t ⬝ᵥ w t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ w t) = (G T).trace := by
  obtain ⟨w, hw, he⟩ := exists_full_solve (run.psd T le_rfl) (run.square T le_rfl)
  refine ⟨w, hw, ?_, he⟩
  rw [he]
  exact run.energy_sum_le

omit [DecidableEq ι] in
/-- Lemma 6.7. The change in metric is charged against the diameter. -/
theorem metric_drift (run : IsFullRun K η T x g G v)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K) :
    (∑ t ∈ range T, fullDrift G x u t) ≤ D ^ 2 * (G T).trace :=
  run.drift_le hd hu

/-- Lemma 6.5. At η = D the trace coefficient 3/2 suffices. -/
theorem full_regret_trace (run : IsFullRun K D T x g G v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * D * (G T).trace :=
  (run.regret_le_diameter hK hD hd hu hsub).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hD.le)
      (run.psd T le_rfl).trace_nonneg)

/-- Theorem 6.3. Algorithm 9 with the diameter step size, compared with
the best fixed full metric for the observed gradients. -/
theorem full_adagrad (run : IsFullRun K D T x g G v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * D * Real.sqrt (sInf (fullDualCosts g T)) := by
  rw [(full_benchmark run).2]
  exact full_regret_trace run hK hD hd hu hsub

end Full

/-- Theorem 6.8. Algorithm 10 uses the coordinatewise diameter D.
The benchmark is the attained minimum over diagonal matrices. -/
theorem diagonal_adagrad (run : IsDiagRun K D T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * D * Real.sqrt (diagFixedMinimum g T) :=
  (run.regret_le_optimal_diameter hK hD hd hu hsub).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hD.le)
      (Real.sqrt_nonneg _))

end Runs

end LeanOptML.Chapter06
