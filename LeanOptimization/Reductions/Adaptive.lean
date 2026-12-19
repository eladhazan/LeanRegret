module

public import LeanOptimization.Adaptive.AdaGrad
public import LeanOptimization.Reductions.Oracle

/-!
# Stochastic AdaGrad with data-dependent bounds

Both algorithms use the same scalar comparison. The expected trace retains
the realized geometry of each run. No uniform bound on the gradients is
needed when the scalar quantities below are integrable.
-/

@[expose] public section

namespace LeanOptimization.Adaptive

open MeasureTheory Matrix Finset

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- A comparator-specific oracle model. Here `d` supports the objective and
`g` is the observed direction. Only the error paired with the displacement
must be centered. Feasibility is supplied separately by the algorithm. -/
structure OracleModel (P : Measure Ω) (K : Set (ι → ℝ)) (T : ℕ)
    (x g d : Ω → ℕ → ι → ℝ) (f : (ι → ℝ) → ℝ) (u : ι → ℝ) : Prop where
  convex : ConvexOn ℝ K f
  horizon : 0 < T
  member : u ∈ K
  support : ∀ᵐ ω ∂P, ∀ t < T, f (x ω t) + d ω t ⬝ᵥ (u - x ω t) ≤ f u
  output : Integrable (fun ω => f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x ω t)) P
  error : ∀ t < T, Integrable (fun ω => (g ω t - d ω t) ⬝ᵥ (x ω t - u)) P
  centered : ∀ t < T, (∫ ω, (g ω t - d ω t) ⬝ᵥ (x ω t - u) ∂P) = 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {K : Set (ι → ℝ)}
    {T : ℕ} {D : ℝ} {x g d : Ω → ℕ → ι → ℝ} {f : (ι → ℝ) → ℝ} {u : ι → ℝ}

/-- Convert a linear regret inequality with random scale into an expected gap. -/
theorem OracleModel.transfer (h : OracleModel P K T x g d f u) {C : ℝ} {scale : Ω → ℝ}
    (hx : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, (g ω t ⬝ᵥ x ω t - g ω t ⬝ᵥ u) ≤ C * scale ω)
    (hi : Integrable scale P) :
    (∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x ω t) ∂P) - f u ≤
      C * (∫ ω, scale ω ∂P) / T := by
  rw [← integral_const_mul]
  refine Oracle.uniform (score := fun ω t => g ω t ⬝ᵥ x ω t - g ω t ⬝ᵥ u)
    (err := fun ω t => (g ω t - d ω t) ⬝ᵥ (x ω t - u))
    h.convex h.horizon hx ?_ hr h.output h.error h.centered (hi.const_mul C)
  filter_upwards [h.support] with ω hs
  intro t ht
  have q := hs t ht
  simp only [sub_dotProduct, dotProduct_sub] at q ⊢
  linarith only [q]

/-- Stochastic full-matrix AdaGrad. The trace is that of the PSD square
root of the accumulated outer products, including singular cases. -/
theorem OracleModel.full (h : OracleModel P K T x g d f u)
    {S : Ω → ℕ → Matrix ι ι ℝ} {v : Ω → ℕ → ι → ℝ}
    (run : ∀ᵐ ω ∂P, IsFullRun K (D / Real.sqrt 2) T (x ω) (g ω) (S ω) (v ω))
    (hD : 0 < D) (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2)
    (hi : Integrable (fun ω => (S ω T).trace) P) :
    (∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x ω t) ∂P) - f u ≤
      Real.sqrt 2 * D * (∫ ω, (S ω T).trace ∂P) / T := by
  refine h.transfer (run.mono fun _ r t ht => r.mem t ht.le) ?_ hi
  filter_upwards [run] with ω r
  refine r.regret_le_tuned (f := fun t z => g ω t ⬝ᵥ z) h.convex.1 hD hd h.member ?_
  intro t _
  rw [dotProduct_sub]
  exact le_of_eq (by ring)

/-- Stochastic diagonal AdaGrad, with a coordinatewise diameter and the
sum of the realized coordinate norms. -/
theorem OracleModel.diagonal (h : OracleModel P K T x g d f u)
    (run : ∀ᵐ ω ∂P, IsDiagRun K (D / Real.sqrt 2) T (x ω) (g ω))
    (hD : 0 < D) (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D)
    (hi : Integrable (fun ω => diagTrace (g ω) T) P) :
    (∫ ω, f ((T : ℝ)⁻¹ • ∑ t ∈ range T, x ω t) ∂P) - f u ≤
      Real.sqrt 2 * D * (∫ ω, diagTrace (g ω) T ∂P) / T := by
  refine h.transfer (run.mono fun _ r t ht => r.mem t ht.le) ?_ hi
  filter_upwards [run] with ω r
  refine r.regret_le_tuned (f := fun t z => g ω t ⬝ᵥ z) h.convex.1 hD hd h.member ?_
  intro t _
  change g ω t ⬝ᵥ x ω t + g ω t ⬝ᵥ (u - x ω t) ≤ g ω t ⬝ᵥ u
  rw [dotProduct_sub]
  exact le_of_eq (by ring)

end LeanOptimization.Adaptive
