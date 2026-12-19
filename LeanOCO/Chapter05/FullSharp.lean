module

public import LeanOCO.Chapter05.FullExample
public import LeanOCO.Chapter05.DiagonalSharp

/-!
# Sharp constants for full-matrix AdaGrad

The one-dimensional lower bounds for the diagonal algorithm transfer
without loss. For η = ρD, the best uniform constant multiplying D times
the root optimal dual cost is exactly ρ + 1/(2ρ).
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Matrix Finset

/-- Uniform guarantee for full-matrix AdaGrad at a fixed normalized rate. -/
def IsFullCoefficient (ρ c : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)} {T : ℕ} {D : ℝ}
    {x g : ℕ → ι → ℝ} {S : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ},
    IsFullRun K (ρ * D) T x g S v → Convex ℝ K → 0 < D →
    (∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) → u ∈ K →
    (∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) →
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ c * D * Real.sqrt (sInf (fullDualCosts g T))

/-- The upper bound in arbitrary dimension and a matching interval example. -/
theorem full_best_coefficient {ρ : ℝ} (hρ : 0 < ρ) :
    IsLeast {c | IsFullCoefficient ρ c} (ρ + 1 / (2 * ρ)) := by
  constructor
  · intro ι _ _ K T D x g S v u f run hK hD hd hu hsub
    rw [full_trace_eq_sqrt_min (run.psd T le_rfl) (run.square T le_rfl)]
    refine (run.regret_le hK (by positivity) hd hu hsub).trans_eq ?_
    congr 1
    field_simp
  · intro c hc
    change IsFullCoefficient ρ c at hc
    by_contra! h
    obtain ⟨T, x, g, run, _, _, hgap⟩ := diag_constant_sharp hρ h
    have hK : Convex ℝ DiagonalSharp.domain :=
      fun _ hx _ hy _ _ ha hb hab => convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    have hd : ∀ a ∈ DiagonalSharp.domain, ∀ b ∈ DiagonalSharp.domain,
        (a - b) ⬝ᵥ (a - b) ≤ (1 : ℝ) ^ 2 := by
      intro a ha b hb
      change a () ∈ Set.Icc (0 : ℝ) 1 at ha
      change b () ∈ Set.Icc (0 : ℝ) 1 at hb
      have hdist : |a () - b ()| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩
      have hs := pow_le_pow_left₀ (abs_nonneg _) hdist 2
      rw [sq_abs] at hs
      simpa [dotProduct, sq] using hs
    have hrun : IsDiagRun DiagonalSharp.domain (ρ * 1) T x g := by simpa using run
    have hsub : ∀ t < T, g t () * x t () + g t ⬝ᵥ (0 - x t) ≤ g t () * 0 :=
      fun t _ => by simp [dotProduct]
    have hup := hc (f := fun t z => g t () * z ()) (u := 0)
      (diag_to_full hrun) hK zero_lt_one hd (by simp [DiagonalSharp.domain]) hsub
    rw [unit_full_cost_eq_diagonal] at hup
    exact hgap.not_ge (by simpa using hup)

/-- The same coefficients work for both algorithms when diameter is
measured in the appropriate norm for each. -/
theorem coefficient_iff {ρ c : ℝ} (hρ : 0 < ρ) :
    IsFullCoefficient ρ c ↔ IsDiagCoefficient ρ c := by
  constructor
  · intro hc ι _ K T D x g u f run hK hD hd hu hsub
    refine ((diag_best_coefficient hρ).1 run hK hD hd hu hsub).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((full_best_coefficient hρ).2 hc) hD.le)
      (Real.sqrt_nonneg _)
  · intro hc ι _ _ K T D x g S v u f run hK hD hd hu hsub
    refine ((full_best_coefficient hρ).1 run hK hD hd hu hsub).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((diag_best_coefficient hρ).2 hc) hD.le)
      (Real.sqrt_nonneg _)

/-- The best achievable uniform coefficient over fixed positive rates. -/
theorem full_optimal_coefficient :
    IsLeast {c | ∃ ρ > 0, IsFullCoefficient ρ c} (Real.sqrt 2) := by
  have he : {c | ∃ ρ > 0, IsFullCoefficient ρ c} = {c | ∃ ρ > 0, IsDiagCoefficient ρ c} := by
    ext c
    exact exists_congr fun _ => and_congr_right fun hρ => coefficient_iff hρ
  rw [he]
  exact diag_optimal_coefficient

end LeanOCO.Chapter05
