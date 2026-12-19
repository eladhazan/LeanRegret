module

public import LeanOptML.RIP
public import Mathlib.MeasureTheory.Measure.Basic

/-!
# The recovery implication of Proposition 11.4

The random restricted-isometry estimate for bounded orthonormal systems
is an external input. We isolate the one-sided estimate actually needed.
The separate theorem noisy_walsh_recovery in Sensing proves an elementary
bound for Boolean samples without any external probabilistic premise.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset MeasureTheory

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {T k : ℕ} {P : Measure Ω} {C δ : ℝ} {D : Ω → Fin T → ι → ℝ}

/-- The sampling input, with fixed failure probability δ. This is the lower
half of a restricted isometry with constant one half. -/
def RestrictedSampling (P : Measure Ω) (D : Ω → Fin T → ι → ℝ) (C δ : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ Fintype.card ι →
    C * s * Real.log (2 * (Fintype.card ι : ℝ)) ^ 4 ≤ (T : ℝ) →
    P {w | ¬ SparseGain (D w) s} ≤ ENNReal.ofReal δ

/-- Proposition 11.4. One event controls every k-sparse vector, all
admissible measurement errors, and every solution of (11.3). The constant
17 absorbs the increase in sparsity in the deterministic reduction. -/
theorem sparse_recovery (hp : RestrictedSampling P D C δ)
    (hb : ∀ w t i, |D w t i| ≤ 1) (hk : 0 < k) (hc : 0 < C)
    (hT : 17 * C * k * Real.log (2 * (Fintype.card ι : ℝ)) ^ 4 ≤ (T : ℝ)) :
    P {w | ¬ StableRecovery (D w) k 4} ≤ ENNReal.ofReal δ := by
  let s := min (16*k + 1) (Fintype.card ι)
  have hs : 1 ≤ s := le_min (by omega) Fintype.card_pos
  have hc' : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hl := Real.log_pos (show (1:ℝ) < 2 * Fintype.card ι by linarith)
  have ht : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hnum : C * s * Real.log (2 * (Fintype.card ι : ℝ))^4 ≤ (T:ℝ) := by
    refine le_trans ?_ hT
    have hu : (s:ℝ) ≤ 17 * k := by exact_mod_cast (show s ≤ 17 * k by unfold s; omega)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hu hc.le]
  refine le_trans (measure_mono ?_) (hp s hs (min_le_right _ _) hnum)
  intro w hw h
  have hg : SparseGain (D w) (16*k+1) := by
    intro J hJ u hu
    exact h J (le_min hJ J.card_le_univ) u hu
  exact hw (stable_of_sparse (by exact_mod_cast ht) hk (hb w) hg)

end LeanOptML.Chapter11
