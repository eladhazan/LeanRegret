module

public import LeanOCO.Chapter07.MatrixRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The trace budget oracle and the general power schedule
-/

@[expose] public section

namespace LeanOCO.Chapter07

/-- Exercise 3(b). For an arbitrary objective, compute a unit top
eigenvector of its symmetric part. Use zero if the top value is negative. -/
theorem traceBudget_oracle {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (g : FrobeniusMatrix ι) :
    ∃ (v : EuclideanSpace ℝ ι) (r : ℝ), ‖v‖ = 1 ∧
      (symMatrix g).toEuclideanLin v = r • v ∧
      let X := if 0 ≤ rayleigh g v then outerSquare v else 0
      (squareMatrix X).PosSemidef ∧ (∑ i, X (i,i)) ≤ 1 ∧
        ∀ z : FrobeniusMatrix ι, (squareMatrix z).PosSemidef → (∑ i, z (i,i)) ≤ 1 →
          inner ℝ g z ≤ inner ℝ g X := by
  obtain ⟨v,r,hv,he,hm⟩ := exists_top_direction g
  refine ⟨v,r,hv,he,?_⟩
  let X := if 0 ≤ rayleigh g v then outerSquare v else 0
  have hX : (squareMatrix X).PosSemidef ∧ (∑ i, X (i,i)) ≤ 1 := by
    by_cases h : 0 ≤ rayleigh g v
    · have hx : X = traceAtom 1 v := by simp [X, h, traceAtom]
      rw [hx]
      obtain ⟨hp,ht⟩ := (mem_traceHull_iff_posSemidef zero_le_one).mp (traceAtom_mem 1 hv)
      exact ⟨hp,ht.le⟩
    · have hx : X = traceAtom 0 v := by simp [X, h, traceAtom]
      rw [hx]
      obtain ⟨hp,ht⟩ := (mem_traceHull_iff_posSemidef le_rfl).mp (traceAtom_mem 0 hv)
      exact ⟨hp,ht.le.trans zero_le_one⟩
  refine ⟨hX.1,hX.2,?_⟩
  intro z hz ht
  let s := ∑ i, z (i,i)
  have hs : 0 ≤ s := hz.trace_nonneg
  have hz' : z ∈ traceHull ι s := mem_traceHull_of_posSemidef hz rfl
  have hu : -inner ℝ g X ≤ inner ℝ (-g) z := by
    apply traceHull_inner_ge hz'
    intro w hw
    rw [inner_neg_left, neg_le_neg_iff, traceAtom, real_inner_smul_right]
    change s * rayleigh g w ≤ inner ℝ g X
    apply (mul_le_mul_of_nonneg_left (hm w hw) hs).trans
    by_cases h : 0 ≤ rayleigh g v
    · rw [show X = outerSquare v from ite_eq_left h]
      exact mul_le_of_le_one_left h ht
    · rw [show X = 0 from ite_eq_right h, inner_zero_right]
      exact mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge h)
  rwa [inner_neg_left, neg_le_neg_iff] at hu

/-- Exercise 4. The power schedule, without clipping, for any exponent
in the unit interval. We prove it for real time t ≥ 1. -/
theorem power_schedule {t c : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (2 / t ^ c) * (1 - (2 / t ^ c) / 2) ≤ 2 / (t + 1) ^ c := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hx := Real.one_le_rpow ht hc
  have hx0 := zero_lt_one.trans_le hx
  have hy0 : 0 < (t + 1) ^ c := by positivity
  have hxt := Real.rpow_le_rpow_of_exponent_le ht hc'
  rw [Real.rpow_one] at hxt
  have hr : 1 ≤ (t + 1) / t := (le_div_iff₀ ht0).mpr (by linarith)
  have h := Real.rpow_le_rpow_of_exponent_le hr hc'
  rw [Real.rpow_one, Real.div_rpow (by positivity) ht0.le, div_le_div_iff₀ hx0 ht0] at h
  have hy : (t + 1) ^ c ≤ t ^ c + 1 := by
    apply le_of_mul_le_mul_right _ ht0
    linarith only [h, hxt]
  have hz := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hx)
  field_simp
  linarith only [hz]

end LeanOCO.Chapter07
