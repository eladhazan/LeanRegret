module

public import LeanOCO.Basic

/-!
# Chapter 7. The online conditional gradient step sizes

Algorithm 27 and Theorem 7.3 in Hazan, *Introduction to Online Convex
Optimization*, §7.5 (arXiv:1909.05207v3). Time starts at zero here.
-/

@[expose] public section

namespace LeanOCO.Chapter07

/-- The mixing weight at round `t + 1` of Algorithm 27. -/
noncomputable def ocgStep (t : ℕ) : ℝ :=
  min 1 (2 / Real.sqrt ((t : ℝ) + 1))

@[simp] theorem ocgStep_zero : ocgStep 0 = 1 := by
  have h : (1 : ℝ) ≤ 2 := by norm_num
  simp only [ocgStep, Nat.cast_zero, zero_add, Real.sqrt_one, div_one, min_eq_left h]

theorem ocgStep_pos (t : ℕ) : 0 < ocgStep t := by
  unfold ocgStep
  exact lt_min (by norm_num) (by positivity)

theorem ocgStep_le_one (t : ℕ) : ocgStep t ≤ 1 :=
  min_le_left _ _

theorem ocgStep_le (t : ℕ) : ocgStep t ≤ 2 / Real.sqrt ((t : ℝ) + 1) :=
  min_le_right _ _

/-- Every step through horizon `T` is at least `1 / √T`. -/
theorem ocgStep_scale {T t : ℕ} (ht : t < T) : 1 / Real.sqrt T ≤ ocgStep t := by
  have ht' : (t : ℝ) + 1 ≤ (T : ℝ) := by
    exact_mod_cast (show t + 1 ≤ T from ht)
  have hT : (1 : ℝ) ≤ (T : ℝ) := by
    linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
  have h1 : 1 ≤ Real.sqrt T := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT
  have hp : 0 < Real.sqrt T := by linarith
  unfold ocgStep
  apply le_min
  · apply (div_le_iff₀ hp).2
    simpa using h1
  · have hpos : 0 < Real.sqrt ((t : ℝ) + 1) := by positivity
    apply (div_le_div_iff₀ hp hpos).2
    linarith only [Real.sqrt_le_sqrt ht', hp]

/-- A scalar form of the step comparison. For the unclipped step, the key
estimate is `2 * x * (y - x) ≤ 1`, obtained by expanding `(y - x)^2 ≥ 0`. -/
private theorem clipped_step_next {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hsq : y ^ 2 = x ^ 2 + 1) :
    min 1 (2 / x) * (1 - min 1 (2 / x) / 8) ≤ min 1 (2 / y) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  apply le_min
  · have hs : min 1 (2 / x) ≤ 1 := min_le_left _ _
    linarith only [hs, sq_nonneg (min 1 (2 / x))]
  · rw [le_div_iff₀ hy]
    rcases le_total x 2 with h | h
    · have hclip : 1 ≤ 2 / x := (le_div_iff₀ hx).2 (by simpa using h)
      rw [min_eq_left hclip]
      have hysq : y ^ 2 ≤ 5 := by
        linarith only [hsq, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 + x by positivity)]
      linarith only [hysq, sq_nonneg (y - 2)]
    · have hclip : 2 / x ≤ 1 := (div_le_iff₀ hx).2 (by simpa using h)
      rw [min_eq_right hclip]
      have hy2 : 2 ≤ y := le_trans h hxy
      field_simp
      linarith only [hsq, hy2, sq_nonneg (y - x)]

/-- The schedule changes slowly enough for the induction in Lemma 7.4. -/
theorem ocgStep_next (t : ℕ) :
    ocgStep t * (1 - ocgStep t / 8) ≤ ocgStep (t + 1) := by
  unfold ocgStep
  rw [Nat.cast_add, Nat.cast_one]
  apply clipped_step_next
  · positivity
  · apply Real.sqrt_le_sqrt
    linarith
  · have h₁ : 0 ≤ (t : ℝ) + 1 := by positivity
    have h₂ : 0 ≤ (t : ℝ) + 1 + 1 := by positivity
    rw [Real.sq_sqrt h₂, Real.sq_sqrt h₁]

end LeanOCO.Chapter07
