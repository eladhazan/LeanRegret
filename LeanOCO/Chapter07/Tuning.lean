module

public import LeanOCO.Chapter07.Schedule

/-!
# Chapter 7. Learning rate for online conditional gradient

The cube of the fourth root represents the factor `T^(3/4)` in Theorem 7.3.
This formulation keeps the calculation in the ordered field of real numbers.
-/

@[expose] public section

namespace LeanOCO.Chapter07

/-- The coefficient of the linearized losses in Algorithm 27. -/
noncomputable def ocgRate (D G : ℝ) (T : ℕ) : ℝ :=
  D / (2 * G * (Real.sqrt (Real.sqrt T)) ^ 3)

theorem ocgRate_pos {D G : ℝ} {T : ℕ} (hD : 0 < D) (hG : 0 < G) (hT : 0 < T) :
    0 < ocgRate D G T := by
  unfold ocgRate
  positivity

/-- The learning rate meets the drift condition of the tracking induction. -/
theorem ocgRate_scale {D G : ℝ} {T t : ℕ} (hD : 0 < D) (hG : 0 < G) (ht : t < T) :
    (ocgRate D G T * G) ^ 2 ≤ D ^ 2 * ocgStep t ^ 3 / 4 := by
  have hT : 0 < T := Nat.zero_lt_of_lt ht
  let q := Real.sqrt (Real.sqrt T)
  have hq : 0 < q := by unfold q; positivity
  have hq2 : q ^ 2 = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg _)
  calc
    (ocgRate D G T * G) ^ 2 = D ^ 2 * (1 / Real.sqrt T) ^ 3 / 4 := by
      change (D / (2 * G * q ^ 3) * G) ^ 2 = D ^ 2 * (1 / Real.sqrt T) ^ 3 / 4
      rw [← hq2]
      field_simp; ring
    _ ≤ D ^ 2 * ocgStep t ^ 3 / 4 := by
      have hpow := pow_le_pow_left₀ (by positivity) (ocgStep_scale ht) 3
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (pow_nonneg hD.le 2)) (by norm_num)

/-- Add the initialization, stability and cumulative tracking terms. The
stability term scales as `T^(1/4)`, which is at most `T^(3/4)` for `T ≥ 1`. -/
theorem ocgRate_bound {D G : ℝ} {T : ℕ} (hD : 0 < D) (hG : 0 < G) (hT : 0 < T) :
    D ^ 2 / ocgRate D G T + ocgRate D G T * G ^ 2 * T / 4 +
      G * (8 / 3 * D * (Real.sqrt (Real.sqrt T)) ^ 3) ≤
      115 / 24 * D * G * (Real.sqrt (Real.sqrt T)) ^ 3 := by
  let q := Real.sqrt (Real.sqrt T)
  have hq : 0 < q := by unfold q; positivity
  have hq2 : q ^ 2 = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = (T : ℝ) := by
    calc
      q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (T : ℝ) := by rw [hq2, Real.sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]
  have hs : 1 ≤ q ^ 2 := by
    have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T from hT)
    rw [hq2]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT'
  have hq3 : q ≤ q ^ 3 := by
    calc
      q = q * 1 := by ring
      _ ≤ q * q ^ 2 := mul_le_mul_of_nonneg_left hs hq.le
      _ = q ^ 3 := by ring
  have hinit : D ^ 2 / ocgRate D G T = 2 * D * G * q ^ 3 := by
    change D ^ 2 / (D / (2 * G * q ^ 3)) = 2 * D * G * q ^ 3
    field_simp
  have hstab : ocgRate D G T * G ^ 2 * T / 4 = D * G * q / 8 := by
    change D / (2 * G * q ^ 3) * G ^ 2 * (T : ℝ) / 4 = D * G * q / 8
    rw [← hq4]
    field_simp; ring
  rw [hinit, hstab]
  change 2 * D * G * q ^ 3 + D * G * q / 8 + G * (8 / 3 * D * q ^ 3) ≤
    115 / 24 * D * G * q ^ 3
  linarith only [mul_le_mul_of_nonneg_left hq3 (mul_pos hD hG).le]

end LeanOCO.Chapter07
