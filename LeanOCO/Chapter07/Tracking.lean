module

public import LeanOCO.Basic

/-!
# Tracking a moving regularized leader

Scalar part of Lemma 7.4 of Hazan, *Introduction to Online Convex Optimization*,
§7.5 (arXiv:1909.05207v3). A single Frank–Wolfe step decreases the current
objective gap. Changing the objective then costs at most `a * Real.sqrt h'`,
where `a = η * G` and `h'` is the new gap. The squared-norm regularizer in
Algorithm 27 gives the quadratic term `D ^ 2 * σ ^ 2` in the recurrence.
-/

@[expose] public section

namespace LeanOCO.Chapter07

/-- Absorb the drift using Young's inequality with weight `σ / 4`. -/
private theorem drift_le {D a σ z : ℝ} (hσ : 0 < σ) (hz : 0 ≤ z)
    (hscale : a ^ 2 ≤ D ^ 2 * σ ^ 3 / 4) :
    a * Real.sqrt z ≤ σ / 4 * z + D ^ 2 * σ ^ 2 / 4 := by
  apply le_of_mul_le_mul_left _ hσ
  calc
    σ * (a * Real.sqrt z)
        ≤ σ * (a * Real.sqrt z) + (2 * a - σ * Real.sqrt z) ^ 2 / 4 :=
          le_add_of_nonneg_right (by positivity)
    _ = a ^ 2 + σ ^ 2 * (Real.sqrt z) ^ 2 / 4 := by ring
    _ ≤ D ^ 2 * σ ^ 3 / 4 + σ ^ 2 * (Real.sqrt z) ^ 2 / 4 :=
          add_le_add hscale le_rfl
    _ = σ * (σ / 4 * z + D ^ 2 * σ ^ 2 / 4) := by
          rw [Real.sq_sqrt hz]
          ring

/-- One step of the induction in Lemma 7.4. The proof permits either sign
of the drift coefficient, and a negative next gap is automatically bounded. -/
theorem tracking_step {D a σ σ' h h' : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hnext : σ * (1 - σ / 8) ≤ σ')
    (hscale : a ^ 2 ≤ D ^ 2 * σ ^ 3 / 4)
    (ih : h ≤ 2 * D ^ 2 * σ)
    (hrec : h' ≤ (1 - σ) * h + D ^ 2 * σ ^ 2 + a * Real.sqrt h') :
    h' ≤ 2 * D ^ 2 * σ' := by
  have hσ' : 0 ≤ σ' :=
    (mul_nonneg hσ.le (show 0 ≤ 1 - σ / 8 by linarith only [hσ1])).trans hnext
  by_cases hz : 0 ≤ h'
  · have hdec := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hσ1)
    have hsum := hrec.trans (add_le_add (add_le_add hdec le_rfl) (drift_le hσ hz hscale))
    have hp : 0 < 1 - σ / 4 := by linarith only [hσ1]
    apply le_of_mul_le_mul_left _ hp
    calc
      (1 - σ / 4) * h' = h' - σ / 4 * h' := by ring
      _ ≤ ((1 - σ) * (2 * D ^ 2 * σ) + D ^ 2 * σ ^ 2 +
          (σ / 4 * h' + D ^ 2 * σ ^ 2 / 4)) - σ / 4 * h' :=
            sub_le_sub hsum le_rfl
      _ = 2 * D ^ 2 * σ * (1 - 3 * σ / 8) := by ring
      _ ≤ 2 * D ^ 2 * σ * (1 - 3 * σ / 8) + D ^ 2 * σ ^ 3 / 16 :=
            le_add_of_nonneg_right (by positivity)
      _ = (1 - σ / 4) * (2 * D ^ 2 * (σ * (1 - σ / 8))) := by ring
      _ ≤ (1 - σ / 4) * (2 * D ^ 2 * σ') :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnext (by positivity)) hp.le
  · exact (lt_of_not_ge hz).le.trans (by positivity)

/-- Lemma 7.4 from the scalar recurrence, for any schedule meeting the
displayed inequalities. Round zero corresponds to round one in the book. -/
theorem tracking_bound {D a : ℝ} {σ h : ℕ → ℝ} {T : ℕ}
    (hbase : h 0 ≤ 2 * D ^ 2 * σ 0)
    (hσ : ∀ t < T, 0 < σ t)
    (hσ1 : ∀ t < T, σ t ≤ 1)
    (hnext : ∀ t < T, σ t * (1 - σ t / 8) ≤ σ (t + 1))
    (hscale : ∀ t < T, a ^ 2 ≤ D ^ 2 * σ t ^ 3 / 4)
    (hrec : ∀ t < T, h (t + 1) ≤
      (1 - σ t) * h t + D ^ 2 * σ t ^ 2 + a * Real.sqrt (h (t + 1))) :
    ∀ t ≤ T, h t ≤ 2 * D ^ 2 * σ t := by
  intro t
  induction t with
  | zero => exact fun _ => hbase
  | succ t ih =>
    intro ht
    have hlt : t < T := ht
    exact tracking_step (hσ t hlt) (hσ1 t hlt) (hnext t hlt)
      (hscale t hlt) (ih hlt.le) (hrec t hlt)

end LeanOCO.Chapter07
