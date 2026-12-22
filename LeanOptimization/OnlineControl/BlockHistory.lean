module

public import LeanOptimization.OnlineControl.Guarantees

/-!
# Time-varying observations in the lifted plant

Each saved state is read with the sensor that was in use on its own round.
-/
@[expose] public section
namespace LeanOptimization.OnlineControl

variable {S Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exercise 14.3. The readout at time t is block diagonal with blocks
C(t), C(t−1), … . Only states from the nonnegative part of the history matter. -/
theorem stacked_sensors (C : ℕ → S →ₗ[ℝ] Y) (state : ℕ → S) (z : ℕ → ℕ → S)
    {h : ℕ} (first : ∀ t, z t 0 = state t) (init : ∀ i < h, z 0 (i+1) = 0)
    (shift : ∀ t i, i < h → z (t+1) (i+1) = z t i) (t i : ℕ) (hi : i ≤ h) :
    C (t-i) (z t i) = delay (fun k => C k (state k)) 0 t i := by
  rw [stacked_observation (C (t-i)) state z first init shift t i hi]
  simp only [delay, Nat.add_zero]

end LeanOptimization.OnlineControl
