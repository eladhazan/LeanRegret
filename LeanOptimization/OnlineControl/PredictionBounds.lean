module

public import LeanOptimization.OnlineControl.Covering
public import LeanOptimization.OnlineControl.Nonlinear

/-!
# The grid size and prediction bounds in Chapter 13

The exact packing and observer estimates remain available. These corollaries
use a radius at least the mesh size and a sensitivity bound at least one.
-/
@[expose] public section

namespace LeanOptimization.OnlineControl.PredictionBounds

open Metric Module Finset Nonlinear

/-- The packing bound for a mesh at most the radius, including the nearest selector. -/
theorem grid_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R ε : ℝ} {a : E} (X : Set E)
    (he : 0 < ε) (size : ε ≤ R) (inside : X ⊆ closedBall a R) :
    ∃ s : Finset E, (∀ x ∈ s, x ∈ X) ∧
      (s.card : ℝ) ≤ (3 * R / ε) ^ finrank ℝ E ∧
      ∃ q : X → ↥s, ∀ x : X, dist x.val (q x).val ≤ ε ∧
        ∀ z ∈ s, dist x.val (q x).val ≤ dist x.val z := by
  have hR := he.le.trans size
  obtain ⟨s, sub, card, nearest⟩ := Covering.nearest_net X hR he inside
  refine ⟨s, sub, card.trans (pow_le_pow_left₀ (by positivity) ?_ _), nearest⟩
  have h : 1 ≤ R / ε := (le_div_iff₀ he).mpr (by simpa only [one_mul] using size)
  rw [mul_div_assoc, mul_div_assoc]
  linarith only [h]

/-- Theorem 13.3. G bounds both the direct error gain and the history gain cg. -/
theorem prediction_bound {X Y Z ι : Type*} [PseudoMetricSpace X]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] {f : X → X} {h : X → Y} {s : ι → X} {q : X → ι}
    {ε ρ b c g R G : ℝ} (net : ∀ x, dist x (s (q x)) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hh : ∀ x y, ‖h x - h y‖ ≤ dist x y) (x₀ : X)
    (L : Y →+ (ι → ℝ)) (D : (ι → ℝ) →+ Z)
    (stable : ∀ v, ‖D (transition f s q v - L (readout h s v))‖ ≤ ρ * ‖D v‖)
    (output : ∀ v, ‖readout h s v‖ ≤ c * ‖D v‖) (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (budget : ρ * g + b ≤ g) (one : 1 ≤ G) (gain : c * g ≤ G)
    (a : ι → ℝ) (T : ℕ) (pred : ℕ → Y)
    (regret :
      let y := fun t => h (f^[t] x₀)
      let z := observer (transition f s q).toAddMonoidHom (readout h s).toAddMonoidHom
        L (fun _ => 0) a y
      (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤ R +
        ∑ t ∈ range T, ‖y t - readout h s (z t)‖ ^ 2) :
    (∑ t ∈ range T, ‖h (f^[t] x₀) - pred t‖ ^ 2) ≤
      R + 8 * T ^ 3 * G ^ 2 * ε ^ 2 +
        2 * ((c * ‖D (Pi.single (q x₀) 1 - a)‖) ^ 2 / (1 - ρ ^ 2)) := by
  have prior := nonlinear_prediction net hf hh x₀ L D stable output inject hρ hlt hb hc hg
    budget a T pred regret
  have hε : 0 ≤ ε := dist_nonneg.trans (net x₀)
  have bound : 1 + c * g ≤ 2 * G := by linarith only [one, gain]
  have sq := pow_le_pow_left₀ (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hc hg)) hε)
    (mul_le_mul_of_nonneg_right bound hε) 2
  refine prior.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  calc
    _ ≤ 2 * (T:ℝ)^3 * (2 * G * ε)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = _ := by ring

end LeanOptimization.OnlineControl.PredictionBounds
