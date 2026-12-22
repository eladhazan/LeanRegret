module

public import LeanOptimization.OnlineControl.Nonlinear
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Which history drives the observer?

Hazan and Singh, *Introduction to Online Control*, Theorem 13.3.
The printed constants follow for a fixed comparison sequence. In contrast,
a stable observer evaluated on the actual data may give very different
predictions from the same observer evaluated on the lift. This module
exhibits that discrepancy even when the closed-loop map is zero.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.History

open Finset Nonlinear

/-- Theorem 13.3 with its printed constants, conditional on regret against
the *same fixed sequence* z that approximates the lift. For an observer
evaluated on the actual history this hypothesis needs separate justification.
The theorem `Nonlinear.nonlinear_prediction` treats that case. -/
theorem fixed_surrogate {X Y ι : Type*} [PseudoMetricSpace X]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [Module ℝ Y]
    {f : X → X} {h : X → Y} {s : ι → X} {q : X → ι} {ε R E : ℝ}
    (net : ∀ x, dist x (s (q x)) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hh : ∀ x y, ‖h x - h y‖ ≤ dist x y) (a : X) (T : ℕ) (z pred : ℕ → Y)
    (transient : (∑ t ∈ range T, ‖lifted f h s q a t - z t‖ ^ 2) ≤ E)
    (regret : (∑ t ∈ range T, ‖h (f^[t] a) - pred t‖ ^ 2) ≤
      (∑ t ∈ range T, ‖h (f^[t] a) - z t‖ ^ 2) + R) :
    (∑ t ∈ range T, ‖h (f^[t] a) - pred t‖ ^ 2) ≤ R + 2 * T ^ 3 * ε ^ 2 + 2 * E := by
  have approx := (discretization_squared net hf hh a T).trans (square_budget_le ε T)
  have triangle (x y w : Y) : ‖x - w‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - w‖ ^ 2 := by
    have tri := dist_triangle x y w
    simp only [dist_eq_norm] at tri
    refine (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ?_
    linarith only [sq_nonneg (‖x - y‖ - ‖y - w‖)]
  have bound := sum_le_sum (s := range T) fun t _ =>
    triangle (h (f^[t] a)) (lifted f h s q a t) (z t)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at bound
  linarith only [regret, bound, approx, transient]

section Example

open Matrix
noncomputable section

/-- The true dynamics on [0, ε] are the identity and the sensor sends
x to (1, x). Quantization sends every point to the left endpoint. -/
abbrev Segment (ε : ℝ) := Set.Icc 0 ε

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ε : ℝ}

def sensor (x : Segment ε) : Plane := !₂[1, x.val]

def grid (hε : 0 < ε) (_ : Unit) : Segment ε := ⟨0, le_rfl, hε.le⟩

def quantize (_ : Segment ε) : Unit := ()

/-- Covering and nonexpansion hypotheses of Theorem 13.1. -/
theorem hypotheses (hε : 0 < ε) :
    (∀ x, dist x (grid hε (quantize x)) ≤ ε) ∧
    (∀ x y : Segment ε, ‖sensor x - sensor y‖ ≤ dist x y) := by
  constructor
  · intro x
    change dist x.val 0 ≤ ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg x.property.1]
    exact x.property.2
  · intro x y
    change ‖sensor x - sensor y‖ ≤ dist x.val y.val
    rw [← sq_le_sq₀ (norm_nonneg _) dist_nonneg, EuclideanSpace.real_norm_sq_eq,
      Real.dist_eq, sq_abs]
    simp [sensor, Fin.sum_univ_two]

def A (hε : 0 < ε) := transition id (grid hε) quantize
def C (hε : 0 < ε) := readout sensor (grid hε)

/-- In the one-dimensional lift, L has row (1, M/ε). -/
def gain (ε M : ℝ) : Plane →ₗ[ℝ] (Unit → ℝ) where
  toFun y _ := y 0 + (M / ε) * y 1
  map_add' x y := by ext; simp; ring
  map_smul' a x := by ext; simp; ring

theorem transition_apply (hε : 0 < ε) (v : Unit → ℝ) : A hε v = v := by
  funext i
  cases i
  simp [A, transition, columns, quantize]

theorem output_apply (hε : 0 < ε) (v : Unit → ℝ) : C hε v = !₂[v (), 0] := by
  ext i
  fin_cases i <;> simp [C, readout, columns, grid, sensor]

/-- The observer has the strongest possible spectral margin, independently
of M, because the entire one-dimensional error map vanishes. -/
theorem closed_loop (hε : 0 < ε) (M : ℝ) :
    A hε - (gain ε M).comp (C hε) = 0 := by
  ext v i
  cases i
  simp [transition_apply, output_apply, gain]

/-- The initial state is the right endpoint of the segment. -/
def start (hε : 0 < ε) : Segment ε := ⟨ε, hε.le, le_rfl⟩

def actual (hε : 0 < ε) (t : ℕ) := sensor (id^[t] (start hε))

def surrogate (hε : 0 < ε) := lifted id sensor (grid hε) quantize (start hε)

theorem actual_apply (hε : 0 < ε) (t : ℕ) : actual hε t = !₂[1, ε] := by
  simp [actual, start, sensor]

theorem surrogate_apply (hε : 0 < ε) (t : ℕ) : surrogate hε t = !₂[(1 : ℝ), 0] := by
  rw [surrogate, lifted, one_hot, readout, columns_single]
  rfl

/-- The same observer is started at the correct one-hot initial state for
both histories. -/
def forecast (hε : 0 < ε) (M : ℝ) (y : ℕ → Plane) (t : ℕ) : Plane :=
  C hε (observer (A hε).toAddMonoidHom (C hε).toAddMonoidHom
    (gain ε M).toAddMonoidHom (fun _ => 0) (fun _ => 1) y t)

theorem forecast_next (hε : 0 < ε) (M : ℝ) (y : ℕ → Plane) (t : ℕ) :
    forecast hε M y (t+1) = !₂[y t 0 + M / ε * y t 1, 0] := by
  rw [forecast, observer, output_apply]
  simp [transition_apply, output_apply, gain]
  ring

/-- The two histories are uniformly ε apart, and the lifted observer is
perfect on its own history. On every subsequent round the two forecasts
are exactly M apart. Stability alone does not control this discrepancy. -/
theorem disagreement (hε : 0 < ε) {M : ℝ} (hM : 0 ≤ M) (t : ℕ) :
    ‖actual hε t - surrogate hε t‖ = ε ∧
    forecast hε M (surrogate hε) t = surrogate hε t ∧
    ‖forecast hε M (actual hε) (t+1) - forecast hε M (surrogate hε) (t+1)‖ = M := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq]
    simp [actual_apply, surrogate_apply, Fin.sum_univ_two]
  · cases t with
    | zero => rw [forecast, observer, output_apply, surrogate_apply]
    | succ t => simp [forecast_next, surrogate_apply]
  · rw [← sq_eq_sq₀ (norm_nonneg _) hM, EuclideanSpace.real_norm_sq_eq]
    simp [forecast_next, surrogate_apply, actual_apply, div_mul_cancel₀ M hε.ne',
      Fin.sum_univ_two]

end
end Example

end LeanOptimization.OnlineControl.History
