module

public import LeanOCO.Chapter02.Polyak
public import LeanOCO.Chapter03.SGD
public import LeanOptimization.Acceleration.Restart

/-!
# Optimization for Machine Learning · Chapter 8

A state consists of the two sequences y and z. State zero holds the two
initial vectors, so the first query is the point called x₂ in the notes.
The shared linear coupling proof specializes to phases of length 6 · 2^r.
The restarted method needs neither the optimal value nor a distance bound.
-/

@[expose] public section

namespace LeanOptML.Chapter08

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {η β : ℝ} {T : ℕ} {u : E}

/-- The gradient is queried at τ z + (1 - τ) y. -/
noncomputable def query (η β : ℝ) (s : E × E) : E :=
  let τ := 1 / (1 + η * β)
  τ • s.2 + (1 - τ) • s.1

/-- Both updates use the same gradient. -/
noncomputable def step (g : E → E) (η β : ℝ) (s : E × E) : E × E :=
  let x := query η β s
  let v := g x
  (x - (1 / β) • v, s.2 - η • v)

noncomputable def states (g : E → E) (η β : ℝ) (y z : E) : ℕ → E × E
  | 0 => (y, z)
  | t + 1 => step g η β (states g η β y z t)

/-- Algorithm 12. Average the T points at which gradients were computed. -/
noncomputable def phase (g : E → E) (η β : ℝ) (y z : E) (T : ℕ) : E :=
  sgdAverage T (fun t => query η β (states g η β y z t))

/-- The restarted method passes only the average to the next phase.
The second vector is always reset to the original starting point. -/
noncomputable def accelerated (g : E → E) (β : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | r + 1 => phase g (2 ^ r / β) β (accelerated g β x₀ r) x₀ (6 * 2 ^ r)

/-- The descent estimate used in Lemma 8.2 holds without convexity. -/
theorem descent (hs : UpperModel f g β) (hb : 0 < β) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * β * (f x - f (x - (1 / β) • g x)) := by
  exact LeanOptimization.Acceleration.descent hb (hs x _)

/-- Lemma 8.2. The cross term in the norm expansion has coefficient 2η. -/
theorem distance_step (hs : UpperModel f g β) (hb : 0 < β) (hη : 0 < η) (x z u : E) :
    2 * η * inner ℝ (g x) (z - u) ≤
      2 * η ^ 2 * β * (f x - f (x - (1 / β) • g x)) +
        (‖z - u‖ ^ 2 - ‖z - η • g x - u‖ ^ 2) := by
  exact (LeanOptimization.Acceleration.distance_step (δ := 0) (z := z) (u := u) (η := η)
    (d := g x) le_rfl (by rw [add_zero]; exact descent hs hb x)).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hη.le 2) le_rfl))

/-- The interpolation identity for the choice τ = 1/(1+ηβ). -/
theorem interpolation (hb : 0 < β) (hη : 0 < η) (s : E × E) (v : E) :
    inner ℝ v (query η β s - s.2) = η * β * inner ℝ v (s.1 - query η β s) := by
  rw [query]
  exact LeanOptimization.Acceleration.interpolation (mul_nonneg hη.le hb.le) s v

private theorem support (hc : LowerModel f g 0) :
    ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b := by
  simpa [LowerModel] using hc

/-- Lemma 8.3. Coupling cancels the value at the query point. -/
theorem coupled_step (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hη : 0 < η) (s : E × E) (u : E) :
    2 * η * inner ℝ (g (query η β s)) (query η β s - u) ≤
      2 * η ^ 2 * β * (f s.1 - f (step g η β s).1) +
        (‖s.2 - u‖ ^ 2 - ‖(step g η β s).2 - u‖ ^ 2) := by
  exact LeanOptimization.Acceleration.fixed_step (support hc) hs hb hη s u

private theorem phase_run (g : E → E) (η β : ℝ) (y z : E) (T : ℕ) :
    LeanOptimization.Acceleration.IsPhase g η β y z T (phase g η β y z T) :=
  ⟨states g η β y z, rfl, fun _ _ => rfl, rfl⟩

/-- The one-phase estimate in Theorem 8.1. Only the initial z distance is used. -/
theorem phase_bound (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hη : 0 < η) (hm : ∀ a, f u ≤ f a) (y z : E) (hT : 0 < T) :
    (T : ℝ) * (f (phase g η β y z T) - f u) ≤
      η * β * (f y - f u) + ‖z - u‖ ^ 2 / (2 * η) := by
  exact (phase_run g η β y z T).bound (support hc) hs hb hη hm hT

private theorem restarted_run (g : E → E) (β : ℝ) (z : E) :
    LeanOptimization.Acceleration.IsRestarted g β 6 z (accelerated g β z) := by
  constructor
  · rw [accelerated]
  · intro r
    rw [accelerated]
    exact phase_run g (2^r / β) β (accelerated g β z r) z (6 * 2^r)

/-- Each phase quarters the guaranteed gap. Phase lengths double. -/
theorem restarted_rate (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hm : ∀ a, f u ≤ f a) (x₀ : E) (R : ℕ) :
    f (accelerated g β x₀ R) - f u ≤ β * ‖x₀ - u‖ ^ 2 / 4 ^ R := by
  simpa only [one_mul] using (restarted_run g β x₀).rate (C := 1) (support hc) hs hb hm
    (by decide) (by norm_num) (by norm_num) R

/-- Number of gradient evaluations in the completed phases. -/
def evaluations (R : ℕ) : ℕ := ∑ r ∈ range R, 6 * 2 ^ r

theorem evaluations_eq (R : ℕ) : evaluations R = 6 * (2 ^ R - 1) := by
  rw [evaluations]
  exact LeanOptimization.Acceleration.evaluations_eq 6 R

/-- Theorem 8.1. At every restart the output has an accelerated bound
in terms of the total number of gradients computed to date. -/
theorem acceleration (hc : LowerModel f g 0) (hs : UpperModel f g β)
    (hb : 0 < β) (hm : ∀ a, f u ≤ f a) (x₀ : E) (R : ℕ) :
    f (accelerated g β x₀ R) - f u ≤
      36 * β * ‖x₀ - u‖ ^ 2 / ((evaluations R : ℝ) + 6) ^ 2 := by
  convert (restarted_run g β x₀).cost_bound (C := 1) (support hc) hs hb hm
    (by decide) (by norm_num) (by norm_num) R using 1
  norm_num [evaluations, LeanOptimization.Acceleration.evaluations]

end LeanOptML.Chapter08
