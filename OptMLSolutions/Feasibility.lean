module

public import OptMLSolutions.Matrix
public import OptMLSolutions.Ratings

/-!
# Exercise 9.4: feasibility of online conditional gradient

The clipped step size lies in the unit interval. Convexity of the shared
atomic constraint keeps all iterates feasible, including the first update.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OptMLSolutions.Feasibility
open LeanOCO.Chapter07

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {R : ℝ}

alias budgetConvex := LeanOptimization.Nuclear.budgetConvex

/-- Zero indexing: at the first step the weight is one. -/
def weight (t : ℕ) : ℝ := min 1 (2 / Real.sqrt ((t : ℝ) + 1))

theorem weight_bounds (t : ℕ) : weight t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- The exact in-place update from the notebook preserves feasibility
at every step. No restriction on the gradient stream is required. -/
theorem ocgFeasible (hR : 0 ≤ R)
    {X H G : ℕ → EuclideanSpace ℝ (ι × κ)} {η : ℝ}
    {oracle : EuclideanSpace ℝ (ι × κ) → EuclideanSpace ℝ (ι × κ)}
    (hOracle : ∀ D, HasNuclearBudget R (oracle D))
    (hx : X 0 = 0) (hh : H 0 = 0) (hstep : ∀ t, H (t+1) = H t + G t)
    (hX : ∀ t, X (t+1) =
      X t + weight t • (oracle ((2:ℝ) • X t + η • H t) - X t))
    (t : ℕ) : HasNuclearBudget R (X t) := by
  induction t with
  | zero =>
    rw [hx]
    exact (Matrices.zeroDirection hR).1
  | succ t ih =>
    rw [Ratings.ocg_recurrence hh hstep hX t]
    exact budgetConvex ih (hOracle _) (sub_nonneg.mpr (weight_bounds t).2)
      (weight_bounds t).1 (sub_add_cancel _ _)

end OptMLSolutions.Feasibility
