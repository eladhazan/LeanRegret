module

public import LeanOCO.Chapter07.MatrixLoss
public import LeanOptimization.Matrix.Atomic

/-!
# Linear optimization for rectangular matrix completion

The nuclear norm ball in §7.3.1 consists of sums of unit outer products
with nonnegative coefficients of total mass at most k. The hypotheses
use a variational characterization of the leading singular pair.

The shared atomic definitions and oracle also support the Frobenius
projection theorems in `LeanOptimization.Matrix.Projections`. The
chapter names below preserve the interface used by the book.
-/

@[expose] public section

namespace LeanOCO.Chapter07

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A rectangular outer product. -/
noncomputable abbrev rectAtom (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι × κ) :=
  LeanOptimization.Nuclear.rectAtom u v

/-- A decomposition into unit outer products of total weight at most k. -/
abbrev HasNuclearBudget (k : ℝ) (X : EuclideanSpace ℝ (ι × κ)) : Prop :=
  LeanOptimization.Nuclear.HasNuclearBudget k X

theorem rectAtom_pairing (G : EuclideanSpace ℝ (ι × κ))
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    inner ℝ G (rectAtom u v) = ∑ i, ∑ j, u i * G (i, j) * v j :=
  LeanOptimization.Nuclear.rectAtom_pairing G u v

/-!
## The linear minimization step

The inner product is the Frobenius pairing. Maximizing it over all unit
outer products gives the largest singular value of the direction G.
Negating the maximizing atom and scaling by k gives a feasible minimizer.
The proof uses no rank or symmetry assumptions on the direction.
At radius zero, the output is the zero matrix for every direction.
The same oracle applies when G is zero, since every pair is then optimal.
-/

/-- The rectangular oracle in §7.3.1. A single leading singular pair
minimizes the linear objective against every admissible decomposition. -/
theorem rectangular_oracle {k : ℝ} (hk : 0 ≤ k) (G : EuclideanSpace ℝ (ι × κ))
    {u : EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ κ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hmax : ∀ a b, ‖a‖ = 1 → ‖b‖ = 1 →
      inner ℝ G (rectAtom a b) ≤ inner ℝ G (rectAtom u v)) :
    HasNuclearBudget k ((-k) • rectAtom u v) ∧
      ∀ X, HasNuclearBudget k X → inner ℝ G ((-k) • rectAtom u v) ≤ inner ℝ G X :=
  LeanOptimization.Nuclear.rectangular_oracle hk G hu hv hmax

end LeanOCO.Chapter07
