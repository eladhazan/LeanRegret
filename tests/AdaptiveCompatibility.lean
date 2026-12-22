import LeanOCO.Chapter04.NewtonBound
import LeanOCO.Chapter05.Full
import LeanOCO.Chapter05.DiagonalOpt

/-! The three wrappers used by the historical exercise statements keep
their original formulae. The trajectory types are now definitionally equal. -/

namespace BookTests.AdaptiveCompatibility

open LeanOCO LeanOCO.Chapter04 LeanOCO.Chapter05

theorem release_expConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) (α : ℝ) (f : E → ℝ) :
    ExpConcaveOn K α f ↔ ConcaveOn ℝ K (fun z => Real.exp (-α * f z)) := Iff.rfl

theorem release_onsGamma (α G D : ℝ) :
    onsGamma α G D = min (1 / (G * D)) α / 2 := rfl

theorem release_onsEpsilon (α G D : ℝ) :
    onsEpsilon α G D = 1 / ((onsGamma α G D)^2 * D^2) := rfl

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {T : ℕ} {η : ℝ}
  {x g v : ℕ → ι → ℝ} {H : Matrix ι ι ℝ} {A : ℕ → Matrix ι ι ℝ}

example {y z : ι → ℝ} : IsWeightedProjection K H y z =
    LeanOptimization.Adaptive.IsWeightedProjection K H y z := rfl

example : IsFullRun K η T x g A v = LeanOptimization.Adaptive.IsFullRun K η T x g A v := rfl

example : IsDiagRun K η T x g = LeanOptimization.Adaptive.IsDiagRun K η T x g := rfl

example [DecidableEq ι] {γ ε : ℝ} :
    IsONSRun K γ ε T x g A = LeanOptimization.OnlineNewton.IsONSRun K γ ε T x g A := rfl

end BookTests.AdaptiveCompatibility
