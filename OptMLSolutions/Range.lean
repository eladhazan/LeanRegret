module

public import LeanOptimization.Adaptive.Pseudoinverse

/-!
# Exercises 6.1 and 6.2 with Moore–Penrose inverses

These names refer to the shared LeanRegret proofs of the range condition,
the inverse equations and the sharp trace inequalities.
-/

@[expose] public section

set_option autoImplicit false

namespace OptMLSolutions.Range

variable {ι : Type*} [Fintype ι]

abbrev IsMoorePenrose (H P : Matrix ι ι ℝ) := LeanOptimization.Adaptive.PSD.IsMoorePenrose H P
noncomputable abbrev pinv (H : Matrix ι ι ℝ) (hH : H.PosSemidef) :=
  LeanOptimization.Adaptive.PSD.pinv H hH

alias square_range := LeanOptimization.Adaptive.PSD.square_range
alias range_factor := LeanOptimization.Adaptive.PSD.range_factor
alias square_range_factor := LeanOptimization.Adaptive.PSD.square_range_factor
alias exists_pinv := LeanOptimization.Adaptive.PSD.exists_pinv
alias pinv_unique := LeanOptimization.Adaptive.PSD.pinv_unique
alias pinv_spec := LeanOptimization.Adaptive.PSD.pinv_spec
alias trace_increment := LeanOptimization.Adaptive.PSD.trace_increment
alias trace_optimum := LeanOptimization.Adaptive.PSD.trace_optimum

end OptMLSolutions.Range
