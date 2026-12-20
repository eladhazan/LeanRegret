module

public import LeanOCO.Chapter07.Rectangular
public import LeanOptimization.Matrix.Projections

/-!
# Matrix completion in Exercises 2.1 and 9.4

The masked gradient uses the book's loss convention. The projection and
linear oracle results refer to the shared rectangular matrix library.
-/

@[expose] public section
set_option autoImplicit false

namespace OptMLSolutions.Matrices

alias observedGradient := LeanOCO.Chapter07.observedLoss_gradient_apply
alias leadingPair := LeanOptimization.Nuclear.leadingPair
alias zeroDirection := LeanOptimization.Nuclear.zeroDirection
alias thresholdExists := LeanOptimization.Nuclear.thresholdExists
alias nuclearProjection := LeanOptimization.Nuclear.nuclearProjection
alias truncatedSVD := LeanOptimization.Nuclear.truncatedSVD
alias nuclearBudget_iff := LeanOptimization.Nuclear.nuclearBudget_iff
alias topK := LeanOptimization.Nuclear.topK

end OptMLSolutions.Matrices
