module

public import LeanOptimization.Adaptive.Pseudoinverse
public import LeanOptimization.Matrix.NuclearTrace
public import OCOSolutions.Regularization

@[expose] public section

/-! # Regularization, matrix inequalities and conditional gradients

The exercise names below point to the corresponding proofs in LeanRegret.
Chapter 6 includes singular matrices via the range condition. -/
set_option autoImplicit false

namespace OptMLSolutions.Regularization

/-- Exercise 5.1(a). The support function of an ellipsoid. The inverse
operator is supplied by the Hessian metric, so this includes matrix norms. -/
alias dualEllipsoid := OCOSolutions.Regularization.dualEllipsoid

/-- Exercise 5.1(a), written with ordinary matrix-vector products and matrix
inversion. The feasible set is the unit ball of the square-root quadratic form. -/
alias matrixDual := OCOSolutions.Regularization.matrixDual

/-- Exercise 5.1(b). The dual norm is the operator norm of the functional. -/
alias dualPairing := OCOSolutions.Regularization.dualPairing

/-- Exercise 5.2. Write the Hessian remainder at a point on the chord
as the squared local norm. Only semidefiniteness is needed for this step. -/
alias localRemainder := OCOSolutions.Regularization.localRemainder

/-- Exercise 5.3. The divergence and its full set of minimizers. -/
alias shiftedQuadratic := OCOSolutions.Regularization.shiftedQuadratic

/-- Exercise 5.4. The first update overshoots the right endpoint.
On the second step the lazy method retains the overshoot. -/
alias differentPredictions := OCOSolutions.Regularization.differentPredictions

/-- Directly identify the book's entropy divergence with the first-order
remainder, taking the derivative in the ambient positive orthant. -/
alias entropyDifferential := OCOSolutions.Regularization.entropyDifferential

/-- Exercise 5.5. Entropy divergence at a positive base point. -/
alias entropyIdentity := LeanOCO.Chapter05.entropyDiv_eq_relativeEntropy

/-- The diameter is an attained maximum including on a one-point simplex. -/
alias entropyDiameter := OCOSolutions.Regularization.entropyDiameter

/-- The unique projection of arbitrary positive weights is normalization. -/
alias entropyProjection := LeanOCO.Chapter05.entropy_projection_iff

/-- Exercise 5.6. All four norm properties, including separation of points,
are equivalent to convexity under the stated compactness, symmetry, interior
and segment assumptions. -/
alias gaugeNormIffConvex := LeanOCO.Chapter05.gauge_isNorm_iff_convex

/-- Exercise 6.1(a). Monotonicity of the positive semidefinite square root. -/
alias rootMonotone := LeanOptimization.Adaptive.PSD.sqrt_mono

/-- Exercise 6.1(b) with any PSD generalized inverse of √A. -/
alias traceIncrement := LeanOptimization.Adaptive.PSD.trace_increment_of_inverse

/-- Exercise 6.2 with the range inclusion expressed as a matrix equation. -/
alias optimalTraceBudget := LeanOptimization.Adaptive.PSD.trace_budget_of_inverse

/-- Exercise 9.1. Mathlib singular values, counted with multiplicity. -/
alias nuclearRank := LeanOCO.Chapter07.nuclear_le_rank

/-- Exercise 9.2. The two trace formulas, using an arbitrary supplied SVD
with orthonormal columns and nonnegative diagonal, including zero entries. -/
alias nuclearTrace := LeanOCO.Chapter07.nuclear_trace_of_svd

/-- Exercise 9.2. The Gram roots have equal trace, including in rectangular dimensions. -/
alias gramRootTraces := LeanOptimization.MatrixTheory.gram_root_traces

/-- Exercise 9.2. Both trace formulas in terms of Mathlib's singular values. -/
alias nuclearTraceAll := LeanOptimization.MatrixTheory.nuclear_trace

/-- Exercise 9.3(a). The two optimization problems have exactly the same
upper bounds on their objective values. -/
alias spectrahedronReduction := LeanOCO.Chapter07.traceBudget_upper_iff

/-- Exercise 9.3(b). For the symmetric part, choose a top unit eigenvector
and return zero when the associated value is negative. -/
alias spectrahedronOracle := LeanOCO.Chapter07.traceBudget_oracle

/-- Exercise 9.3. The two attained values are both max(0, λ), where λ
is an eigenvalue maximizing the Rayleigh quotient of the symmetric part.
This includes negative definite objectives. -/
alias commonSpectralMaximum := OCOSolutions.Regularization.commonSpectralMaximum

end OptMLSolutions.Regularization
