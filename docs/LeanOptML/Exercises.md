# Selected exercise results

[All OptML exercise solutions and proofs](../OptMLSolutions/README.md)

[OptML proof index](Book.md) · [Lecture notes](https://www.ehazan.com/optml/) · [Shared library](../../LeanOptimization.lean)

These results are available through `import LeanRegret` on the main branch. The numbers below refer to exercises in Version 1.0. The theorem and algorithm numbers in the main index have their own numbering.

| Exercise | Mathematical result | Lean declarations |
| --- | --- | --- |
| 2.1 | Best rank-k approximation in Frobenius norm, including ties | [topK](../../LeanOptimization/Matrix/Projections.lean#L364) · [truncatedSVD](../../LeanOptimization/Matrix/Projections.lean#L306) |
| 4.2 | Online gradient descent with unknown diameter and gradient bound | [unknown_scales_energy](../../LeanOptimization/FirstOrder/DiameterSearch.lean#L129) · [unknown_scales](../../LeanOptimization/FirstOrder/DiameterSearch.lean#L150) |
| 6.1 | Monotonicity of the matrix square root and the AdaGrad trace inequality | [sqrt_mono](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L52) · [trace_increment](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L90) |
| 6.2 | Optimal trace budget with a Moore–Penrose inverse and range inclusion | [trace_optimum](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L105) · [pinv_spec](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L44) |
| 9.2 | Nuclear norm and both Gram matrix traces for any real rectangular matrix | [nuclear_trace](../../LeanOptimization/Matrix/NuclearTrace.lean#L64) · [gram_root_traces](../../LeanOptimization/Matrix/NuclearTrace.lean#L55) |
| 9.4 | Nuclear norm ball projection and linear minimization from a thin SVD | [nuclearProjection](../../LeanOptimization/Matrix/Projections.lean#L172) · [leadingPair](../../LeanOptimization/Matrix/Projections.lean#L115) · [nuclearBudget_iff](../../LeanOptimization/Matrix/Projections.lean#L351) |

## Unknown diameter and gradient bound

For a nonempty compact convex set $K$ in positive-dimensional Euclidean space, the algorithm first queries an exact Euclidean projection oracle. The [doubling search](../../LeanOptimization/FirstOrder/DiameterSearch.lean#L104) tests both signs of each coordinate. It terminates with a valid upper bound on the diameter. No loss observations enter this search.

The [online update](../../LeanOptimization/FirstOrder/UnknownScales.lean#L57) then uses at most two projections per round. The [decision](../../LeanOptimization/FirstOrder/UnknownScales.lean#L266) depends only on earlier gradients. For any feasible comparator $u$, if $g_t$ supports the convex loss at $x_t$, the bound is

$$
\sum_{t=1}^T (f_t(x_t)-f_t(u))
\leq 28\,\operatorname{diam}(K)\sqrt{\sum_{t=1}^T\lVert g_t\rVert^2}.
$$

The diameter in the bound is the true diameter. The algorithm needs neither that value, a gradient bound, nor the horizon. If $\lVert g_t\rVert\le G$ then the right-hand side is at most $28\,\operatorname{diam}(K)\,G\sqrt T$.

## Singular metrics

For positive semidefinite $A$ and $H$, [range inclusion](../../LeanOptimization/Adaptive/Full.lean#L132) is equivalent to the existence of $V$ satisfying $HV=\sqrt A$. This connects the [original AdaGrad benchmark](../../LeanOptimization/Adaptive/Benchmark.lean) to the objective $\operatorname{tr}(H^\dagger A)$. The library proves the four Moore–Penrose equations, positivity and uniqueness.

For [any trace budget](../../LeanOptimization/Adaptive/Pseudoinverse.lean#L122) $b>0$, the minimum is $(\operatorname{tr}\sqrt A)^2/b$. When $A\ne0$, the unique minimizer is $b\sqrt A/\operatorname{tr}\sqrt A$, even for singular $A$. At $A=0$ every feasible metric gives zero cost.

## Rectangular matrices

The trace identities use Mathlib's singular values directly. The projection theorems take a thin singular value decomposition as input. Rank truncation keeps the largest singular values. Projection onto the nuclear norm ball subtracts a [common threshold](../../LeanOptimization/Matrix/Projections.lean#L137) and clips at zero. The [atomic description](../../LeanOptimization/Matrix/Atomic.lean#L31) gives the same feasible set used by the linear oracle in OCO Chapter 7. These results concern exact arithmetic. The MovieLens comparison measures errors and running times separately.
