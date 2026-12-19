# The exact AdaGrad coefficient

[Hazan, *Introduction to Online Convex Optimization*, §5.6, pp. 92–96](https://arxiv.org/pdf/1909.05207v3#page=114) · [Diagonal proof](../../LeanOCO/Chapter05/DiagonalSharp.lean) · [Full-matrix proof](../../LeanOCO/Chapter05/FullSharp.lean)

**For Algorithm 19 with a fixed normalized learning rate $\rho>0$, the smallest uniform coefficient is**

$$
C(\rho)=\rho+\frac{1}{2\rho}.
$$

Write $D_{\ast}$ for the appropriate diameter and $B_T$ for the square root of the optimal fixed dual cost. The guarantee at $\eta=\rho D_{\ast}$ is

$$
\sum_{t=1}^T \big(f_t(x_t)-f_t(u)\big)\le C(\rho)D_{\ast} B_T
\quad\text{for every }u\in K.
$$

| Algorithm 19 | Diameter $D_{\ast}$ | Benchmark $B_T$, where $G_T=\sum_{t=1}^T g_tg_t^\top$ |
| --- | --- | --- |
| Diagonal | $\ell_\infty$ diameter | $\sum_i\sqrt{(G_T)_{ii}}$ |
| Full matrix | Euclidean diameter | $\mathrm{tr}(G_T^{1/2})$ |

The matching lower bound uses one dimension, linear losses and strictly positive post-update scales. The constant is uniform over dimensions, horizons, feasible domains, initial plays and sequences of gradients. The choice of $\rho$ is fixed throughout the run.

## Correction to Theorem 5.12 in Version 3.0

In the earlier arXiv v3 PDF, the statement on p. 93 specifies $\eta=D_{\ast}$ while the proof on p. 95 uses $\eta=D_{\ast}/\sqrt 2$. Version 3.0 adopts the second choice. The table gives both sharp coefficients.

| Step | Sharp coefficient | Lean declarations |
| --- | --- | --- |
| $D_{\ast}$ | $3/2$ | `diag_best_coefficient` and `full_best_coefficient` at $\rho=1$ |
| $D_{\ast}/\sqrt 2$ | $\sqrt 2$ | `diag_optimal_coefficient` and `full_optimal_coefficient` |

The second choice minimizes $C(\rho)$ over positive fixed multipliers. This sharpness result concerns the stated update, benchmark and class of step sizes. It makes no claim of optimality among other online algorithms.

## A finite counterexample

[DiagonalExample.lean](../../LeanOCO/Chapter05/DiagonalExample.lean) and [FullExample.lean](../../LeanOCO/Chapter05/FullExample.lean) check this 649-round example. On $K=[0,1]$ set $\eta=D_{\ast}=1$, $x_1=u=0$ and $f_t(x)=g_tx$. The first gradient $-1$ moves the learner to 1 with scale $S=1$. At each subsequent step choose $g=\pm(32/255)S$, where $S$ is the scale **before** the step. The new scale is $(257/255)S$ and the play moves by $\mp 32/257$.

Use 320 pairs of signs $(+,-)$, followed by eight positive signs. The learner returns to 1 after every pair. All updates are feasible. The final scale is approximately $157.9891$. The regret is $223.8311$, exceeding $\sqrt 2$ times the scale, approximately $223.4303$.

The following independent calculation uses exact rational arithmetic.

```python
from fractions import Fraction as Q

# State just after the first round
x, scale, regret = Q(1), Q(1), Q(0)
for sign in [1, -1] * 320 + [1] * 8:
    g = sign * Q(32, 255) * scale
    regret += g * x
    next_scale = Q(257, 255) * scale
    assert next_scale**2 == scale**2 + g**2
    scale = next_scale
    x -= g / scale
    assert 0 <= x <= 1

assert regret > 0 and regret**2 > 2 * scale**2
```

## Upper bound

[Diagonal.lean](../../LeanOCO/Chapter05/Diagonal.lean) and [Full.lean](../../LeanOCO/Chapter05/Full.lean) implement the two recursions. Put $H_t=\mathrm{diag}(G_t)^{1/2}$ or $G_t^{1/2}$, respectively. A direction $v_t$ solves $H_tv_t=g_t$. Minimizing squared distance to $x_t-\eta v_t$ in the $H_t$ seminorm gives the next play. The proof covers arbitrary minimizing ties and the zero initial matrix.

The two terms in Lemma 5.13 admit the estimates

$$
\sum_t g_t^\top v_t\le 2\mathrm{tr}(H_T),
\qquad
\sum_t\lVert x_t-u\rVert^2_{H_t-H_{t-1}}
\le D_{\ast}^2\mathrm{tr}(H_T).
$$

The first follows from the minimum of the penalized objective at every prefix. The second uses monotonicity of the square roots. [FullDrift.lean](../../LeanOCO/Chapter05/FullDrift.lean) proves the necessary matrix order inequality by considering an eigenvector of the difference, including when the two matrices do not commute. Applying the weighted projection inequality and summing gives $(\eta+D_{\ast}^2/(2\eta))\mathrm{tr}(H_T)$.

## Matching lower bound

Take the unit interval, $u=0$, $x_1=1$ and $\eta=\rho$. The first slope $-1$ sets the scale to 1 and the projection keeps the play at 1. For a large integer $n$, put

$$
a=\frac{1}{\rho n},\qquad b=\sqrt{1+a^2}.
$$

Each new slope has magnitude $aS$ at the current scale $S$, so the next scale is $bS$ and the displacement has magnitude $1/(nb)$.

1. Repeat $n^3$ pairs with signs $(+,-)$. Every pair returns the learner to 1. At the end $S=b^{2n^3}$ and the accumulated regret is at least $(\rho-a)(S-1)-1$.
2. Take $n$ positive slopes. The learner moves almost to zero, adding at least $S/(2\rho)$ to regret. The final benchmark is $b^n S$.

Since $S\ge n/\rho^2$ and $b^n\to1$, the ratio can approach $C(\rho)$ arbitrarily closely. The Lean proof chooses a finite $n$ for every proposed smaller coefficient. The scalar diagonal and full-matrix trajectories and their optimal costs agree.

## Singular metrics and the comparison class

The text specifies the Moore–Penrose pseudoinverse. A literal minimization of $\sum_t g_t^\top H^\dagger g_t$ over all positive semidefinite $H$ of trace at most one admits $H=0$ with cost zero for every gradient sequence. The same issue affects the penalized objective. [DiagonalOpt.lean](../../LeanOCO/Chapter05/DiagonalOpt.lean) proves this and checks a one-round regret violation.

For Lemma 5.11, Proposition 5.16 and Corollary 5.17, require $g_t\in\mathrm{range}(H)$ for every $t$, equivalently assigning infinite cost when the linear system has no solution. In the diagonal case every coordinate with positive cumulative squared gradient must receive positive weight. In the [full-matrix proof](../../LeanOCO/Chapter05/FullOpt.lean) a solution $Hv_t=g_t$ certifies admissibility, and the cost is $\sum_t g_t^\top v_t$. All solutions give the same cost.

Both minima are attained. For trace budget one, normalize the relevant square root by **its own trace**, using $\sum_i\sqrt{(G_T)_{ii}}$ for the diagonal problem. If all gradients vanish, the zero matrix is admissible and optimal. These conventions allow unused directions and introduce no extra regularization.
