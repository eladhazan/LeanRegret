# One potential estimate for five regret bounds

Let $V_t$ be the energy at the start of round $t$. The common step is

$$
\ell_t \le V_t - V_{t+1} + b_t
\quad\Longrightarrow\quad
\sum_{t<T} \ell_t + V_T \le V_0 + \sum_{t<T} b_t.
$$

[The Lean proof](../LeanOptimization/Potential.lean) keeps the terminal energy
and allows signed costs. This lets each proof choose when to cancel curvature.

| Bound | Energy | What remains in the cost |
| --- | --- | --- |
| [Weighted OGD](../LeanOptimization/FirstOrder/Weighted.lean) | $p_t \lVert x_t-u\rVert^2$ | A signed coefficient $p_{t+1}-p_t-w_t\mu_t/2$ and a gradient term |
| [AdaGrad](../LeanOptimization/Adaptive/Metric.lean) | $S_t[x_t-u]$ | The change of metric at the current point and a solve term |
| [Online Newton](../LeanOptimization/SecondOrder/OnlineRun.lean) | $\gamma^2 A_t[x_t-u]$ | Curvature cancels the rank-one update, leaving the leverage score |
| [VAW and projected square loss](../LeanControl/SquareLoss.lean) | Squared distance in the ridge metric | Leverage times the squared label or squared residual |

For a matrix $S$ write $S[z]=z^\top S z$. Put $z_t=x_t-u$ and
$\Delta_t=S_{t+1}[z_t]-S_t[z_t]$. Solve $S_{t+1}v_t=g_t$ and project
$x_t-c_t v_t$ in the new metric. If $r_t+\kappa_t\le g_t^\top z_t$
and $c_t\ge 0$, then `Adaptive.IsWeightedProjection.potential` gives

$$
\sum_{t<T}2c_t r_t+S_T[z_T]\le
S_0[z_0]+\sum_{t<T}\bigl(c_t^2 g_t^\top v_t+\Delta_t-2c_t\kappa_t\bigr).
$$

The matrix may be singular whenever the solve exists. AdaGrad uses this
inequality with zero curvature. Online Newton cancels curvature before
summing. OGD applies the scalar estimate directly in any real inner-product
space, using $2\eta_t p_{t+1}=w_t$ without dividing by $w_t$.
