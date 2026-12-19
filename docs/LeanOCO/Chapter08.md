# Games, duality and regret

[Hazan, *Introduction to Online Convex Optimization*, Chapter 8, pp. 139–147](https://arxiv.org/pdf/1909.05207v3#page=161) · [Lean sources](../../LeanOCO/Chapter08)

Two proofs establish the results independently. The game proof uses the actual plays of exponentiated gradient. For general linear programs, a finite elimination proof also deals with empty feasible sets.

## Linear programming duality

[Theorem 8.1](../../LeanOCO/Chapter08/Duality.lean) treats the primal and dual problems

$$
\min_{x\ge0,\ Ax\ge b} c^\top x,\qquad
\max_{y\ge0,\ A^\top y\le c} b^\top y.
$$

| Primal feasible | Dual feasible | Conclusion |
| --- | --- | --- |
| Yes | Yes | Both optima are attained and equal. |
| Yes | No | The primal objective is unbounded below. |
| No | Yes | The dual objective is unbounded above. |
| No | No | Neither program has a feasible point. This occurs with $A=0$, $b=1$ and $c=-1$ in one dimension. |

The revised statement includes the fourth case. In the first case, weak duality and a feasible pair with matching objectives prove optimality.

[Farkas.lean](../../LeanOCO/Chapter08/Farkas.lean) eliminates one nonnegative variable at a time. Rows with positive coefficient give lower bounds. Pairing each with every upper bound and retaining the rows with nonpositive coefficient gives a reduced system. Nonnegative combinations of these rows are still nonnegative combinations of the original rows. This proves that infeasibility supplies a certificate $y\ge0$, $A^\top y\le0$, $b^\top y>0$.

For strong duality, apply the alternative to the joint system of primal feasibility, dual feasibility and $b^\top y-c^\top x\ge0$. A certificate for this system would give nonnegative vectors $u,v$ and a scalar $s\ge0$ with

$$
A^\top u\le sc,\qquad Av\ge sb,\qquad b^\top u>c^\top v.
$$

At positive $s$ this contradicts weak duality after scaling. At $s=0$ the two original feasible witnesses imply $b^\top u\le0\le c^\top v$. Thus the joint system has a solution. Weak duality gives equality and proves optimality.

## Zero-sum games

In [Definition 8.2](../../LeanOCO/Chapter08/Game.lean), $A_{ij}$ is the row player's loss and the column player's reward. The row player minimizes. The column player maximizes. For mixed strategies $p,q$, the payoff is $p^\top A q$. The proofs allow any two finite nonempty action types. The primal constraints $p^\top A e_j\le v$ for every $j$ are equivalent to the corresponding inequality against every mixed column. The dual characterization is symmetric.

## Algorithm 28 and Lemma 8.4

The revised manuscript uses Corollary 5.7 directly. For $n$ rows, $T\ge 1$ and $|A_{ij}|\le 1$, start at the uniform distribution with $\eta=\sqrt{\log n/(2T)}$. Given a [mixed best response](../../LeanOCO/Chapter08/Algorithm.lean#L28) $y_t$ to $x_t$, the row player uses the [exponentiated gradient update](../../LeanOCO/Chapter08/Algorithm.lean#L58)

$$
x_{t+1}(i)=\frac{x_t(i)\exp(-\eta A_i y_t)}
{\sum_j x_t(j)\exp(-\eta A_j y_t)}.
$$

A [pure maximizing column](../../LeanOCO/Chapter08/Algorithm.lean#L103) always supplies such a response. The proof permits arbitrary choices among tied responses. The [regret bound (8.1)](../../LeanOCO/Chapter08/Algorithm.lean#L64) follows from [Corollary 5.7](../../LeanOCO/Chapter05/Exponentiated.lean#L249) since each coordinate of $Ay_t$ lies in $[-1,1]$. It applies to every sequence of mixed columns, with no independence assumption.

For every fixed column distribution $q$ and row distribution $p$, the [averaging argument](../../LeanOCO/Chapter08/Algorithm.lean#L81) gives

$$
\bar x^\top A q
=\frac1T\sum_t x_t^\top A q
\le\frac1T\sum_t x_t^\top A y_t
\le p^\top A\bar y+2\sqrt{\frac{2\log n}{T}}.
$$

The first inequality holds separately on every round. An equilibrium column need not be a best response to $\bar x$. Maximizing over $q$ and taking $p$ optimal gives [Lemma 8.4](../../LeanOCO/Chapter08/Algorithm.lean#L123). The [iteration count](../../LeanOCO/Chapter08/Algorithm.lean#L135) is $T\ge 8\log n/\varepsilon^2$ for $\varepsilon>0$, with $T$ a positive integer. The proof includes $n=1$.

**Sharper alternative.** [Hoeffding.lean](../../LeanOCO/Chapter08/Hoeffding.lean) bounds the second derivative of the log normalizer by one. With $\eta=\sqrt{2\log n/T}$ the [pure-response implementation](../../LeanOCO/Chapter08/Game.lean#L120) gives a [gap](../../LeanOCO/Chapter08/Game.lean#L206) of at most $\sqrt{2\log n/T}$ and needs only [two times $\log n/\varepsilon^2$ rounds](../../LeanOCO/Chapter08/Minimax.lean#L177). This version remains available for the independent proof of Theorem 8.3.

## Theorem 8.3

[Minimax.lean](../../LeanOCO/Chapter08/Minimax.lean) first obtains a row minimizer and a column maximizer independently by compactness. If their security levels had a positive gap, a sufficiently long run of the sharper variant of Algorithm 28 would produce a strictly smaller gap, contradicting optimality. Scaling gives the result for every real matrix of finite size with nonempty action sets. The proof gives a value $v$ and a saddle pair $p,q$ satisfying

$$
p^\top A q'\le v=p^\top A q\le {p'}^\top A q
$$

for all mixed deviations $p',q'$. The theorem `minimax_eq` gives the nested optimization identity on p. 143,

$$
\inf_p \sup_q p^\top A q = \sup_q \inf_p p^\top A q.
$$

The theorem `value_eq` gives equality of the infimum and supremum for the two game LPs on p. 144.

## Exercises

1. **Nonuniqueness.** In a [two-by-two zero game](../../LeanOCO/Chapter08/Play.lean#L22), two distinct pure row plays give equilibria with the same column strategy and the same value.
2. **Continuous convex-concave games.** Mathlib's Sion theorem supplies an [attained saddle point](../../LeanOCO/Chapter08/Sion.lean#L24) on two nonempty compact convex sets. Its two inequalities imply the [minimax identity](../../LeanOCO/Chapter08/Sion.lean#L43).
3. **From an LP to a game.** The [skew-symmetric game](../../LeanOCO/Chapter08/LPGame.lean#L36) uses three blocks $(y,x,s)$. Its pure row costs are $Ax-sb$, $sc-A^\top y$ and $b^\top y-c^\top x$. A [zero saddle with $s>0$](../../LeanOCO/Chapter08/LPGame.lean#L73) exists exactly when feasible primal and dual solutions have matching objectives. Dividing by $s$ recovers the solutions. A strategy with $s=0$ gives no such certificate. Theorem 8.1 treats infeasibility and unboundedness separately.
4. **Repeated play.** With external regret bounds $R_T,C_T$, the [mean payoff](../../LeanOCO/Chapter08/Play.lean#L36) lies between $v-C_T/T$ and $v+R_T/T$. It [converges to $v$](../../LeanOCO/Chapter08/Play.lean#L58) if both regrets are sublinear.
5. **A semidefinite program.** Maximize $z$ subject to $X\succeq 0$, $\operatorname{tr}(X)=1$ and $\langle A_i,X\rangle\ge z$ for all $i$. The row player uses exponentiated gradient over constraints. Chapter 7 gives a [rank-one best response](../../LeanOCO/Chapter08/SDP.lean#L28) to the weighted objective. For observed losses of magnitude at most one, the [averages are feasible and their gap](../../LeanOCO/Chapter08/SDP.lean#L47) is at most $2\sqrt{2\log n/T}$.
