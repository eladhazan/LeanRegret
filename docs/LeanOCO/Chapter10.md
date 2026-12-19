# Learning in changing environments

[Hazan, *Introduction to Online Convex Optimization*, Chapter 10, pp. 169–182](https://arxiv.org/pdf/1909.05207v3#page=191) · [Lean sources](../../LeanOCO/Chapter10)

## Dynamic regret

[Theorem 10.1](../../LeanOCO/Chapter10/Dynamic.lean) reuses the Chapter 3 projected update. Let $D$ bound the diameter, $G$ bound the norms of the observed subgradients, and $P=1+\sum_{t=1}^{T-1}\lVert u_{t+1}-u_t\rVert$. Put $C=D^2+2D(P-1)$. For any feasible comparator sequence and constant step $\eta>0$,

$$
\sum_{t=1}^T(f_t(x_t)-f_t(u_t))
\le\frac{C}{2\eta}+\frac{\eta G^2 T}{2}.
$$

With positive $D,G,T$ and known $P$ and $T$, setting $\eta=\sqrt C/(G\sqrt T)$ gives $G\sqrt{TC}$. A constant comparator recovers $DG\sqrt T$. The proof compares consecutive squared distances to the two comparators at each switch. The reverse triangle inequality bounds the change by $2D\lVert u_{t+1}-u_t\rVert$. This works for every diameter, even below one, and does not assume the domain contains the origin. Lean uses the zero-based OGD time index for this result.

## Adaptive regret and Fixed Share

[Definition 10.2](../../LeanOCO/Chapter10/Mixture.lean) uses one-based intervals $[r,s]$, including singletons. An upper bound against every decision in every interval also bounds the supremum of interval regret with an infimum over comparators. A restarted base learner has bound $B$ if its copy starting at $r$ achieves regret at most $B$ on every prefix $[r,s]$ through the horizon.

For an $\alpha$-exp-concave loss with $\alpha>0$, let $p_t$ be the mixture distribution, $x_t$ the weighted average of the active expert predictions, and $q_t$ the normalized exponential update using that round's losses. The book denotes $q_t$ by $\hat p_{t+1}$. Jensen's inequality gives

$$
\alpha(f_t(x_t)-f_t(x_t^i))\le\log q_t^i-\log p_t^i.
$$

[Algorithm 30 and Lemma 10.4](../../LeanOCO/Chapter10/FixedShare.lean) set $p_{t+1}^i=(1-\delta)q_t^i+\delta/N$. In particular the floor $\delta/N$ in the proof of Theorem 10.3 applies to the **mixed** weights $p_t^i$. A raw posterior can be arbitrarily small. Telescoping the mixed weights gives the following cost against expert $i$ on an interval of length $m$, for $0<\delta\le1/2$,

$$
\sum_{t=r}^s(f_t(x_t)-f_t(x_t^i))
\le\frac{\log(N/\delta)+2\delta m}{\alpha}.
$$

With $\delta=1/(2T)$ this is at most $(\log(2NT)+1)/\alpha$. [Algorithm 32 and Theorem 10.6](../../LeanOCO/Chapter10/FixedShare.lean) use $N=T$ restarts. On $[r,s]$ comparison with restart $r$ therefore costs at most $B+(\log(2T^2)+1)/\alpha$. A future expert can predict any feasible point until its start date. The printed zero prediction works when zero is feasible.

## Follow the Leading History

[Algorithms 31 and 33](../../LeanOCO/Chapter10/History.lean) have the same weight recursion. Retain the posterior weights of surviving experts, add the new expert with mass $1/t$, and normalize. Without pruning this gives Algorithm 31 exactly. With pruning the total before normalization is at most $1+1/t$, so

$$
p_{t+1}^i\ge\frac{t}{t+1}q_t^i
\quad\text{for survivors},\qquad
p_{t+1}^{t+1}\ge\frac1{t+1}.
$$

### Correction to Proposition 10.8

The revised manuscript [corrects Proposition 10.8](../../LeanOCO/Chapter10/HistoryCheck.lean#L23). For $t\ge2$, the bound for an expert continuing from round $t-1$ includes a **positive** log correction.

$$
\alpha(f_t(x_t)-f_t(x_t^i))
\le\log q_t^i-\log q_{t-1}^i+\log\frac{t}{t-1}.
$$

The formula in arXiv v3 inverts this ratio. A [two-round example](../../LeanOCO/Chapter10/HistoryCheck.lean#L51) shows why the sign matters. Set $\alpha=1$ and all losses to zero. On round two the first expert’s posterior cannot exceed its initial value of one. Adding $\log(1/2)$ makes the right side negative, even though the loss gap is zero.

### Interval and resource bounds

[Theorem 10.5 and Lemma 10.9](../../LeanOCO/Chapter10/History.lean) use the potential $\log p_t^i+\log t$ through the penultimate round. On the final round $q_s^i\le1$ suffices, even if the expert is about to be pruned. If expert $r$ survives to $s$, regret on $[r,s]$ is at most $B+\log(s)/\alpha$. This holds on every interval for unpruned FLH.

[Dyadic pruning](../../LeanOCO/Chapter10/Pruning.lean) keeps a positive start date $i$ at time $t$ precisely when $i\le t$ and $t-i\le4\cdot2^k+1$ for some $k$ with $2^k\mid i$. The largest such power gives the book's lifetime. Each level inspects at most six recent multiples. The only possible new start at the next round is $t+1$, which always enters.

For [Lemma 10.10](../../LeanOCO/Chapter10/History.lean#L236), take any integer $q\ge1$. Every interval of length strictly less than $2^{q+1}$ has regret at most $q(B+\log(s)/\alpha)$ for $B\ge0$. At $q=1$ the interval has at most three rounds, so the first restart survives. For the induction step, a surviving restart in the first half covers the suffix. The remaining prefix has length less than $2^q$.

For $T>2$, take $q=\lfloor\log_2 T\rfloor$. [Theorem 10.7](../../LeanOCO/Chapter10/History.lean#L293) then gives

$$
R_T^{\mathrm{adaptive}}(\mathrm{FLH2})\le\log_2 T\left(B+\frac{\log T}{\alpha}\right).
$$

The dyadic count uses base two. The log weights use natural logarithms. [Online Newton Step](../../LeanOCO/Chapter10/NewtonHistory.lean#L69) gives $B=3(1/\alpha+GD)n\log T$ for both FLH and FLH2. The proof applies the Chapter 4 leverage estimate to each prefix, including restarts lasting just one round.

The [per-round work bound](../../LeanOCO/Chapter10/Pruning.lean#L97) charges at most $V$ for each active learner's update and its weight arithmetic. At most $6(1+\lfloor\log_2 T\rfloor)$ copies are active at once, so their total cost is at most $6(1+\lfloor\log_2 T\rfloor)V$ per round. This cost model excludes set maintenance.

## Exercises

| Exercise | Verified result |
| --- | --- |
| 1 | [Tracking](../../LeanOCO/Chapter10/Tracking.lean#L52) a comparator with at most $k-1$ changes costs at most $k$ times the adaptive regret bound. |
| 2 | [Projected OGD](../../LeanOCO/Chapter10/IntervalOGD.lean#L42) with $\eta_t=D/(G\sqrt t)$ has adaptive regret at most $3GD\sqrt T/2$. The [one-dimensional lower bound](../../LeanOCO/Chapter10/IntervalOGD.lean#L115) gives the same order. [Lazy OGD](../../LeanOCO/Chapter10/Switching.lean#L161) can lose $T/2$ on the second half of an even horizon. |
| 3 | [Switching quadratic losses](../../LeanOCO/Chapter10/Switching.lean#L94) give regret at least $T/24$ on the final third for the $1/t$ schedule and $T=3n$. |
| 4 | [Fixed Share](../../LeanOCO/Chapter10/Tracking.lean#L70) with $\delta=k/(2T)$ costs at most $(k/\alpha)(\log(2NT/k)+1)$ against any sequence of $k$ segments. |
| 5 | [Horizon-free Fixed Share](../../LeanOCO/Chapter10/Anytime.lean#L80) uses $\delta_t=1/(t+1)$ after round $t$. The interval cost is at most $\log(Ns)/\alpha$. |
| 6 | [Unpruned FLH](../../LeanOCO/Chapter10/History.lean#L224) gives adaptive regret at most $B+\log(T)/\alpha$. |
| 7 | [Surviving experts](../../LeanOCO/Chapter10/History.lean#L60) keep at least $t/(t+1)$ of their posterior weight. The [new expert](../../LeanOCO/Chapter10/History.lean#L117) on round $t$ starts with mass at least $1/t$. |

Exercise 8 asks for an empirical portfolio benchmark. The proof for ONS restarts establishes the regret guarantees. It does not measure portfolio performance.
