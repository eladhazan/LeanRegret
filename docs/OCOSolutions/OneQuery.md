# Exercise 6.5 · One query with strong convexity

[Solutions guide](https://www.ehazan.com/oco/solutions/OCO-Solutions.pdf#page=24) · [Proof index](README.md#chapter-6)

Let $K$ be compact and convex and contain the unit ball. Each loss is fixed in advance, bounded by one in absolute value on $K$ and $H$-strongly convex for known $H>0$. All results compare with every fixed feasible $u$.

## The fixed-radius tradeoff

With Lipschitz constant $G$ on $K$, [FixedRadius.lean](../../OCOSolutions/FixedRadius.lean) proves the one-query FKM bound

$$
 (G+2)T\delta+\frac{n^2(1+\ln T)}{2H\delta^2}.
$$

The $1/t$ stepsize gives a harmonic sum. The gradient bound now enters quadratically. Taking $\delta=((1+\ln T)/T)^{1/3}$ gives $O(T^{2/3}(1+\ln T)^{1/3})$.

## Why compare at a second radius?

Write $B(x,r)$ for a ball average and $S(x,r)$ for the corresponding sphere average. Polar integration gives $S=B+(r/n)\partial_r B$. When $R-\delta=\delta/n$, the tangent inequality for the ball average at $(x,\delta)$ evaluated at $((1-R)u,R)$ includes exactly the sphere loss incurred by the learner. The larger radius never requires an extra observation.

The [shared two-radius bound](../../LeanOCO/Chapter06/Radius.lean#L343) uses a continuous extension on an interior ball, allowing boundary discontinuities. It also covers ordinary convexity. [TwoRadii.lean](../../OCOSolutions/TwoRadii.lean#L36) specializes it to positive curvature. [FixedComparison.lean](../../OCOSolutions/FixedComparison.lean) gives the resulting bound with $2RT$ replacing the Lipschitz charge and $R-\delta=\delta/n$.

## Removing the logarithm

For rounds $t=1,2,\ldots$, keep $z_t$ in $K$, starting at zero, and use

$$
 R_t=\frac1{1+t^{1/3}},\qquad
 R_t-\delta_t=\frac{\delta_t}{n},\qquad
 y_t=(1-R_t)z_t+\delta_t U_t.
$$

Draw $U_t$ uniformly on the unit sphere. Observe the single incurred loss $f_t(y_t)$, form $G_t=(1-R_t)(n/\delta_t)f_t(y_t)U_t$, and project $z_t-4G_t/(Ht)$ onto $K$. Contracting only the query center keeps the comparator fixed as the radii vary. The effective curvature is at least $H/4$.

[Schedule.lean](../../OCOSolutions/Schedule.lean) bounds both the contraction and variance charges by a multiple of $t^{-1/3}$. Since $\delta_t\ge R_t/2$, we have $\|G_t\|\le 2nt^{1/3}$. Also, for any unit vector $v$, strong convexity gives

$$
 -1\le f_t(0)\le \tfrac12(f_t(v)+f_t(-v))-\tfrac H2\le 1-\tfrac H2.
$$

Thus [$H\le 4$](../../OCOSolutions/LogFree.lean#L190), so both $2R_t$ and $2\mathbb E\|G_t\|^2/(Ht)$ are at most $(8n^2/H)t^{-1/3}$. Summing gives the [log-free bound](../../OCOSolutions/LogFree.lean#L204)

$$
 \mathbb E\sum_{t=1}^T(f_t(y_t)-f_t(u))
 \le \frac{24n^2}{H}\,T^{2/3}.
$$

The algorithm needs neither a Lipschitz bound nor the horizon. Lean numbers rounds from zero, so the schedule uses the cube root of the index plus one. The earlier proof using two comparator points remains in [Geometry.lean](../../OCOSolutions/Geometry.lean).
