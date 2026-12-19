# Online boosting

[Chapter 12 in arXiv v3, pp. 195–205](https://arxiv.org/pdf/1909.05207v3#page=217) · [Weak learners](../../LeanOCO/Chapter12/Weak.lean) · [Smooth regret](../../LeanOCO/Chapter12/Regret.lean) · [Extension](../../LeanOCO/Chapter12/Extension.lean) · [Algorithm 36](../../LeanOCO/Chapter12/OneCall.lean#L45) · [Algorithm 37](../../LeanOCO/Chapter12/Boost.lean) · [Moreau smoothing](../../LeanOCO/Chapter12/Moreau.lean)

The revised manuscript adds [one-call boosting](#boosting-with-a-single-weak-learner) and a [two-expert example](#two-experts-and-independent-copies) in §§12.2.1–12.2.2. Numbers follow the [revised manuscript](Book.md#numbering-changes).

## From a weak learner to a mixture of policies

For binary predictions the loss is $-y_t h(a_t)$, so minimizing loss maximizes correlation. Allowing $y_t\in[-1,1]$ accommodates linear feedback of varying magnitude.

In Definition 12.1, a weak learner compares its cumulative linear loss with a weighted combination of the loss of any policy in $H$ and the loss of a baseline $c\in K$, with weights $\gamma$ and $1-\gamma$ and additive regret $R$. The book takes $0<\gamma\le 1$ and uses the center of mass. The analysis below only requires $\gamma>0$. `IsWeak` permits any common baseline and expresses the unit range condition via pairwise differences on $K$. `IsWeak.compete_hull` extends the guarantee to every $h\in\mathrm{conv}(H)$, with the same mixture weights across contexts. This formulation also covers classes without an attaining minimizer.

## Boosting with a single weak learner

In Algorithm 36, take the baseline to be zero and put $F_t(x)=f_t(x)+G\,\mathrm{dist}(x,K)$. Given $w_t=W(a_t)$, set $z_t=w_t/\gamma$ and play $\Pi_K z_t$. A subgradient $g_t$ of $F_t$ at $z_t$ defines the linear feedback $\ell_t(x)=\langle g_t,x\rangle/(2GD)$. For any fixed mixture $h$,

$$
f_t(\Pi_K z_t)-f_t(h(a_t))\le \frac{2GD}{\gamma}
  \big(\ell_t(w_t)-\gamma\ell_t(h(a_t))\big).
$$

**The timing matters.** We choose $\ell_t$ after seeing $w_t$. [Theorem 12.2](../../LeanOCO/Chapter12/OneCall.lean#L153) applies the weak guarantee to this realized sequence, giving regret at most $2GDR/\gamma$. A deterministic learner with the guarantee for every sequence suffices. The Lean proof permits an arbitrary baseline, proves causality and allows any valid subgradient. It also constructs a subgradient using the Moreau results from Exercise 3. The algorithm itself needs no smoothing.

## Two experts and independent copies

For §12.2.2, [sampled Hedge](../../LeanOCO/Chapter12/SampledHedge.lean#L86) draws one of the two signs and updates both experts' weights. For each fixed sequence of unit-range linear losses the Chapter 1 bound gives expected regret at most $2\sqrt T$. Shifting both costs by $1/2$ preserves the weights after normalization.

Take $\gamma=1$ and the same [quadratic](../../LeanOCO/Chapter12/TwoExperts.lean#L23) $f_t(x)=x^2/2$ on $[-1,1]$ every round. The [quadratic remainder](../../LeanOCO/Chapter12/TwoExperts.lean#L30) is exactly $(y-x)^2/2$ on the interval. Continuing along the endpoint tangents outside it gives $|x|-1/2$, so the extension is [convex](../../LeanOCO/Chapter12/TwoExperts.lean#L59) and [globally 1-Lipschitz](../../LeanOCO/Chapter12/TwoExperts.lean#L68).

Each sampled sign costs $1/2$. The [equal mixture](../../LeanOCO/Chapter12/TwoExperts.lean#L82) predicts zero, giving [regret $T/2$](../../LeanOCO/Chapter12/TwoExperts.lean#L124) on every sample path.

**Why doesn’t Theorem 12.2 apply?** The quadratic is fixed, but the [linear feedback](../../LeanOCO/Chapter12/TwoExperts.lean#L115) $\ell_t(x)=w_t x/4$ depends on the sign just drawn. The learner pays $1/4$ each round while at least one expert has nonpositive total loss. Thus the [linear regret](../../LeanOCO/Chapter12/TwoExperts.lean#L146) is at least $T/4$. If Hedge returns its mean prediction, choosing the zero subgradient keeps the weights equal and the loss zero.

## Algorithm 37 and the expected regret bound

The cascade in Algorithm 37 starts at $c$ and uses the update

$$
x_t^i=(1-\eta_i)x_t^{i-1}+\eta_i\left(c+\frac{W^i(a_t)-c}{\gamma}\right),
\qquad \eta_i=\min(1,2/i).
$$

Setting $c=0$ gives the book's rescaling. Each learner sees the current context and only earlier feedback. `cascade_causal` proves that changing current or future losses cannot change the current prediction. For proxy gradients of norm at most $L>0$ and decision set diameter at most $D>0$, the feedback is divided by $LD$ to meet the unit range requirement. This normalization matters for learners whose behavior depends on loss scale.

For $N\ge 1$ learners and proxies $\hat f_t$ with supporting planes and quadratic upper models of curvature $\beta$, `smooth_regret` proves Lemma 12.6

$$
\sum_{t=1}^T\big(\hat f_t(x_t^N)-\hat f_t(h(a_t))\big)
\le \frac{2\beta D^2 T}{\gamma^2 N}+\frac{LD}{\gamma}R.
$$

The proof subtracts $LDR/\gamma$ from the cumulative gap and applies [Lemma 7.2](../../LeanOCO/Chapter07/OfflineRate.lean) over the $N$ stages.

For fixed contexts and convex losses, [the expected version](../../LeanOCO/Chapter12/Product.lean#L133) draws independent copies with an arbitrary common probability law. The entire feedback stream for copy $i$ depends only on previous copies. [Replacing its random tape with a fresh draw](../../LeanOCO/Chapter12/Refresh.lean) preserves the joint law. Integrating over this draw lets us apply the [fixed-sequence weak guarantee](../../LeanOCO/Chapter12/WeakMean.lean) and then the same recurrence. Theorem 12.5 follows in expectation under the usual integrability assumptions.

## Ball smoothing and the projection step

Definition 12.3 smooths the penalized function from §12.2.1 over a ball of radius $\delta$, giving $\hat f_t=S_\delta[F_t]$. We assume a globally convex $G$-Lipschitz loss and a nonempty closed convex decision set in dimension $d\ge 1$.

**Lemma 12.4.** Applying the [Chapter 2](Chapter02.md) smoothing bound to the $2G$-Lipschitz function $F_t$ gives [`extension_error_book`](../../LeanOCO/Chapter12/Extension.lean#L264). The projection inequality followed by Jensen's inequality gives [`projection_le_extension`](../../LeanOCO/Chapter12/Extension.lean#L117). Together they yield

$$
|\hat f_t(u)-f_t(u)|\le 2G\delta\quad (u\in K),\qquad f_t(\Pi_K x)\le \hat f_t(x)\quad(x\in\mathbb R^d).
$$

Lean also retains the general penalty coefficient $\kappa\ge 0$ of the public PDF. For the ball average of $f+\kappa\,\mathrm{dist}(\cdot,K)$, `extension_error` integrates the radius exactly and bounds the error on $K$ by $(G+\kappa)d\delta/(d+1)$.

**Why the penalty matters in the public PDF.** In `extension_counterexample`, take $K=\{0\}$, $f(x)=\lVert x\rVert$ and $G=\kappa=1$. The integrand at the origin is $2\lVert z\rVert$, so the error is $2d\delta/(d+1)>\delta$ for $d>1$. This violates the stated bound even at the prescribed penalty.

The same issue occurs in a decision set with interior. In `extension_ball_counterexample`, take $K$ to be a closed ball centered at the origin of radius $0<r<\delta(d-1)/(d+1)$. The distance penalty is at least $\lVert z\rVert-r$, so the error at the center is at least $2d\delta/(d+1)-r>\delta$.

The separate inequality $\hat f(\Pi_K x)\le \hat f(x)+\delta G$ in the public PDF also holds at $\kappa=G$. The proof in `projection_extension` uses the midpoint inequality for the distance penalty.

## Theorem 12.5 with a revised radius

For the projected predictions $x_t=\Pi_K x_t^N$, use the two parts of Lemma 12.4 in Lemma 12.6 with $L=2G$ and $\beta=2dG/\delta$. Projection adds no error and the comparator costs at most $2G\delta$ per round. Taking $\delta=D\sqrt d/(\gamma\sqrt N)$, [`boost_book`](../../LeanOCO/Chapter12/Boost.lean#L141) gives

$$
\begin{aligned}
\sum_{t=1}^T\big(f_t(x_t)-f_t(h(a_t))\big)
&\le \frac{4dGD^2T}{\delta\gamma^2 N}+2GT\delta+\frac{2GD}{\gamma}R\\
&= \frac{6\sqrt d\,GDT}{\gamma\sqrt N}+\frac{2GD}{\gamma}R.
\end{aligned}
$$

The curvature and smoothing terms contribute $4\sqrt d$ and $2\sqrt d$ in units of $GDT/(\gamma\sqrt N)$. The same calculation holds in expectation for independent copies with fixed contexts and losses. With $N\ge 36dT/\gamma^2$, the first term is at most $GD\sqrt T$. The radius $D/\sqrt{\gamma N}$ in the public PDF would leave a factor $\gamma^{-3/2}$ in the first term.

The sharper bound in `boost_regret` replaces $2GT\delta$ by $2GTd\delta/(d+1)$. The alternative radius $\delta=2D/(\gamma\sqrt N)$ in `boost_tuned` gives a leading coefficient of $4d$ instead of $6\sqrt d$.

## Remark 3. Efficient implementation

For each copy and round, draw a displacement $z$ uniformly from the ball of radius $\delta$. All draws and learner seeds are mutually independent. At $x=x_t^{i-1}$, use one subgradient $q_t(x+z)\in\partial F_t(x+z)$ of the penalized loss. Its norm is at most $2G$, so the normalization in Algorithm 37 stays the same. Averaging the subgradient inequality gives [`ball_unbiased`](../../LeanOCO/Chapter12/BallOracle.lean#L90) for every fixed direction $u$,

$$
\mathbb E_z\langle q_t(x+z),u\rangle=\langle\nabla\hat f_t(x),u\rangle.
$$

Fix the earlier copies' tapes. Conditioning on the current copy's perturbations fixes its entire feedback sequence, so the weak guarantee applies over its seed. In the other order of integration, refreshing just the current perturbation leaves the current prediction unchanged. Thus [`sampled_scaled`](../../LeanOCO/Chapter12/RandomScore.lean#L66) transfers the expected linear score bound to the exact gradients, and [`sampled_smooth`](../../LeanOCO/Chapter12/SampledCascade.lean#L172) gives the same recurrence as Lemma 12.6.

For fixed contexts and losses, [`sampled_boost`](../../LeanOCO/Chapter12/Sampled.lean#L34) gives the bound of Theorem 12.5 in expectation over both sources of randomness. It assumes measurable learner responses and subgradient choices, and integrability of the proxy and actual loss gaps as in the exact-gradient proof. The implementation uses $N$ subgradient queries per round. Evaluating a subgradient of the distance penalty can itself require a projection.

## Moreau smoothing

For Exercise 3, [`moreau_smooth`](../../LeanOCO/Chapter12/Moreau.lean#L226), [`moreau_lipschitz`](../../LeanOCO/Chapter12/Moreau.lean#L255) and [`moreau_error`](../../LeanOCO/Chapter12/Moreau.lean#L126) prove that the Moreau envelope of a convex $G$-Lipschitz loss has a $1/\tau$-Lipschitz gradient, is $G$-Lipschitz, and satisfies $0\le f-M_\tau f\le \tau G^2/2$. Convexity matters here. For example, $f(x)=-|x|$ gives $M_\tau f(x)=-|x|-\tau/2$, which is not differentiable at zero.

For Exercise 4, [`moreau_boost`](../../LeanOCO/Chapter12/Moreau.lean#L276) only requires convexity and the Lipschitz property on compact $K$. It first extends $f$ by $q(x)=\min_{u\in K}(f(u)+G\lVert x-u\rVert)$. Projection gives $f(\Pi_K x)\le q(x)$, and $q=f$ on $K$. Taking $F=M_\tau q$ and $\tau=2D/(G\gamma\sqrt N)$ gives

$$
\sum_{t=1}^T\big(f_t(x_t)-f_t(h(a_t))\big)
\le \frac{2GDT}{\gamma\sqrt N}+\frac{GD}{\gamma}R.
$$

The exact-gradient constructions for ball and Moreau smoothing assume access to the full loss and exact projections. Remark 3 replaces the smoothed gradient queries for the ball construction.

## Applications

The following specializations for Exercises 1 and 2 illustrate the bounds. They are informal.

- **Binary classification.** For the signed loss $-y_t x$ on $[-1,1]$, take $c=0$, $G=1$, $D=2$ and $d=1$. Let $R$ be the regret in Definition 12.1 for linear losses of range at most one. Algorithm 36 gives $4R/\gamma$ when the guarantee allows feedback chosen after the prediction. Algorithm 37 gives $12T/(\gamma\sqrt N)+4R/\gamma$, in expectation for independent copies with fixed contexts and labels under the fixed-sequence guarantee. If the label is fixed before sampling a sign of mean $x_t$, the expected mistake regret is half the signed-loss regret.
- **Article placement.** Use the simplex on $m$ articles with uniform baseline and policies mapping contexts to distributions. A weak learner must satisfy Definition 12.1 for all cost vectors whose largest and smallest entries differ by at most one. For full click reward vectors $r_t\in[0,1]^m$, take loss $-r_t^\top x$, $D=\sqrt 2$, $G=\sqrt m$ and $d=m$. With fixed contexts and rewards, sampling articles from $x_t$ gives an expected click shortfall at most $6\sqrt{2}\,mT/(\gamma\sqrt N)+2\sqrt{2m}R/\gamma$ against any fixed policy mixture. Observing only the selected article's click would require additional analysis.
