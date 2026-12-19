# Boosting and regret

[Hazan, *Introduction to Online Convex Optimization*, Chapter 11, pp. 185–192](https://arxiv.org/pdf/1909.05207v3#page=207) · [Lean sources](../../LeanOCO/Chapter11)

## Definition 11.1 and the sampling model

[Reduction.lean](../../LeanOCO/Chapter11/Reduction.lean) treats binary classification with a realizable target $y$. For an ordered sample of $m$ inputs, a policy assigns a probability vector to the training indices. A weak call draws $k$ labeled examples independently with replacement from this vector and returns a classifier. The weak algorithm is deterministic given those $k$ examples. Its failure probability is at most $\beta$ under every reweighting, where failure means weighted error **strictly greater** than $1/2-\gamma$. This allows equality in the weak guarantee, as in Definition 11.1.

[Strong.lean](../../LeanOCO/Chapter11/Strong.lean#L165) formalizes the distributional hypothesis `WeakPAC` on a finite input domain. The lemma `push_iid_prob` proves that drawing indices and reading off the corresponding inputs gives the same joint law as independent sampling from their induced distribution. Thus `WeakPAC.reweight` supplies exactly the weak guarantee used on the sampling tree, including for repeated inputs.

The probability of a transcript is evaluated by nested finite sums. The policy's state changes after observing each classifier, so the calls need not be mutually independent. Conditional on the current state the failure bound applies to the next call. Induction bounds the probability that any call fails by $T\beta$.

## Algorithm 34 and Theorem 11.2

The OCO player minimizes the indicator of **correctness** $r_t(i)=\mathbf 1\{h_t(x_i)=y(x_i)\}$, as in the pseudocode. This directs weight toward the examples still being misclassified. With successful calls and regret at most $B$ against each example, each [signed vote margin](../../LeanOCO/Chapter11/Reduction.lean#L122) satisfies

$$
y(x_i)\sum_{t=1}^T h_t(x_i)
=2\sum_{t=1}^T r_t(i)-T
\ge 2(T\gamma-B).
$$

Labels in this display are encoded as $\pm1$. Thus $B<T\gamma$ suffices for perfect training accuracy. The book's $B\le T\gamma/2$ and $\beta=\delta/T$ give training failure probability at most $\delta$. The proof compares with each example directly and avoids choosing a distribution on a possibly empty set of mistakes.

[EG.lean](../../LeanOCO/Chapter11/EG.lean) instantiates the policy with the normalized exponential update from Chapter 5. Updating the signed cost $2r_t-1$ at rate $\eta$ equals updating $r_t$ at rate $2\eta$. The [log-weight inequality from Chapter 8](../../LeanOCO/Chapter08/Hoeffding.lean) gives

$$
B\le \frac{\log m}{2\eta}+\frac{T\eta}{4}.
$$

With $\eta=\gamma$ and $T=\lceil 2\log(m)/\gamma^2\rceil$, [`rounds_spec`](../../LeanOCO/Chapter11/Rates.lean#L30) gives the stated budget $B\le T\gamma/2$ for $m\ge2$ and $0<\gamma\le1/2$. With $\eta=2\gamma$, the strict condition $2\gamma^2T>\log m$ suffices for a positive margin.

## Algorithm 35

[AdaBoost.lean](../../LeanOCO/Chapter11/AdaBoost.lean) analyzes the data-dependent coefficient $\alpha_t=\tfrac12\log((1-\varepsilon_t)/\varepsilon_t)$. Since every example has positive weight, $\varepsilon_t=0$ means the classifier is correct everywhere on the sample, and $\varepsilon_t=1$ means the flipped classifier is correct everywhere. The algorithm returns $h_t$ or $-h_t$ at the first such round, before evaluating the logarithm. The sampling tree pads stopped runs with unused draws.

If $0<\varepsilon_t<1$ throughout, the weight normalizer satisfies $Z_t^2=4\varepsilon_t(1-\varepsilon_t)\le e^{-4\gamma^2}$ on successful calls. Iterating yields

$$
\frac1m\sum_{i=1}^m
\exp\left(-y(x_i)\sum_{t=1}^T \alpha_t h_t(x_i)\right)
\le e^{-2\gamma^2T}.
$$

An erroneous or tied vote contributes at least $1/m$ to the left side. Consequently $2\gamma^2T>\log m$ and $\beta=\delta/T$ give zero training error with probability at least $1-\delta$. The coefficient rule itself uses no input $\gamma$.

## Generalization of the unweighted vote

[Selection.lean](../../LeanOCO/Chapter11/Selection.lean#L71) fixes $k=k(\gamma,1/2)$. At a given round, take $r=\lceil\log_2(T/\delta)\rceil$ independent blocks of $k$ examples and retain the classifier of least weighted error. It can miss the edge only if all $r$ calls miss it. The conditional failure probability is at most $2^{-r}\le\delta/T$.

[Generalization.lean](../../LeanOCO/Chapter11/Generalization.lean#L36) reconstructs Algorithm 34's vote from the $T$ retained blocks, in order and allowing repetitions. Each retained block determines its classifier. The unused blocks and the rule that selected the winner play no role in decoding. AdaBoost's adaptive voting coefficients are outside this argument.

For each of the at most $m^{Tk}$ ordered choices, conditioning on those examples leaves at least $m-Tk$ independent observations. By [Chapter 9's compression estimate](../../LeanOCO/Chapter09/Compression.lean), the probability that a consistent vote has error above $\epsilon$ is at most $\delta$ whenever $Tk<m$ and

$$
Tk\log m+\log(1/\delta)\le\epsilon(m-Tk).
$$

Training fails with probability at most $\delta$. The compression bound adds at most $\delta$ for the event that the vote fits the sample but its population error exceeds $\epsilon$. For $m\ge2$, $k\ge1$, $0<\gamma\le1/2$ and $0<\delta<1$, [`eg_amplified`](../../LeanOCO/Chapter11/Amplified.lean#L63) proves the following bound over the sample and all weak calls with the rounded horizon above.

$$
\Pr\left[\operatorname{err}_{\mathcal D}(\bar h)>
\frac{16 k \log^2(m/\delta)}{\gamma^2 m}\right]\le 2\delta.
$$

[`weak_pac_to_strong`](../../LeanOCO/Chapter11/Strong.lean#L184) also proves improper PAC learnability on finite domains by selecting a consistent vote from a finite list. That separate existence proof makes no claim of efficiency.

## Exercises

**1. Projected OGD.** [Gradient.lean](../../LeanOCO/Chapter11/Gradient.lean#L79) constructs the simplex policy and applies Chapter 3 to prove regret at most $3\sqrt{mT}$. The [training guarantee](../../LeanOCO/Chapter11/Gradient.lean#L131) follows after $\lceil36m/\gamma^2\rceil$ rounds, with one weak call and one projection per round.

**4. Sample complexity.** For $0<\epsilon\le1$, write $a=16k/(\gamma^2\epsilon)$. [SampleSize.lean](../../LeanOCO/Chapter11/SampleSize.lean#L49) proves that $m\ge16a\log^2(a/\delta)$ makes the displayed error threshold at most $\epsilon$. The theorem [`exercise4`](../../LeanOCO/Chapter11/Amplified.lean#L83) applies this estimate to the randomized booster.

Exercise 2 is an empirical MNIST project. Exercise 3 asks for a proposed agnostic formulation without a proof.
