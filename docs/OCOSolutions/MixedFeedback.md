# Exercise 6.2 · How much can a mixed action reveal?

[Solutions guide](https://www.ehazan.com/oco/solutions/OCO-Solutions.pdf#page=21) · [Proof index](README.md#chapter-6)

An exact mixed observation can encode an entire binary loss vector. A lower bound for algorithms that only play vertices would miss that possibility. The triangular discount turns the comparison between two environments into a binary statistical test.

## One observation

Draw a fresh uniform $Z$ on $[0,1]$. In the reference environment every arm costs $Z$. In the alternative, arm $i$ costs $Z-\varepsilon\min(Z,1-Z)$. The expected discount is $\varepsilon/4$.

For $a=\varepsilon x_t(i)$ and $b=(1-a)/2$, the observation in the alternative maps the two halves of the unit interval linearly onto $[0,b]$ and $[b,1]$. The reference probabilities of the left and right intervals are $(1-a)/2$ and $(1+a)/2$. Under the alternative both probabilities equal $1/2$. Conditional on either interval, the observation has the same uniform distribution in both environments. [Coin.lean](../../OCOSolutions/Coin.lean) proves the two integral identities for arbitrary test functions and the one-round comparisons.

## Two ways to finish

- **Entropy.** Pick an arm receiving expected weight at most $T/d$ under the reference law. The one-step entropy is at most $a^2$. Since $x_t(i)^2\le x_t(i)$, the total evidence is at most $\varepsilon^2T/d$. [EntropyCoin.lean](../../OCOSolutions/EntropyCoin.lean) iterates a logarithmic inequality for the score $2-4p/3$ of a future play with weight $p$. This proves the needed separation directly, including for randomized players. [Pinsker.lean](../../OCOSolutions/Pinsker.lean) proves the sharper shift bound $\sqrt{D/2}$ used in the guide for this observation model and an information budget $0<D\le 1/8$. Taking $D=1/9$ yields $1/2+\sqrt{1/18}<3/4$.
- **Elementary.** Fix a future round and forecast the weight assigned to a candidate good arm on that round. [Triangle.lean](../../OCOSolutions/Triangle.lean) bounds the expected decrease in the squared forecast under the reference law by $a^2$. The [shared forecast bound](../../LeanOptimization/Sampling/AdaptiveComparison.lean#L29) sums these one-step comparisons under the common reference law. Only earlier observations count. Averaging over the candidate arms and future rounds shows that some good arm receives less than three quarters of the expected total weight.

## What the theorem guarantees

Both proofs use the same [final step](../../OCOSolutions/Triangle.lean#L342) to convert the bound on expected arm weight into a fixed sequence.

Set $\varepsilon=\frac13\min(1,\sqrt{d/T})$. The loss sequence is chosen before the learner's seed is known. The same arm minimizes every loss and every coordinate lies in $[0,1]$. Both [entropy_lower_bound](../../OCOSolutions/EntropyCoin.lean#L256) and [mixed_feedback_lower_bound](../../OCOSolutions/Triangle.lean#L296) give one fixed sequence with expected regret strictly greater than

$$
\frac{1}{48}\min\{T,\sqrt{dT}\}.
$$

The earlier [quadratic discount](../../OCOSolutions/SimplexBandit.lean) remains available as an independent proof with constant $1/96$.
