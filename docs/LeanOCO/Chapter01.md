# Learning from expert advice

[Chapter 1 · Version 3.0 PDF](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=25)

[§1.3 of the book](https://www.ehazan.com/oco/OCO-v3.0.pdf#page=32) studies how much a learner loses relative to the best fixed expert. Lean indexes rounds from zero. The experts form a finite nonempty type. In the randomized statements the feedback table is fixed, and the learner draws from the current distribution at each round.

## The deterministic lower bound

[Theorem 1.1](../../LeanOCO/Chapter01/Experts.lean) uses two experts who always give opposite predictions. Given a deterministic policy, `opposite` builds the history by appending the opposite of the learner's prediction. The learner makes $T$ mistakes. The two constant experts make $T$ mistakes **between them**, so at least one makes at most $T/2$.

## Weighted majority and randomized weighted majority

[Theorem 1.2 and Lemmas 1.3–1.4](../../LeanOCO/Chapter01/Majority.lean) use the same normalized weights for both algorithms. A mistake discounts an expert's weight by $1-\varepsilon$. The proof identifies this update with exponentiated gradient at rate $-\log(1-\varepsilon)$ for binary losses. We take $0<\varepsilon\le 1/2$.

* `sampledLoss_eq` evaluates the expected loss by summing over the finite tree of expert draws. The distribution for the next round depends only on the observed losses.
* `rwm_refined` keeps the terminal probability $p_{T+1}(i)$ of expert $i$. With $L_i$ mistakes by this expert, the bound is $(1+\varepsilon)L_i+(\log N+\log p_{T+1}(i))/\varepsilon$.
* `majority_step` shows that when the majority errs, at least half the probability mass was wrong. Ties go to true. Thus `weighted_majority` gives twice the randomized bound.
* `expert_guarantees` selects a best expert. For $N\ge 2$ all weights stay positive, so $p_{T+1}(i)<1$ and the deterministic bound is strict. A single perfect expert gives equality at zero. Both non-strict bounds hold for $N=1$.

## Hedge

[Algorithm 1 and Theorem 1.5](../../LeanOCO/Chapter01/Experts.lean) use the [Chapter 5 exponential update](../../LeanOCO/Chapter05/Exponentiated.lean). The [EXP3 potential inequality](../../LeanOCO/Chapter06/Exp3.lean) also applies when all coordinates of the loss are known. With nonnegative losses and any positive rate, `hedge_second_order` gives

$$
\sum_{t=1}^T \langle p_t,\ell_t\rangle - \sum_{t=1}^T \ell_t(i)
\le \frac{\log N}{\eta} + \frac{\eta}{2} \sum_{t=1}^T \langle p_t,\ell_t^2\rangle.
$$

Here the square is coordinatewise. The theorem `hedge` recovers the book's coefficient $\eta$ by nonnegativity.
