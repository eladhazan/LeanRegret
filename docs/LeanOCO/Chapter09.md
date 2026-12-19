# Learning theory and generalization

[Hazan, *Introduction to Online Convex Optimization*, Chapter 9, pp. 151–167](https://arxiv.org/pdf/1909.05207v3#page=173) · [Lean sources](../../LeanOCO/Chapter09)

For a predictor $h$ and labeled example $z=(x,y)$, write $L(h)=\mathbb E_z\ell(h,z)$. The proofs of Theorems 9.4, 9.5, 9.7 and 9.9 work on general probability spaces under the hypotheses below. A second set of proofs uses a [finite law](../../LeanOCO/Chapter09/Law.lean) with independent draws and allows examples of mass zero. The data support can be finite even when the hypothesis class is infinite.

## No free lunch

[Theorem 9.1](../../LeanOCO/Chapter09/NoFreeLunch.lean) holds for a deterministic learner of binary labels on any nonempty finite domain $X$. For each tuple of $m$ inputs, pair the target concept with the one that flips every label outside the sample. The learner sees identical examples. On each unseen point the two mistakes sum to one. Averaging over all targets and then choosing a maximizer gives a realizable concept $C$ such that

$$
\mathbb E_S L(A(S))\ge \frac12\left(1-\frac{m}{|X|}\right).
$$

For $|X|\ge 2m$, the probability of error at least $1/10$ is at least $1/6$. This improves the $1/10$ probability in the statement. Increasing the domain size also gives the expectation bound in Exercise 1.

## Finite classes and PAC learning

[Definitions 9.2–9.3](../../LeanOCO/Chapter09/PAC.lean) use proper learning. For the realizable guarantee the distribution must admit a zero-risk predictor, as discussed immediately after Definition 9.2. In [Definition 9.3](../../LeanOCO/Chapter09/PAC.lean#L34), a single event of probability at least $1-\delta$ gives $L(A(S_T))\le L(h)+\epsilon$ for every $h\in H$. Equivalently, $L(A(S_T))\le\inf_{h\in H} L(h)+\epsilon$ on that event. The infimum need not be attained or equal zero.

[Theorem 9.4](../../LeanOCO/Chapter09/MeasureERM.lean) assumes that for each fixed $h$ the observed losses are measurable up to a null set, independent across rounds and have common mean $L(h)$. The losses of different hypotheses on the same example can be dependent. For a finite nonempty $H$, losses in $[0,1]$, $\epsilon,\delta>0$ and positive $T$, empirical risk minimization succeeds with probability at least $1-\delta$ when

$$
T\ge \frac{8}{\epsilon^2}\log\frac{2|H|}{\delta}.
$$

Mathlib's Hoeffding bound and a union bound control the deviations of all empirical losses from their means by $\epsilon/2$. Apply this once to the empirical minimizer and once to a comparator. The [finite-law proof](../../LeanOCO/Chapter09/PAC.lean) compares directly to a risk minimizer and needs only $\log(|H|/\delta)$ in the sample bound.

## Online to batch

[Algorithm 29](../../LeanOCO/Chapter09/Generalization.lean) averages the $T$ predictions made before observing each new example. [Theorem 9.5](../../LeanOCO/Chapter09/MeasureBatch.lean) assumes convex population risk on the feasible set. Each observed loss lies in $[0,1]$ and has the corresponding risk as its conditional mean given the entire previous history. The proof constructs a martingale starting at zero for the learner and another for the comparator. If the empirical regret against $u$ is at most $R$ on every sample, then for $0<\delta\le 1$,

$$
\Pr\left\{L(\bar h)>L(u)+\frac RT+\sqrt{\frac{8\log(2/\delta)}T}\right\}\le\delta.
$$

Each one-sided tail costs at most $\delta/2$. Jensen's inequality transfers the bound to the averaged prediction. The accuracy form, `measure_online_confidence`, splits the error budget between $R/T\le\epsilon/2$ and $T\ge32\log(2/\delta)/\epsilon^2$. In the [finite i.i.d. proof](../../LeanOCO/Chapter09/Generalization.lean), replacing the current draw with an independent copy proves conditional centering from predictability. Combining the gaps into one martingale gives the slightly sharper logarithm $\log(1/\delta)$.

In this finite version, for a target error $\epsilon>0$, `online_confidence` gives the explicit sufficient conditions $R/T\le\epsilon/2$ and $T\ge32\log(1/\delta)/\epsilon^2$. The split leaves room for both sources of error.

## Martingales

[Definition 9.6 and Theorem 9.7](../../LeanOCO/Chapter09/Azuma.lean) give each one-sided bound $e^{-c^2/(2T)}$ and the two-sided bound $2e^{-c^2/(2T)}$ for increments bounded by one and $c\ge0$. The finite proof tests centering against functions of the past. The exponential chord through the endpoints gives the conditional moment bound via $\cosh(a)\le e^{a^2/2}$.

[The general version of Theorem 9.7](../../LeanOCO/Chapter09/MeasureAzuma.lean) works on any probability space, with a real martingale adapted to an arbitrary filtration indexed by the natural numbers. The increment bound only needs to hold almost surely. The proof uses conditional expectations to cancel the linear term in the exponential chord bound and proves integrability of the exponential factors along the way.

**Equation (9.2).** The two tail probabilities need not agree. For one step from zero, take $+1$ with probability $1/3$ and $-1/2$ with probability $2/3$. The increment is centered and bounded by one. At threshold $3/4$ the upper tail is $1/3$ and the lower tail is zero. Apply the same exponential argument to the negated martingale to get the second inequality.

## Compression

[Theorem 9.9](../../LeanOCO/Chapter09/MeasureCompression.lean) considers $k$ distinct positions in an i.i.d. sample of size $T>k$. The decoded error sets and the bad event for each fixed subset must be measurable. For $0\le\epsilon\le1$,

$$
\Pr\{\text{some consistent decoding has risk}>\epsilon\}
\le \binom{T}{k}(1-\epsilon)^{T-k}\le T^k e^{-\epsilon(T-k)}.
$$

For a fixed choice of positions, the decoder sees the selected examples. The $T-k$ remaining examples are independent tests. Fubini's theorem bounds the probability of agreement on all of them for a bad decoding. A union bound lets the learner choose the subset after seeing all the data. The [finite-law version of Definition 9.8 and Theorem 9.9](../../LeanOCO/Chapter09/Compression.lean) also permits ordered tuples with repetitions and uses the $T^k$ bound.

For $0<\delta\le1$ the bound gives risk at most $(k\log T+\log(1/\delta))/(T-k)$. The chapter's simpler $8k\log(T/\delta)/T$ conclusion also holds for $1\le k<T$. Whenever a consistent compression exists, the conclusion applies to every consistent choice.

## Exercises 1–3

[Exercises.lean](../../LeanOCO/Chapter09/Exercises.lean) gives three applications.

1. For fixed $m$ and $\epsilon>0$, choose a finite domain with more than $m/(2\epsilon)$ points. Every learner then has a realizable target on which its expected risk is at least $1/2-\epsilon$.
2. With probability $\rho$ replace the binary label by a fresh fair coin. The original target has risk exactly $\rho/2$ under this noisy law. For a finite class containing the target, the same sample size as in Theorem 9.4 gives ERM risk at most $\rho/2+\epsilon$ with probability at least $1-\delta$.
3. Equation (9.3) follows because both the expected loss and the observed loss lie in $[0,1]$.

## Exercises 4–7

4. [Hinge loss](../../LeanOCO/Chapter09/Hinge.lean). For unit-bounded examples and signed labels, divide the hinge loss by $1+B$ on the ball of radius $B$. Projected OGD and the finite online-to-batch bound give a feasible predictor and an explicit sample size for excess hinge risk at most $\epsilon$ with confidence $1-\delta$. The verified single pass maintains the current iterate and a running sum. Each of the $T$ steps takes one projection and one hinge update. In $d$ dimensions the dot product, vector operations and projection onto a Euclidean ball take $O(d)$ arithmetic operations per step.
5. [Random iterate](../../LeanOCO/Chapter09/RandomIterate.lean). Under finite data and seed laws, expected regret at most $C\sqrt{T\log |H|}$ gives success probability at least $1/2$ for a uniformly chosen iterate when $T\ge4C^2\log |H|/\epsilon^2$. The reduction uses the assumed efficient learner and one uniform index. The arithmetic costs here are explanatory. Lean does not model machine execution time.
6. [Rectangles](../../LeanOCO/Chapter09/Rectangle.lean). Four positions suffice. The decoder takes the bounding box of the positive examples and returns the empty rectangle if none are positive.
7. [Homogeneous hyperplanes](../../LeanOCO/Chapter09/Hyperplane.lean). With ties labeled positive, rescale to give every negative a unit margin. Helly's theorem and uniqueness of projection show that at most $d$ constraints determine the minimum-norm feasible vector. Extra positions can be added to reach size $d$. Definition 9.8 allows the all-positive decoder obtained from the zero vector.
