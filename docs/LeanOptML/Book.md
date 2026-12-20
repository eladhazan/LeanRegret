# Optimization for Machine Learning · Proof index

The numbering follows [Version 1.0 of the lecture notes](https://www.ehazan.com/optml/OptML-v1.0.pdf). Click a declaration to open its proof or definition. The source column identifies the book that supplies the declaration. Both collections are part of this checkout. The notes use one-based round numbers for several algorithms whose Lean trajectories start at zero.

[All exercise solutions](../OptMLSolutions/README.md) · [Selected exercise results](Exercises.md) · [Shared proofs](../LeanOCO/Index.md#shared-proofs) · [OCO index](../LeanOCO/Book.md) · [Axiom audit](../../tests/LeanOptMLAudit.lean)

**Read a chapter in the PDF**  
[Ch. 1](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=11) · [Ch. 2](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=19) · [Ch. 3](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=31) · [Ch. 4](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=39) · [Ch. 5](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=51) · [Ch. 6](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=67) · [Ch. 7](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=77) · [Ch. 8](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=83) · [Ch. 9](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=87) · [Ch. 10](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=97) · [Ch. 11](https://www.ehazan.com/optml/OptML-v1.0.pdf#page=107)

| Number | Lean declaration | Source |
| --- | --- | --- |
| 1.1 | [additive\_hardness\_transfer](../../LeanOptML/MaxCut.lean#L209) | LeanOptML |
| 2.1 | [projection\_distance](../../LeanOptML/Chapter02.lean#L26) | LeanOptML |
| 2.2 | [optimality](../../LeanOptML/Chapter02.lean#L31) | LeanOptML |
| 2.3 | [strong\_comparisons](../../LeanOptML/Chapter02.lean#L47) | LeanOptML |
| 2.4 | [polyak\_book\_rates](../../LeanOptML/Sequence.lean#L199) | LeanOptML |
| 2.5 | [sequence\_rates](../../LeanOptML/Sequence.lean#L93) | LeanOptML |
| 3.1 | [backpropagation](../../LeanOptML/Backprop.lean#L197) | LeanOptML |
| 3.2 | [gd\_stationarity](../../LeanOptML/Chapter03.lean#L45) | LeanOptML |
| 3.3 | [convex\_gap](../../LeanOptML/Chapter03.lean#L75) | LeanOptML |
| 3.4 | [sgd\_stationarity](../../LeanOptML/Chapter03.lean#L119) | LeanOptML |
| 4.1 | [random\_iterate](../../LeanOptML/Chapter04.lean#L43) | LeanOptML |
| 4.2 | [online\_gradient\_descent](../../LeanOptML/Chapter04.lean#L69) | LeanOptML |
| 4.3 | [measure\_expected\_regret\_lower\_bound](../../LeanOCO/Chapter03/MeasureLowerBound.lean#L48) | LeanOCO |
| 4.4 | [strongly\_convex](../../LeanOptML/Chapter04.lean#L85) | LeanOptML |
| 4.5 | [stochastic\_gradient\_descent](../../LeanOptML/Chapter04.lean#L108) | LeanOptML |
| 5.1 | [deterministic\_lower\_bound](../../LeanOCO/Chapter01/Experts.lean#L32) | LeanOCO |
| 5.2 | [expert\_guarantees](../../LeanOCO/Chapter01/Majority.lean#L152) | LeanOCO |
| 5.3 | [weighted\_majority](../../LeanOCO/Chapter01/Majority.lean#L143) | LeanOCO |
| 5.4 | [rwm](../../LeanOCO/Chapter01/Majority.lean#L110) | LeanOCO |
| 5.5 | [hedge](../../LeanOCO/Chapter01/Experts.lean#L119) | LeanOCO |
| 5.6 | [bregman](../../LeanOCO/Chapter05/Bregman.lean#L23) | LeanOCO |
| 5.7 | [agile\_regret](../../LeanOptML/Chapter05.lean#L67) | LeanOptML |
| 6.1 | [trace\_increment](../../LeanOptML/Chapter06.lean#L31) | LeanOptML |
| 6.2 | [trace\_optimum](../../LeanOptML/Chapter06.lean#L46) | LeanOptML |
| 6.3 | [full\_adagrad](../../LeanOptML/Chapter06.lean#L103) | LeanOptML |
| 6.4 | [full\_benchmark](../../LeanOptML/Chapter06.lean#L67) | LeanOptML |
| 6.5 | [full\_regret\_trace](../../LeanOptML/Chapter06.lean#L92) | LeanOptML |
| 6.6 | [full\_energy](../../LeanOptML/Chapter06.lean#L75) | LeanOptML |
| 6.7 | [metric\_drift](../../LeanOptML/Chapter06.lean#L86) | LeanOptML |
| 6.8 | [diagonal\_adagrad](../../LeanOptML/Chapter06.lean#L116) | LeanOptML |
| 7.1 | [gd\_linear](../../LeanOptML/Epoch.lean#L27) | LeanOptML |
| 7.2 | [epochGD\_rate](../../LeanOptML/Chapter07.lean#L160) | LeanOptML |
| 7.3 | [epoch\_contraction](../../LeanOptML/Chapter07.lean#L67) | LeanOptML |
| 8.1 | [acceleration](../../LeanOptML/Chapter08.lean#L117) | LeanOptML |
| 8.2 | [distance\_step](../../LeanOptML/Chapter08.lean#L56) | LeanOptML |
| 8.3 | [coupled\_step](../../LeanOptML/Chapter08.lean#L75) | LeanOptML |
| 9.1 | [conditionalGradient\_rate\_on](../../LeanOptML/Chapter09.lean#L69) | LeanOptML |
| 10.1 | [IsSelfConcordant](../../LeanOptML/NewtonLocal.lean#L28) | LeanOptML |
| 10.2 | [dikin](../../LeanOptML/NewtonLocal.lean#L34) | LeanOptML |
| 10.3 | [hessian\_comparison\_of\_diagonal](../../LeanOptML/Polarization.lean#L171) | LeanOptML |
| 10.4 | [local\_distance](../../LeanOptML/NewtonLocal.lean#L157) | LeanOptML |
| 10.5 | [robustNewton\_bound](../../LeanOptML/Chapter10.lean#L159) | LeanOptML |
| 10.6 | [damped\_decrease](../../LeanOptML/Chapter10.lean#L39) | LeanOptML |
| 10.7 | [preconditioned\_hessian\_rate](../../LeanOptML/Preconditioner.lean#L56) | LeanOptML |
| 10.8 | [scaled\_inverse\_series](../../LeanOptML/Inverse.lean#L359) | LeanOptML |
| 10.9 | [singleEstimator](../../LeanOptML/Inverse.lean#L47) | LeanOptML |
| 10.10 | [recursiveEstimator](../../LeanOptML/Inverse.lean#L52) | LeanOptML |
| 11.1 | [fourier\_expansion](../../LeanOptML/Fourier.lean#L103) | LeanOptML |
| 11.2 | [Approximate](../../LeanOptML/Fourier.lean#L116) | LeanOptML |
| 11.3 | [parity\_obstruction](../../LeanOptML/Remarks.lean#L26) | LeanOptML |
| 11.4 | [sparse\_recovery](../../LeanOptML/Recovery.lean#L34) | LeanOptML |
| 11.5 | [penalized\_convex](../../LeanOptML/Remarks.lean#L80) | LeanOptML |
| 11.6 | [harmonica\_probability](../../LeanOptML/Chapter11.lean#L41) | LeanOptML |
| Algorithm 1 | [polyak](../../LeanOCO/Chapter02/Polyak.lean#L100) | LeanOCO |
| Algorithm 2 | [gd\_stationarity](../../LeanOptML/Chapter03.lean#L45) | LeanOptML |
| Algorithm 3 | [sgd\_stationarity](../../LeanOptML/Chapter03.lean#L119) | LeanOptML |
| Algorithm 4 | [ogd](../../LeanOCO/Chapter03/OGD.lean#L24) | LeanOCO |
| Algorithm 5 | [sgd](../../LeanOCO/Chapter03/SGD.lean#L31) | LeanOCO |
| Algorithm 6 | [hedge](../../LeanOCO/Chapter01/Experts.lean#L119) | LeanOCO |
| Algorithm 7 | [IsRFTLRun](../../LeanOCO/Chapter05/RFTL.lean#L28) | LeanOCO |
| Algorithm 8 | [IsAgileOMDRun](../../LeanOCO/Chapter05/MirrorDescent.lean#L26) | LeanOCO |
| Algorithm 9 | [fullAdaGrad](../../LeanOCO/Chapter05/Full.lean#L85) | LeanOCO |
| Algorithm 10 | [diagAdaGrad](../../LeanOCO/Chapter05/Diagonal.lean#L136) | LeanOCO |
| Algorithm 11 | [epochGD](../../LeanOptML/Chapter07.lean#L123) | LeanOptML |
| Algorithm 12 | [phase](../../LeanOptML/Chapter08.lean#L41) | LeanOptML |
| Algorithm 13 | [conditionalGradient](../../LeanOptML/Chapter09.lean#L47) | LeanOptML |
| Algorithm 14 | [robustNewton](../../LeanOptML/Chapter10.lean#L88) | LeanOptML |
| Algorithm 15 | [preconditioned](../../LeanOptML/Chapter10.lean#L180) | LeanOptML |

## Reading the statements

- **Chapter 1.** Each undirected edge is stored once. The proof checks the [range and regularity](../../LeanOptML/MaxCut.lean#L140) of the normalized fraction of uncut edges, its rational coefficients and its exact minimum. An [additive error of 1/40](../../LeanOptML/MaxCut.lean#L170) gives a cut of size at least 19/20 of the optimum. The hardness result takes Håstad’s MAX-CUT bound and closure of the algorithm class under the reduction as external inputs. The [exact reduction](../../LeanOptML/Chapter01.lean#L103) also remains available.
- **Chapter 2.** The four inequalities of Lemma 2.3 follow from [strong convexity](../../LeanOptML/Chapter02.lean#L47) and [smoothness](../../LeanOptML/Chapter02.lean#L53). The [supporting inequality](../../LeanOptML/StrongConvexity.lean#L25) is derived from Mathlib strong convexity. The general recurrence of Lemma 2.5 only needs to hold while the current gap is positive.
- **Chapter 3.** Backpropagation uses a register program of weighted accumulations and differentiable scalar operations. Arithmetic, register access and scalar derivatives have unit cost. The [empirical loss result](../../LeanOptML/Backprop.lean#L210) sums the visits over all examples. Lemma 3.3 also gives the [strongly convex bound](../../LeanOptML/Chapter03.lean#L83). Theorem 3.4 bounds the expected average of squared gradient norms before each update, which equals the expectation at an independent uniform index. The stochastic model states measurability and integrability conditions explicitly and tests unbiasedness against the current gradient.
- **Chapter 4.** For Lemma 4.1 an independent uniform index averages the risks of the predictions, including repeated predictions. The fresh-example identity uses product integration. Theorem 4.3 uses the one-dimensional instance of the random-sign lower bound, which suffices for the worst-case claim.
- **Chapter 5.** The prediction and expert guarantees are reused directly. Algorithm 8 has an [agile version](../../LeanOCO/Chapter05/MirrorDescent.lean#L26) and a [lazy version](../../LeanOCO/Chapter05/Bregman.lean#L92). The latter is equivalent to linearized RFTL. Theorem 5.7 takes the local dual pairing and the lower bound on the reverse divergence as hypotheses. It requires a gradient of the regularizer at the plays and allows a boundary comparator.
- **Chapter 6.** The matrix lemmas use positive semidefinite roots. A linear solve expresses the range condition for a singular matrix. The [cost identity](../../LeanOptML/Chapter06.lean#L39) shows why the choice of solution does not matter. The two benchmark minima concern the gradients observed by the run. The bounds with positive diameter apply to nontrivial domains. Regret on a singleton is zero.
- **Chapter 7.** An [epoch](../../LeanOptML/Epoch.lean#L61) projects onto the intersection of the constraint set and the current ball. The full gradient is the empirical mean. [The deterministic estimate](../../LeanOptML/Epoch.lean#L173) allows a boundary optimum. The [concentration proof](../../LeanOptML/Azuma.lean#L77) counts uniform sample sequences. A [union bound](../../LeanOptML/Azuma.lean#L168) allows each new center to depend on earlier samples. [The length estimate](../../LeanOptML/Length.lean#L55) shows that $C=2048$ suffices. The epoch count condition is $H/2^N\le\epsilon$. The arithmetic cost in the text assumes the stated gradient and projection costs.
- **Chapter 8.** Each phase starts the gradient sequence at the preceding average and resets the other sequence to the original point. The [phase bound](../../LeanOptML/Chapter08.lean#L87) and the [restart induction](../../LeanOptML/Chapter08.lean#L102) give the final rate at the end of each phase.
- **Chapter 9.** The rate applies after the first update with the two model inequalities on the constraint set. The [clipped recurrence](../../LeanOptML/Chapter09.lean#L36) works for every $H\ge 1$. For $H=1$ the [steps agree](../../LeanOptML/Chapter09.lean#L52) with LeanOCO’s. The [matrix completion example](../../LeanOptML/Chapter09.lean#L107) uses the determinant condition for a two-by-two matrix.
- **Chapter 10.** [Least squares](../../LeanOptML/LeastSquares.lean#L54) allows singular normal equations. The self-concordance analysis uses positive definite local norms on a convex domain with feasible open unit Dikin ellipsoids. It derives the mixed third derivative bound by polarization. In the [Newton model](../../LeanOptML/NewtonLocal.lean#L40) derivatives are specified along chords. A [spectral sandwich](../../LeanOptML/Chapter10.lean#L120) or [a relative direction error bound](../../LeanOptML/Chapter10.lean#L101) suffices. The two alternatives in the [iteration count](../../LeanOptML/Chapter10.lean#L64) can occur in any order. The gap is at most one before the first contracting step. Counting it gives $T\ge 1024M+64\ln(1/\epsilon)$ for $0<\epsilon<1$ and initial gap at most $M$.
- **Section 10.4.** The [first estimator](../../LeanOptML/Inverse.lean#L164) sums conditional means over a random depth. Its [absolute integrability](../../LeanOptML/Inverse.lean#L284) follows from the contraction of the sampled products. For the second estimator we prove the [truncated mean](../../LeanOptML/Inverse.lean#L120), [local bias](../../LeanOptML/Inverse.lean#L318), [batch variance](../../LeanOptML/Batch.lean#L59) and [accuracy of a sampled direction](../../LeanOptML/Sampled.lean#L53). The [whole-run bound](../../LeanOptML/Sampled.lean#L94) uses independent uniform draws from a finite population of component Hessians at each point. It allows failure on the exceptional sample tables. The direction is applied to the scaled gradient without forming the matrix.
- **Chapter 11.** Cube points are sets of negative coordinates. The [dictionary count](../../LeanOptML/Dictionary.lean#L24), [restricted search](../../LeanOptML/Dictionary.lean#L92) and [existence of the three minimizers](../../LeanOptML/LassoExistence.lean#L95) accompany the algorithm. Remark 11.3 links to parity as a counterexample to low-degree approximation. Remark 11.5 links to convexity of the penalized objective.
- **Proposition 11.4.** The [random restricted-isometry estimate](../../LeanOptML/Recovery.lean#L26) for bounded orthonormal systems is an external input from [Rauhut’s survey](https://www.mathc.rwth-aachen.de/~rauhut/files/LinzRauhut.pdf#page=27). We prove the [deterministic reduction](../../LeanOptML/RIP.lean#L168) to noisy basis pursuit, including the increase in sparsity and the noise factor. A [separate bound for Boolean samples](../../LeanOptML/Sensing.lean#L109) proves stability without that input, using a sample count quadratic in sparsity.
- **Theorem 11.6.** The [uniform sampling bound](../../LeanOptML/Coherence.lean#L72) and [deterministic optimization estimate](../../LeanOptML/Harmonica.lean#L211) give the guarantee for every positive tolerance on the same good sample table. This uses exact sparsity, bounded degree and noiseless labels. No random restricted-isometry assumption is needed.

The index covers the numbered results and algorithms. Exercises, bibliographic claims and general cost models are outside its scope. The build replays the Lean declarations and audits their axioms. The PDF prose itself is not machine-checked.
