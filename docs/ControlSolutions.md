# Introduction to Online Control · Exercise proofs

[Illustrated textbook, version 1.2 β](https://www.ehazan.com/control/Online-Control-v1.2-beta.pdf) · [Solutions PDF](https://www.ehazan.com/control/solutions/Control-Solutions.pdf) · [Book results](OnlineControl.md) · [Lean audit](../tests/ControlSolutions.lean)

Import `ControlSolutions` for the exercise proofs. All 67 numbered exercises appear below. Chapter 1 has no numbered exercises. Each entry links to the written solution and the Lean declarations, with the hypotheses needed to apply them. Some arguments combine several formal results with steps explained in the text.

**Chapters**   [2](#ex-2.1) · [3](#ex-3.1) · [4](#ex-4.1) · [5](#ex-5.1) · [6](#ex-6.1) · [7](#ex-7.1) · [8](#ex-8.1) · [9](#ex-9.1) · [10](#ex-10.1) · [11](#ex-11.1) · [12](#ex-12.1) · [13](#ex-13.1) · [14](#ex-14.1) · [15](#ex-15.1)

<a name="ex-2.1"></a>

### 2.1 · Eliminating the clause controls

The integer polynomial has degree at most six and uses just the variable controls. LeanRegret proves the reduction. The companion sharpens the unsatisfiable gap to 1/64. The size estimate and the standard hardness of 3SAT are background.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=4)

- [`Sextic.gap`](../ControlSolutions/Sextic.lean#L13)
- [`Hardness.sextic_reduction`](../LeanControl/QuarticReduction.lean#L194)

<a name="ex-2.2"></a>

### 2.2 · Equilibria of a normalized linear map

The nonzero classification takes an eigenbasis as explicit data in Frame. The real distinguished coordinate, complex transverse coordinates and reconstruction map are inputs. At zero, failure of attraction uses a nonzero left eigenfunctional for a nonzero eigenvalue. The existence of these data from diagonalizability is explained in the text.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=4)

- [`Normalized.Frame.stable_iff`](../ControlSolutions/Normalized.lean#L124)
- [`Normalized.Frame.attractive_iff`](../ControlSolutions/Normalized.lean#L152)
- [`Origin.fixed`](../ControlSolutions/Origin.lean#L24)
- [`Origin.global_zero`](../ControlSolutions/Origin.lean#L26)
- [`Origin.unstable`](../ControlSolutions/Origin.lean#L57)
- [`Origin.not_attractive`](../ControlSolutions/Origin.lean#L102)
- [`Normalized.fixed_iff`](../ControlSolutions/Normalized.lean#L16)
- [`Normalized.global_impossible`](../ControlSolutions/Normalized.lean#L21)
- [`Normalized.Frame.orbit`](../ControlSolutions/Normalized.lean#L68)

<a name="ex-2.3"></a>

### 2.3 · Vaccination and the choice of target

Positive rates, the full simplex, nonnegative controls and trajectories. The proof includes the first-step obstruction and the uniqueness of the common target. Stabilization means convergence from each starting state.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=6)

- [`SIR.stabilizable_iff`](../ControlSolutions/SIR.lean#L134)
- [`SIR.not_controllable`](../ControlSolutions/SIR.lean#L61)

<a name="ex-2.4"></a>

### 2.4 · The double integrator

No disturbances and a positive time step. The real-pole test includes repeated roots. The feedback uses the minus sign in the exercise.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=6)

- [`Integrator.reach`](../ControlSolutions/Integrator.lean#L20)
- [`Integrator.deadbeat`](../ControlSolutions/Integrator.lean#L29)
- [`Integrator.criterion`](../ControlSolutions/Integrator.lean#L70)
- [`Integrator.converge`](../ControlSolutions/Integrator.lean#L105)
- [`Integrator.deadbeat_poles`](../ControlSolutions/Integrator.lean#L89)

<a name="ex-3.1"></a>

### 3.1 · Convergence of a finite Markov chain

Finite nonempty state space. Lean derives convergence from irreducibility and aperiodicity via a common column of a power. The solution also gives the requested spectral proof.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=7)

- [`MDP.eigenvectors`](../ControlSolutions/MDP.lean#L19)
- [`MDP.eigenvalue_bound`](../ControlSolutions/MDP.lean#L27)
- [`MDP.mixing`](../ControlSolutions/MDP.lean#L45)

<a name="ex-3.2"></a>

### 3.2 · Value iteration with signed rewards

Finite discounted model with rewards bounded in absolute value by B. The formal comparison allows randomized history-dependent policies. The rate starts from zero.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=7)

- [`MDP.signed_optimum`](../ControlSolutions/MDP.lean#L87)
- [`MDP.signed_iteration`](../ControlSolutions/MDP.lean#L143)

<a name="ex-3.3"></a>

### 3.3 · Greedy actions at the optimum

The greedy policy may choose any maximizing action at each state. The formal optimality statement uses the chapter’s nonnegative rewards. The written contraction argument also works with bounded signed rewards.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=8)

- [`MDP.greedy`](../ControlSolutions/MDP.lean#L162)

<a name="ex-3.4"></a>

### 3.4 · Detailed balance

Summing pairwise balance proves invariance even without assuming normalization.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=8)

- [`MDP.balance`](../ControlSolutions/MDP.lean#L52)

<a name="ex-3.5"></a>

### 3.5 · Increasing value iterates

The initial vector is a Bellman subsolution. The conclusion includes both monotonicity and the upper bound for every iterate.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=8)

- [`MDP.increasing`](../ControlSolutions/MDP.lean#L170)

<a name="ex-4.1"></a>

### 4.1 · Linear feedback from stabilizing trajectories

Finite-dimensional real state space. The proof constructs the block certificate and derives stationary linear feedback from a single stabilizing policy.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=9)

- [`Stabilization.certificate_of_trajectories`](../LeanControl/Stabilization.lean#L60)
- [`Stabilization.stabilizable_iff`](../LeanControl/Stabilization.lean#L359)
- [`Stabilization.policy_stabilizable_iff`](../LeanControl/StabilizingPolicy.lean#L36)

<a name="ex-4.2"></a>

### 4.2 · The spectral radius and powers of a matrix

Lean transfers Gelfand’s formula to arbitrary matrix norms using an injective linear embedding. The written proof instead rescales an upper triangular representation.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=9)

- [`Spectrum.powers`](../ControlSolutions/Spectrum.lean#L20)
- [`Spectrum.root_any`](../ControlSolutions/Spectrum.lean#L52)

<a name="ex-4.3"></a>

### 4.3 · A product of two nilpotent matrices

Two explicit real 2 by 2 matrices have individual radii zero and product radius one.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=9)

- [`Spectrum.product`](../ControlSolutions/Spectrum.lean#L69)

<a name="ex-4.4"></a>

### 4.4 · Reversibility of Gaussian dynamics

For a stable drift, Lean checks pointwise detailed balance for a positive normalized density, including integrability. The passage from an arbitrary stationary law to its continuous density is explained in the text.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=10)

- [`GaussianBalance.reversible_iff`](../LeanControl/GaussianBalance.lean#L119)

<a name="ex-4.5"></a>

### 4.5 · From bounded disturbances to geometric decay

The proofs assume γ ≥ 1 and bounded responses to all unit inputs and initial states. They give the decay rate and spectral bound and rule out the same ratio for the Euclidean shift. The sharp scalar example is an additional observation in the guide.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=10)

- [`FiniteMemory.decay_of_stability`](../LeanControl/FiniteMemory.lean#L717)
- [`ControlExamples.radius_bound`](../LeanControl/ControlExamples.lean#L85)
- [`ControlExamples.shift_example`](../LeanControl/ControlExamples.lean#L48)
- [`ControlExamples.radius_lt_one`](../LeanControl/ControlExamples.lean#L61)

<a name="ex-4.6"></a>

### 4.6 · When zero control suffices

A strict contraction needs no control. Full actuation gives a counterexample even in dimension one.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=10)

- [`Spectrum.sufficient`](../ControlSolutions/Spectrum.lean#L100)
- [`Spectrum.cancel`](../ControlSolutions/Spectrum.lean#L118)
- [`Spectrum.unnecessary`](../ControlSolutions/Spectrum.lean#L126)

<a name="ex-5.1"></a>

### 5.1 · Time-varying linear quadratic control

Stage-dependent dynamics, costs and fresh centered disturbances with finite second moments. The recursion counts the remaining stages. Optimality is over policies with integrable continuation costs.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=11)

- [`FiniteLQR.varying`](../ControlSolutions/FiniteLQR.lean#L76)
- [`FiniteLQR.unique`](../ControlSolutions/FiniteLQR.lean#L34)

<a name="ex-5.2"></a>

### 5.2 · Average cost with persistent noise

Stabilizability, positive definite costs and fresh centered noise with finite second moments. The lower bound is uniform over finite-horizon admissible policies. The optimal feedback attains the limiting trace cost. Gaussianity is unnecessary.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=11)

- [`Average.equation`](../ControlSolutions/Average.lean#L72)
- [`Average.lower`](../ControlSolutions/Average.lean#L81)
- [`Average.attains`](../ControlSolutions/Average.lean#L118)
- [`Average.optimal`](../ControlSolutions/Average.lean#L156)

<a name="ex-5.3"></a>

### 5.3 · A semidefinite state cost

Semidefinite state cost is enough. The control cost is positive definite and the minimizing action remains unique.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=12)

- [`FiniteLQR.control_pd`](../ControlSolutions/FiniteLQR.lean#L24)
- [`FiniteLQR.semidefinite`](../ControlSolutions/FiniteLQR.lean#L121)

<a name="ex-5.4"></a>

### 5.4 · A saddle point for robust control

The storage inequalities in Theorem 5.3 are hypotheses. Lean checks the one-stage and finite-horizon saddle inequalities with the disturbance penalty given by a symmetric form.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=12)

- [`Quadratic.robust_saddle`](../LeanControl/Quadratic.lean#L458)
- [`Quadratic.one_stage_saddle`](../LeanControl/Quadratic.lean#L396)

<a name="ex-5.5"></a>

### 5.5 · Convex quadratic forms

Real matrices in finite dimension. The proof checks convexity on the full space exactly when the symmetric part is positive semidefinite.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=12)

- [`Convex.criterion`](../ControlSolutions/Convex.lean#L35)

<a name="ex-6.1"></a>

### 6.1 · A single step size for a known horizon

The fixed-step regret inequality holds against every feasible comparator with bounded supporting gradients.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=13)

- [`ChapterSix.tuned_ogd`](../LeanControl/ChapterSix.lean#L66)

<a name="ex-6.2"></a>

### 6.2 · How many affine pieces can a control law have?

For strictly ordered scalar thresholds, Lean proves that all 2T+1 distinct affine formulas occur on open intervals and that the list covers every input. In any dimension it verifies the convex graph cover, uniqueness and affine interpolation for each sign pattern. Coordinate normals attain 3^T distinct formulas on nonempty open regions.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=13)

- [`Hinges.optimal`](../ControlSolutions/Hinges.lean#L32)
- [`Hinges.ramp`](../ControlSolutions/Hinges.lean#L192)
- [`Hinges.distinct_ramps`](../ControlSolutions/Hinges.lean#L218)
- [`Hinges.cover`](../ControlSolutions/Hinges.lean#L161)
- [`Hinges.convex_graph`](../ControlSolutions/Hinges.lean#L145)
- [`Hinges.unique`](../ControlSolutions/Hinges.lean#L170)
- [`Hinges.affine_on`](../ControlSolutions/Hinges.lean#L178)
- [`Hinges.count`](../ControlSolutions/Hinges.lean#L167)
- [`Hinges.plateau`](../ControlSolutions/Plateaus.lean#L46)
- [`Hinges.scalar_count`](../ControlSolutions/Plateaus.lean#L67)
- [`Hinges.scalar_cover`](../ControlSolutions/Plateaus.lean#L83)
- [`Sharp.clip_optimal`](../ControlSolutions/Sharp.lean#L28)
- [`Sharp.affine`](../ControlSolutions/Sharp.lean#L52)
- [`Sharp.attained`](../ControlSolutions/Sharp.lean#L58)
- [`Sharp.distinct`](../ControlSolutions/Sharp.lean#L83)
- [`Sharp.sharp`](../ControlSolutions/Sharp.lean#L92)

<a name="ex-6.3"></a>

### 6.3 · Stability with time-varying feedback

The gain argument allows time-varying closed-loop and input matrices, with the coefficient budget independent of the input bound.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=14)

- [`ChapterSix.dac_stability`](../LeanControl/ChapterSix.lean#L117)

<a name="ex-6.4"></a>

### 6.4 · Restoring the baseline controller

Restoring feedback gives the original dynamics for both policies and a maximum-norm error factor of 1 + ‖K₀‖.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=14)

- [`ChapterSix.restore_feedback`](../LeanControl/ChapterSix.lean#L137)

<a name="ex-7.1"></a>

### 7.1 · Convexity under an affine map

The affine composition is convex on the full space.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=15)

- [`Policies.affine`](../ControlSolutions/Policies.lean#L18)

<a name="ex-7.2"></a>

### 7.2 · Smoothness and strong convexity

Lean uses the operator norm of the Fréchet derivative, equivalent to the Euclidean gradient norm. It proves the chain rule and smoothness bound, then checks the scalar zero-map counterexample.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=15)

- [`Policies.smooth`](../ControlSolutions/Policies.lean#L29)
- [`Policies.collapse`](../ControlSolutions/Policies.lean#L43)

<a name="ex-7.3"></a>

### 7.3 · The affine state map

The fixed-policy state splits into its baseline from any initial condition and the sum of linear responses to the blocks. Lean uses recursive coefficients for the products in the displayed expansion.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=15)

- [`GPC.Plant.affine_state`](../LeanControl/ChapterSeven.lean#L209)

<a name="ex-7.4"></a>

### 7.4 · Replaying a nonlinear system

The nonlinear replay and projected update take the history correction, gradient oracle and projection as inputs. Lean proves exact replay of a fixed policy on recovered residuals. The exercise asks for no performance guarantee.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=16)

- [`Policies.exact_replay`](../ControlSolutions/Policies.lean#L82)

<a name="ex-7.5"></a>

### 7.5 · Absorbing the stabilizing feedback

The feedback reduction preserves states, costs and regret for changing parameters and transfers convexity and Lipschitz bounds. Lean proves the rate at the transformed step size. For the printed step it transfers subgradients to the original plant and invokes the library's GPC bound.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=16)

- [`Policies.same`](../ControlSolutions/Policies.lean#L106)
- [`Policies.same_regret`](../ControlSolutions/Policies.lean#L119)
- [`Policies.transformed_conditions`](../ControlSolutions/Policies.lean#L126)
- [`Policies.reduction_bound`](../ControlSolutions/Policies.lean#L159)
- [`Policies.printed_bound`](../ControlSolutions/Policies.lean#L169)

<a name="ex-8.1"></a>

### 8.1 · How long to explore

The formal results cover the block experiment, bounded-start residuals and fitted regret for a projected replay run, the transient after actions agree, and finite-horizon rate and probability accounting. The text connects these results by specializing the coefficients to a DAC, bounding exploration costs and choosing a sufficiently long horizon.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=17)

- [`Identification.identify_azuma`](../LeanControl/ChapterEight.lean#L136)
- [`WarmStart.warm_residual`](../ControlSolutions/WarmStart.lean#L67)
- [`WarmStart.warm_regret`](../ControlSolutions/WarmStart.lean#L98)
- [`WarmStart.reset`](../ControlSolutions/WarmStart.lean#L220)
- [`WarmStart.block_count`](../ControlSolutions/WarmStart.lean#L258)
- [`WarmStart.epoch`](../ControlSolutions/WarmStart.lean#L273)
- [`WarmStart.simultaneous`](../ControlSolutions/WarmStart.lean#L294)
- [`Identification.identify_book`](../LeanControl/IdentificationBounds.lean#L29)

<a name="ex-8.2"></a>

### 8.2 · Doubling without resetting the plant

For a fresh sign experiment with a bounded inherited state, Lean bounds the moment perturbation and verifies the two estimates. The text applies these estimates conditionally, sets the cutoff for short epochs and pads the final costs. Given a bound on first failures and the one-epoch regret bound (including any final prefix), Lean sums both across the doubling schedule.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=18)

- [`WarmProbe.observed_bias`](../ControlSolutions/WarmProbe.lean#L113)
- [`WarmProbe.warm_azuma`](../ControlSolutions/WarmProbe.lean#L153)
- [`WarmStart.epoch`](../ControlSolutions/WarmStart.lean#L273)
- [`Epochs.allocation`](../ControlSolutions/Epochs.lean#L16)
- [`Epochs.geometric`](../ControlSolutions/Epochs.lean#L42)
- [`Epochs.prefix_bound`](../ControlSolutions/Epochs.lean#L69)
- [`Epochs.doubling`](../ControlSolutions/Epochs.lean#L93)

<a name="ex-8.3"></a>

### 8.3 · Perturbed least squares

Lean uses the least-squares normal equations to remove the orthogonal residual. The operator-norm inequality holds for every minimizer under the stated singular-value gap.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=18)

- [`Identification.least_squares_perturbation`](../LeanControl/LeastSquaresPerturbation.lean#L102)

<a name="ex-9.1"></a>

### 9.1 · Transferring a regret bound

Comparator-wise transfer for a single common history with a cumulative approximation bound. Taking the supremum over the target class gives the regret statement.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=19)

- [`prediction_transfer`](../LeanControl/Learning.lean#L40)

<a name="ex-9.2"></a>

### 9.2 · Prediction from fixed inputs

Projection onto the subspace of constants, with centered process and measurement noises modeled by orthogonality. The bound is proved in every direction in the Hilbert space of scalar random variables.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=19)

- [`Filters.open_loop_mean`](../ControlSolutions/Filters.lean#L18)

<a name="ex-9.3"></a>

### 9.3 · A truncated open-loop predictor

The zero output window and the given input blocks give identical predictions for every input history, with the stated norm budget.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=19)

- [`Filters.fir`](../ControlSolutions/Filters.lean#L47)

<a name="ex-9.4"></a>

### 9.4 · A gradient bound for square loss

Checks the stacked-history and residual bounds, then the adjoint gradient and projected regret. The text instantiates the block sizes with Frobenius norms, substitutes the lag bounds, and covers the zero cases.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=19)

- [`Filters.stacked`](../ControlSolutions/Filters.lean#L167)
- [`Filters.residual`](../ControlSolutions/Filters.lean#L178)
- [`Filters.gradient_descent`](../ControlSolutions/Filters.lean#L61)

<a name="ex-9.5"></a>

### 9.5 · Online Newton Step for vector predictions

Checks vector square-loss curvature, a gradient bound using predictions along coordinate vectors, and ONS regret for every feasible comparator with the identity prior. The matrix entries are vectorized and the gradient is specified by its adjoint identity.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=20)

- [`Filters.curvature`](../ControlSolutions/Filters.lean#L86)
- [`Filters.coordinate_bound`](../ControlSolutions/Filters.lean#L99)
- [`Filters.newton`](../ControlSolutions/Filters.lean#L119)

<a name="ex-10.1"></a>

### 10.1 · Which initial states can be distinguished?

Full rank is equivalent to observability. The finite kernel test, its persistence, and cancellation of known inputs are checked.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=21)

- [`KalmanRank.rank_iff`](../LeanControl/Rank.lean#L97)
- [`KalmanRank.silent_iff`](../LeanControl/Rank.lean#L40)
- [`KalmanRank.silent_forever`](../LeanControl/Rank.lean#L74)
- [`KalmanRank.equal_output`](../LeanControl/Rank.lean#L133)
- [`KalmanRank.observable_iff`](../LeanControl/Rank.lean#L139)

<a name="ex-10.2"></a>

### 10.2 · The normal equations without an inverse

Row-wise Hilbert space normal equations, valid also for dependent features, and the inverse Gram construction for independent features. Projection gives existence and a unique fitted value even for a singular Gram matrix.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=21)

- [`Filters.fit`](../ControlSolutions/Filters.lean#L149)
- [`Quadratic.least_squares_iff`](../LeanControl/Quadratic.lean#L299)
- [`Quadratic.gram_pd_iff`](../LeanControl/Quadratic.lean#L326)
- [`Quadratic.least_squares_solution`](../LeanControl/Quadratic.lean#L341)

<a name="ex-10.3"></a>

### 10.3 · Combining orthogonal predictors

Rows are elements of an inner product space with the expected row inner product. Lean checks the orthogonality criterion and proves the combined optimum by splitting the Frobenius objective.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=21)

- [`Quadratic.least_squares_iff`](../LeanControl/Quadratic.lean#L299)
- [`Quadratic.orthogonal_regression_rows`](../LeanControl/Quadratic.lean#L280)

<a name="ex-10.4"></a>

### 10.4 · Truncating the steady-state Kalman filter

Checks both the coefficient budget and the deterministic pointwise tail bound with the stated constants. The regret conclusion uses projected descent and comparator transfer. The choice of window and the asymptotic rate are given in the text.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=22)

- [`FiniteMemory.kalman`](../LeanControl/FiniteMemory.lean#L197)
- [`prediction_regret`](../LeanControl/Learning.lean#L75)
- [`prediction_transfer`](../LeanControl/Learning.lean#L40)

<a name="ex-10.5"></a>

### 10.5 · Conditioning a jointly Gaussian pair

An invertible observation covariance gives the regression map. The proofs establish Gaussian residual independence, its covariance, and the conditional Gaussian law with the stated mean and covariance almost surely.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=22)

- [`Gaussian.regression_of_inverse`](../LeanControl/Gaussian.lean#L45)
- [`Gaussian.residual_independent`](../LeanControl/Gaussian.lean#L56)
- [`Gaussian.residual_covariance`](../LeanControl/Gaussian.lean#L73)
- [`Gaussian.conditional_gaussian`](../LeanControl/Gaussian.lean#L156)

<a name="ex-10.6"></a>

### 10.6 · Predicting the observation

Under the chapter’s sensor assumptions, projecting the state then applying the observation map is optimal in every output direction. The Hilbert-space model uses transposed maps acting on directions.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=22)

- [`Kalman.kalman_filter`](../LeanControl/Kalman.lean#L126)
- [`Kalman.observation_projection`](../LeanControl/Kalman.lean#L50)
- [`Kalman.Projects.optimal`](../LeanControl/Kalman.lean#L33)
- [`Kalman.independent_filter`](../LeanControl/KalmanHistory.lean#L174)

<a name="ex-11.1"></a>

### 11.1 · Negative poles

A common ordered Hilbert basis and its alternating copy cover all real poles of modulus at most one. The coefficients work uniformly over bounded histories.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=23)

- [`Modes.signed`](../ControlSolutions/Modes.lean#L36)

<a name="ex-11.2"></a>

### 11.2 · One filter bank for every state dimension

The proof strengthens the scalar estimate to an error of ε/T per lag, derives the spectral decomposition of a symmetric operator, and constructs the matrix weights with an error bound independent of state dimension.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=23)

- [`Modes.impulses`](../ControlSolutions/Modes.lean#L98)
- [`Modes.symmetric`](../ControlSolutions/Modes.lean#L156)

<a name="ex-11.3"></a>

### 11.3 · A Hankel matrix with no spectral decay

Checks the coordinate reversal, its involution identity, nonzero eigenvectors of signs +1 and −1 for n ≥ 2, and the eigenvalue alternatives in reversed coordinates.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=23)

- [`Hankel.reversal`](../ControlSolutions/Hankel.lean#L17)
- [`Hankel.reversal_example`](../ControlSolutions/Hankel.lean#L25)
- [`Hankel.reversal_spectrum`](../ControlSolutions/Hankel.lean#L46)
- [`Hankel.reversal_indefinite`](../ControlSolutions/Hankel.lean#L128)

<a name="ex-11.4"></a>

### 11.4 · Trace of the Hilbert matrix

Integrates every entry, sums the diagonal, and gives explicit two-sided log bounds for the trace, using zero-based indices.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=24)

- [`Hankel.entry`](../ControlSolutions/Hankel.lean#L56)
- [`Hankel.trace_formula`](../ControlSolutions/Hankel.lean#L62)
- [`Hankel.trace_bounds`](../ControlSolutions/Hankel.lean#L78)

<a name="ex-11.5"></a>

### 11.5 · How much does the leading filter capture?

Checks the matrix, both eigenvalues via a nonzero eigenvector criterion, and their exact ratio. The energy interpretation and decimal approximations are in the text.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=24)

- [`Hankel.two`](../ControlSolutions/Hankel.lean#L95)

<a name="ex-11.6"></a>

### 11.6 · From spectral weights to FIR weights

Checks the FIR identity and exact synthesis for a complete orthonormal filter matrix.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=24)

- [`Hankel.equivalent`](../ControlSolutions/Hankel.lean#L117)
- [`Hankel.complete`](../ControlSolutions/Hankel.lean#L122)

<a name="ex-12.1"></a>

### 12.1 · An error that grows before it vanishes

The gain, characteristic determinant, limiting norm and first-step transient are computed for the specified two-dimensional system.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=25)

- [`ObserverChecks.observable`](../LeanControl/ObserverChecks.lean#L39)
- [`ObserverChecks.repeated_pole`](../LeanControl/ObserverChecks.lean#L54)
- [`ObserverChecks.gain_limit`](../LeanControl/ObserverChecks.lean#L61)
- [`ObserverChecks.first_step`](../LeanControl/ObserverChecks.lean#L75)

<a name="ex-12.2"></a>

### 12.2 · Deadbeat observers and measurement noise

The zero-pole hypothesis is given as a characteristic polynomial, counting multiplicities. The noiseless trajectory vanishes by dimension d. With noise the proof checks the injected error.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=25)

- [`ObserverExercises.deadbeat`](../LeanControl/ObserverExercises.lean#L25)
- [`ObserverExercises.noise_injection`](../LeanControl/ObserverExercises.lean#L42)

<a name="ex-12.3"></a>

### 12.3 · Observing the cyclic shift

The cyclic observation map is the identity for any positive dimension. Subtracting the last-coordinate injection gives a nilpotent shift.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=25)

- [`ObserverExercises.cyclic_observations`](../LeanControl/ObserverExercises.lean#L60)
- [`ObserverExercises.cyclic_deadbeat`](../LeanControl/ObserverExercises.lean#L93)

<a name="ex-12.4"></a>

### 12.4 · An unstable midpoint

Both endpoints have explicit diagonalizations. The proof exhibits an eigenvector of the midpoint at 9/4.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=25)

- [`ObserverExercises.unstable_midpoint`](../LeanControl/ObserverExercises.lean#L132)

<a name="ex-13.1"></a>

### 13.1 · The dimension of a grid model

The covering upper bound, nearest selector, conditional observer comparison and volume lower bound for a full ball are formalized. The dimension dependence is explained in the text.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=26)

- [`PredictionBounds.grid_size`](../LeanControl/PredictionBounds.lean#L19)
- [`PredictionBounds.prediction_bound`](../LeanControl/PredictionBounds.lean#L34)
- [`ObserverGain.theorem_13_3`](../LeanControl/ObserverGain.lean#L38)
- [`Grid.lower`](../ControlSolutions/Grid.lean#L12)

<a name="ex-13.2"></a>

### 13.2 · Rounding an expanding map

The estimate includes initial rounding. Exponential growth before saturation is checked for a clipped scalar map, with the stipulated rounding at zero and the initial point.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=26)

- [`PredictionExercises.tracking_step`](../LeanControl/PredictionExercises.lean#L27)
- [`PredictionExercises.tracking_bound`](../LeanControl/PredictionExercises.lean#L33)
- [`PredictionExercises.expand_lipschitz`](../LeanControl/PredictionExercises.lean#L49)
- [`PredictionExercises.expanding_state`](../LeanControl/PredictionExercises.lean#L66)
- [`PredictionExercises.grid_scale`](../LeanControl/PredictionExercises.lean#L81)

<a name="ex-13.3"></a>

### 13.3 · A single Koopman coordinate

The logarithm doubles on the positive half-line and exponentiation recovers the output. The original drift cannot be scalar multiplication.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=26)

- [`PredictionExercises.square_nonlinear`](../LeanControl/PredictionExercises.lean#L108)
- [`PredictionExercises.log_lift`](../LeanControl/PredictionExercises.lean#L115)

<a name="ex-13.4"></a>

### 13.4 · Token generation as a dynamical system

The formal result treats the finite-state transition, column sums and evolution of distributions, including deterministic decoding. The description of the original decoder and its joint kernel is explanatory.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=27)

- [`PredictionExercises.stochastic`](../LeanControl/PredictionExercises.lean#L128)
- [`PredictionExercises.evolution`](../LeanControl/PredictionExercises.lean#L148)
- [`PredictionExercises.deterministic`](../LeanControl/PredictionExercises.lean#L154)

<a name="ex-13.5"></a>

### 13.5 · Why a fine grid can rule out diagonalization

Semisimplicity at zero suffices for the upper bound. On sufficiently fine grids Lean exhibits a nontrivial Jordan chain at zero for any output map and gain with fixed output dimension.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=27)

- [`GridObstruction.rank_obstruction`](../LeanControl/GridObstruction.lean#L24)
- [`GridRank.missing_successors`](../LeanControl/GridRank.lean#L72)
- [`GridImages.many_images`](../LeanControl/GridImages.lean#L52)
- [`GridImages.obstruction`](../LeanControl/GridImages.lean#L130)

<a name="ex-14.1"></a>

### 14.1 · Removing past controls from the observations

The state difference starts at zero and obeys the input-only recursion. The convolution uses lag minus one, so the latest input enters through CB.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=28)

- [`Partial.response`](../ControlSolutions/Partial.lean#L24)
- [`FiniteMemory.nature_output`](../LeanControl/FiniteMemory.lean#L247)

<a name="ex-14.2"></a>

### 14.2 · Moving measurement noise into the state

The augmented state holds both current noises. Lean checks the transition and readout on every path and proves that shifting and embedding the i.i.d. pairs preserves independence and a common law.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=28)

- [`PartialObservation.augment_noise`](../LeanControl/PartialObservation.lean#L62)
- [`Partial.paired_noise`](../ControlSolutions/Partial.lean#L45)

<a name="ex-14.3"></a>

### 14.3 · Stacking observations

The lifted dynamics are specified by the current first block, zero initialization of delayed blocks and the shift equations. The readout is proved block by block for constant and time-varying sensors.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=28)

- [`stacked_observation`](../LeanControl/Guarantees.lean#L92)
- [`stacked_sensors`](../LeanControl/BlockHistory.lean#L18)

<a name="ex-14.4"></a>

### 14.4 · Truncating a dynamic controller

The full feedback gain and internal decay are hypotheses. Lean checks the truncated coefficient budget, state bound, both approximation errors and the logarithmic cutoff. Its sufficient cutoff uses h+1 in place of h.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=29)

- [`FiniteMemory.approximate_gloc`](../LeanControl/FiniteMemory.lean#L636)
- [`FiniteMemory.gloc_tolerance`](../LeanControl/FiniteMemory.lean#L880)

<a name="ex-14.5"></a>

### 14.5 · Stability of disturbance response controllers

The stability estimate includes the input and output operator norms. The scalar counterexample defeats the proposed squared gain after two transitions.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=29)

- [`GRC.drc_stability`](../LeanControl/DRCCorrections.lean#L28)
- [`GRC.drc_unit_counterexample`](../LeanControl/DRCCorrections.lean#L73)

<a name="ex-14.6"></a>

### 14.6 · The value of one previous observation

Given an i.i.d. standard normal sequence, Lean checks the singular Gaussian vector disturbance law and derives the L² moment identities from the scalar laws. It proves a total expected cost of one with one lag and a lower bound of (T−3)/2 for every fixed pair of static gains. The probability space and the sequence of draws are inputs.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=29)

- [`Partial.vector_noise`](../ControlSolutions/Partial.lean#L61)
- [`Partial.gaussian_memory`](../ControlSolutions/Partial.lean#L87)
- [`MemoryExample.static_loss`](../LeanControl/MemoryExample.lean#L26)
- [`MemoryExample.static_total`](../LeanControl/MemoryExample.lean#L95)
- [`MemoryExample.memory_loss`](../LeanControl/MemoryExample.lean#L105)

<a name="ex-15.1"></a>

### 15.1 · Removing inputs when the system changes

The sum is indexed by input time. The propagator starts at the next state and applies each transition in order. Both the difference recursion and the online observation identity are checked.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=30)

- [`Partial.response`](../ControlSolutions/Partial.lean#L24)
- [`PartialObservation.time_response`](../LeanControl/PartialObservation.lean#L86)

<a name="ex-15.2"></a>

### 15.2 · Optimal control from the posterior mean

Lean separately proves existence of a regression gain from positive observation noise variance, the Gaussian posterior and error independence through all rounds, equality of coupled errors, the Riccati recursion, the controller update and the integrated expected cost gap. The filter takes a measurable history, fresh independent noise pairs and gains satisfying the regression equations. The cost comparison takes integrable coupled runs with the shared error and the two independence conditions. The text connects these hypotheses to causal policies and gives the matrix covariance recursion.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=30)

- [`LQG.gain_exists`](../ControlSolutions/LQG.lean#L86)
- [`LQG.posterior`](../ControlSolutions/LQG.lean#L128)
- [`LQG.filter_errors`](../ControlSolutions/LQG.lean#L151)
- [`Separation.common_error`](../LeanControl/Separation.lean#L51)
- [`LQG.backward`](../ControlSolutions/LQG.lean#L25)
- [`LQG.linear_dynamic`](../ControlSolutions/LQG.lean#L39)
- [`LQG.expected_gap`](../ControlSolutions/LQG.lean#L269)

<a name="ex-15.3"></a>

### 15.3 · Regret for the time-varying response controller

The time-varying replay model uses the current and h past natural observations. Under a sequence gain bound and projected updates with supporting subgradients, Lean gives the per-round gap and the stated regret against a fixed comparator. The Frobenius block estimate enters as an operator inequality.

[Written solution](https://www.ehazan.com/control/solutions/Control-Solutions.pdf#page=31)

- [`grc_signal`](../LeanControl/Policies.lean#L117)
- [`grc_point`](../LeanControl/Policies.lean#L128)
- [`Model.convex_unary`](../LeanControl/Controllers.lean#L85)
- [`ShortBounds.grc_bound`](../LeanControl/ShortBounds.lean#L66)
