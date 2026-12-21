# Introduction to Online Control

These declarations correspond to the revised Chapters 6–8 of Elad Hazan and Karan Singh's *Introduction to Online Control*. Import `LeanOptimization.OnlineControl` and open `LeanOptimization.OnlineControl`. Lean numbers time steps from zero.

| Result | Mathematical content | Lean proof |
| --- | --- | --- |
| 6.1 | Projected gradient descent, including the supremum over loss sequences | [`ChapterSix.ogd_worst_case`](../LeanOptimization/OnlineControl/ChapterSix.lean#L27) |
| 6.3 | Transfer of regret through a single policy chosen before the disturbances | [`ChapterSix.transfer_regret`](../LeanOptimization/OnlineControl/ChapterSix.lean#L47) |
| 6.6 | Stability with arbitrary coefficient radius and input gain | [`ChapterSix.dac_stability`](../LeanOptimization/OnlineControl/ChapterSix.lean#L117) |
| 6.7 | One disturbance filter for all horizons, with a fixed stabilizing controller | [`ChapterSix.dac_approximation`](../LeanOptimization/OnlineControl/ChapterSix.lean#L182) |
| 6.8 | Restore the feedback and bound the resulting state and action errors | [`ChapterSix.restore_feedback`](../LeanOptimization/OnlineControl/ChapterSix.lean#L137) |
| 7.2 | GPC regret against the best fixed policy on its own trajectory | [`GPC.Plant.Run.regret`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L343) |
| 7.3 | Convexity of the loss under a fixed policy | [`GPC.Plant.Conditions.convex_loss`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L255) |
| 7.4 | Lipschitz continuity and the error from changing policies | [`GPC.Plant.Run.memory_gap`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L304) |
| 8.1 | Both operator norm errors for the block probe experiment | [`Identification.identify_azuma`](../LeanOptimization/OnlineControl/ChapterEight.lean#L136) |
| 8.2 | Simultaneous moment estimates including lag zero | [`Identification.moments_azuma`](../LeanOptimization/OnlineControl/ChapterEight.lean#L91) |
| 8.3 | Matrix Azuma on a general filtered probability space | [`MatrixAzuma.matrix_azuma_martingale`](../LeanOptimization/OnlineControl/MartingaleAzuma.lean#L183) |
| 8.4 | Operator norm perturbation for every least-squares minimizer | [`Identification.least_squares_perturbation`](../LeanOptimization/OnlineControl/LeastSquaresPerturbation.lean#L102) |
| 8.5 | Regret on the true plant with a fitted model and observed residuals | [`Identification.fitted_policy_regret`](../LeanOptimization/OnlineControl/FittedDAC.lean#L200) |

## How the proofs fit together

The same comparator must work for every disturbance sequence. For linear and disturbance-action policies its trajectory is unchanged by rescaling the costs, as used in [`ChapterSix.transfer_lipschitz`](../LeanOptimization/OnlineControl/ChapterSix.lean#L85). The constant step in Exercise 6.1 is proved in [`ChapterSix.tuned_ogd`](../LeanOptimization/OnlineControl/ChapterSix.lean#L66).

Theorem 7.2 holds for every realization. The supremum over histories is taken in [`GPC.Plant.worst_case`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L358). The support and projection steps are justified in [`GPC.Plant.Conditions.exists_run`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L275). The two parts of Lemma 7.4 are [`GPC.Plant.Conditions.lip_loss`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L261) and the memory bound linked in the table. The block update in [`GPC.Plant.affine_state`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L209) explains the linear dependence on memory for fixed dimensions. The operation count itself is informal.

Theorem 8.1 uses a uniform draw of all probe signs with the disturbances fixed. The proof applies [`MatrixAzuma.rectangular_azuma`](../LeanOptimization/OnlineControl/Dilation.lean#L127) on each lag, then a union bound and Lemma 8.4. In the code, `n` denotes the number of blocks and `X` and `U` index the state and control coordinates. The constant 2304 suffices for the sample size in the text. A separate proof, [`Identification.identify_operator`](../LeanOptimization/OnlineControl/ProbeAccuracy.lean#L113), uses a vector potential.

Lemma 8.5 gives an explicit bound for any run of the stated projected algorithm. The parameter norm assumption for Frobenius blocks follows from [`GPC.block_bound`](../LeanOptimization/OnlineControl/ChapterSeven.lean#L95). The comparison is with fixed policies on the true dynamics. The exploration schedule and doubling argument in Exercises 8.1 and 8.2 are outside the thirteen results listed here.
