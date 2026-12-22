import LeanOptimization.OnlineControl
import Lean.Util.CollectAxioms

open Lean LeanOptimization.OnlineControl

/-- Section 5.3.1. Clearing the scalar denominator is reversible for S ≥ 0.
    The quadratic coefficient is B², so the equation is linear if B = 0. -/
theorem LeanOptimization.OnlineControl.Quadratic.scalar_dare (A B Q R S : ℝ)
    (hr : 0 < R) (hs : 0 ≤ S) :
    S = Q + A^2*S - (A*B*S)^2 / (R+B^2*S) ↔
      B^2*S^2 + (R*(1-A^2)-B^2*Q)*S - Q*R = 0 := by
  have h : 0 < R+B^2*S := add_pos_of_pos_of_nonneg hr (mul_nonneg (sq_nonneg B) hs)
  rw [eq_sub_iff_add_eq, add_comm S, ← eq_sub_iff_add_eq, div_eq_iff h.ne', ← sub_eq_zero]
  ring_nf

/- All declarations cited in the review index must be actual theorems.
   Check the full transitive axiom dependencies of every one. -/
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let proofs := [
    ``Introduction.control,
    ``Introduction.first_control,
    ``Introduction.recover,
    ``Introduction.trajectory,
    ``Introduction.causal,
    ``Introduction.counterfactual,
    ``Hardness.quartic_reduction,
    ``Hardness.sparse_eq_quartic,
    ``Hardness.gap_of_unsat,
    ``Hardness.stabilizable_iff,
    ``Hardness.sextic_reduction,
    ``Bellman.Markov.exists_stationary,
    ``Bellman.Markov.unique_stationary,
    ``Bellman.Markov.convergence,
    ``Bellman.Model.stationary_optimal,
    ``Bellman.Model.optimal_value,
    ``Bellman.Model.value_prepend,
    ``Bellman.Model.continuation_gap,
    ``Bellman.Model.bellman_equation,
    ``Bellman.Model.step_contraction,
    ``Bellman.Model.step_mono,
    ``Bellman.Model.lp_unique,
    ``Bellman.Model.value_iteration,
    ``Bellman.Model.iterate_bound,
    ``Stabilization.policy_stabilizable_iff,
    ``Stabilization.stabilizable_iff,
    ``Stabilization.rhoMatrix_lt_one_iff,
    ``Stabilization.rhoMatrix_gt_one_any_norm,
    ``Stabilization.feedback_iff_certificate,
    ``Stabilization.Certificate.rho_lt_one,
    ``Stabilization.Certificate.normalize,
    ``Stabilization.feedback_iff_normalized,
    ``KalmanRank.controllable_iff,
    ``KalmanRank.steer_at,
    ``FiniteMemory.stable_of_decay,
    ``ControlExamples.one_step_input,
    ``FiniteMemory.decay_of_stability,
    ``ControlExamples.radius_bound,
    ``ControlExamples.shift_example,
    ``Quadratic.Centered.of_coordinates,
    ``Quadratic.quadratic_trace,
    ``Quadratic.finite_lqr_covariance,
    ``Quadratic.riccati,
    ``Quadratic.stabilizable_cost,
    ``Quadratic.Iterates.monotone,
    ``Quadratic.Iterates.zero_lower,
    ``Quadratic.form_limit,
    ``Quadratic.riccati_limit,
    ``Quadratic.schur_step,
    ``Quadratic.regulator_exists,
    ``Quadratic.Regulator.bellman_value,
    ``Quadratic.closed_cost,
    ``Quadratic.Regulator.lower_bound,
    ``Quadratic.Regulator.attains,
    ``Quadratic.Regulator.stable,
    ``Quadratic.infinite_lqr,
    ``Quadratic.scalar_dare,
    ``Quadratic.block_iff_riccati,
    ``Quadratic.Regulator.feasible,
    ``Quadratic.Regulator.greatest,
    ``Quadratic.Regulator.trace_maximum,
    ``Quadratic.Regulator.trace_unique,
    ``Quadratic.iteration_exists,
    ``Quadratic.Regulator.iteration_limit,
    ``Quadratic.one_stage_saddle,
    ``Quadratic.robust_saddle]
  for name in proofs do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Missing theorem {name}"
    let extra := (← collectAxioms name).filter fun a => !allowed.contains a
    unless extra.isEmpty do throwError "{name} depends on additional axioms {extra}"
  logInfo m!"Checked {proofs.length} declarations for online control Chapters 1–5."

