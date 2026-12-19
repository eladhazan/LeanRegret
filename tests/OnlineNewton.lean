import LeanOptimization.SecondOrder.OnlineNewton
import LeanOCO.Chapter04.NewtonBound
import Lean.Util.CollectAxioms

/-! Verify OCO Chapter 4 statements at the exact original Lean types. -/

namespace BookTests.OnlineNewton

open LeanOCO.Chapter04

universe v

theorem run_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)} {γ ε : ℝ}
    {T : ℕ} {x g : ℕ → ι → ℝ} {A : ℕ → Matrix ι ι ℝ} :
    IsONSRun K γ ε T x g A ↔ LeanOptimization.OnlineNewton.IsONSRun K γ ε T x g A := by
  constructor <;> intro run <;>
    exact ⟨run.start, run.initial, run.update,
      fun t ht => ⟨(run.project t ht).mem, (run.project t ht).minimizes⟩⟩

theorem exists_mul_conjTranspose : type_of% (@LeanOCO.Chapter04.exists_mul_conjTranspose.{v}) :=
  @LeanOptimization.OnlineNewton.exists_mul_conjTranspose.{v}

theorem logdet_le_trace_sub_card : type_of% (@LeanOCO.Chapter04.logdet_le_trace_sub_card.{v}) :=
  @LeanOptimization.OnlineNewton.logdet_le_trace_sub_card.{v}

theorem trace_sub_le_logdet : type_of% (@LeanOCO.Chapter04.trace_sub_le_logdet.{v}) :=
  @LeanOptimization.OnlineNewton.trace_sub_le_logdet.{v}

theorem ons_posDef : type_of% (@LeanOCO.Chapter04.ons_posDef.{v}) :=
  @LeanOptimization.OnlineNewton.ons_posDef.{v}

theorem ons_trace : type_of% (@LeanOCO.Chapter04.ons_trace.{v}) :=
  @LeanOptimization.OnlineNewton.ons_trace.{v}

theorem ons_leverage_step : type_of% (@LeanOCO.Chapter04.ons_leverage_step.{v}) :=
  @LeanOptimization.OnlineNewton.ons_leverage_step.{v}

theorem ons_leverage_telescope : type_of% (@LeanOCO.Chapter04.ons_leverage_telescope.{v}) :=
  @LeanOptimization.OnlineNewton.ons_leverage_telescope.{v}

theorem logdet_le_scalar : type_of% (@LeanOCO.Chapter04.logdet_le_scalar.{v}) :=
  @LeanOptimization.OnlineNewton.logdet_le_scalar.{v}

theorem ons_leverage_sum_data : type_of% (@LeanOCO.Chapter04.ons_leverage_sum_data.{v}) :=
  @LeanOptimization.OnlineNewton.ons_leverage_sum_data.{v}

theorem ons_leverage_sum_sharp : type_of% (@LeanOCO.Chapter04.ons_leverage_sum_sharp.{v}) :=
  @LeanOptimization.OnlineNewton.ons_leverage_sum_sharp.{v}

theorem ons_leverage_sum : type_of% (@LeanOCO.Chapter04.ons_leverage_sum.{v}) :=
  @LeanOptimization.OnlineNewton.ons_leverage_sum.{v}

theorem log_one_sub_quadratic : type_of% (@LeanOCO.Chapter04.log_one_sub_quadratic) :=
  @LeanOptimization.OnlineNewton.log_one_sub_quadratic

theorem tangent : type_of% (@LeanOCO.Chapter04.ExpConcaveOn.tangent.{v}) :=
  @LeanOptimization.OnlineNewton.ExpConcaveOn.tangent.{v}

theorem tangent_of_subgradient : type_of% (@LeanOCO.Chapter04.ExpConcaveOn.tangent_of_subgradient.{v}) :=
  @LeanOptimization.OnlineNewton.ExpConcaveOn.tangent_of_subgradient.{v}

theorem support_of_deriv : type_of% (@LeanOCO.Chapter04.ExpConcaveOn.support_of_deriv.{v}) :=
  @LeanOptimization.OnlineNewton.ExpConcaveOn.support_of_deriv.{v}

theorem expConcave_lower_of_subgradient : type_of% (@LeanOCO.Chapter04.expConcave_lower_of_subgradient.{v}) :=
  @LeanOptimization.OnlineNewton.expConcave_lower_of_subgradient.{v}

theorem expConcave_lower : type_of% (@LeanOCO.Chapter04.expConcave_lower.{v}) :=
  @LeanOptimization.OnlineNewton.expConcave_lower.{v}

theorem recursion_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ)) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (x₀ : ι → ℝ) (γ ε : ℝ) :
    ons proj grad x₀ γ ε = LeanOptimization.OnlineNewton.ons proj grad x₀ γ ε := by
  funext t
  induction t with
  | zero => rw [ons, LeanOptimization.OnlineNewton.ons]
  | succ t ih => rw [ons, LeanOptimization.OnlineNewton.ons, ih]

theorem ons_isRun : type_of% (@LeanOCO.Chapter04.ons_isRun.{v}) := by
  intro ι _ _ K proj hp grad x₀ hx γ ε T
  rw [recursion_eq]
  exact run_iff.mpr (LeanOptimization.OnlineNewton.ons_isRun (proj := proj)
    (fun H y => ⟨(hp H y).mem, (hp H y).minimizes⟩) grad hx γ ε T)

theorem exists_onsRun : type_of% (@LeanOCO.Chapter04.exists_onsRun.{v}) := by
  intro ι _ _ K hc x₀ hx grad γ ε T
  obtain ⟨x, A, h, run⟩ := LeanOptimization.OnlineNewton.exists_onsRun hc hx grad γ ε T
  exact ⟨x, A, h, run_iff.mpr run⟩

theorem mem : type_of% (@LeanOCO.Chapter04.IsONSRun.mem.{v}) := by
  intro ι _ _ K A x g γ ε T run
  exact (run_iff.mp run).mem

theorem energy_update : type_of% (@LeanOCO.Chapter04.energy_update.{v}) :=
  @LeanOptimization.OnlineNewton.energy_update.{v}

theorem dot_bound : type_of% (@LeanOCO.Chapter04.dot_bound.{v}) :=
  @LeanOptimization.OnlineNewton.dot_bound.{v}

theorem one_step : type_of% (@LeanOCO.Chapter04.IsONSRun.one_step.{v}) := by
  intro ι _ _ K A x g u f γ ε T run
  exact (run_iff.mp run).one_step (f := f) (u := u)

theorem regret_le_potential : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_potential.{v}) := by
  intro ι _ _ K A x g u f γ ε T run
  exact (run_iff.mp run).regret_le_potential (f := f) (u := u)

theorem onsGamma_pos : type_of% (@LeanOCO.Chapter04.onsGamma_pos) :=
  @LeanOptimization.OnlineNewton.onsGamma_pos

theorem onsEpsilon_pos : type_of% (@LeanOCO.Chapter04.onsEpsilon_pos) :=
  @LeanOptimization.OnlineNewton.onsEpsilon_pos

theorem onsGamma_scale : type_of% (@LeanOCO.Chapter04.onsGamma_scale) :=
  @LeanOptimization.OnlineNewton.onsGamma_scale

theorem onsGamma_inv : type_of% (@LeanOCO.Chapter04.onsGamma_inv) :=
  @LeanOptimization.OnlineNewton.onsGamma_inv

theorem regret_le_leverage_of_subgradient : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_leverage_of_subgradient.{v}) := by
  intro α G D T ι _ _ K A x g u f run
  exact (run_iff.mp run).regret_le_leverage_of_subgradient (f := f) (u := u)

theorem regret_le_data_of_subgradient : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_data_of_subgradient.{v}) := by
  intro α G D T ι _ _ K A x g u f run
  exact (run_iff.mp run).regret_le_data_of_subgradient (f := f) (u := u)

theorem regret_le_of_subgradient : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_of_subgradient.{v}) := by
  intro α G D T ι _ _ K A x g u f run
  exact (run_iff.mp run).regret_le_of_subgradient (f := f) (u := u)

theorem regret_le_best_of_subgradient : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_best_of_subgradient.{v}) := by
  intro α G D T ι _ _ K A x g f run
  exact (run_iff.mp run).regret_le_best_of_subgradient (f := f)

theorem regret_le_leverage : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_leverage.{v}) := by
  intro α G D T ι _ _ K A x g u f run
  exact (run_iff.mp run).regret_le_leverage (f := f) (u := u)

theorem regret_le_data : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_data.{v}) := by
  intro α G D T ι _ _ K A x g u f run
  exact (run_iff.mp run).regret_le_data (f := f) (u := u)

theorem regret_le : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le.{v}) := by
  intro α G D T ι _ _ K A x g u f run
  exact (run_iff.mp run).regret_le (f := f) (u := u)

theorem regret_le_best : type_of% (@LeanOCO.Chapter04.IsONSRun.regret_le_best.{v}) := by
  intro α G D T ι _ _ K A x g f run
  exact (run_iff.mp run).regret_le_best (f := f)

open Lean in
run_cmd do
  let results := [``exists_mul_conjTranspose, ``logdet_le_trace_sub_card, ``trace_sub_le_logdet,
    ``ons_posDef, ``ons_trace, ``ons_leverage_step,
    ``ons_leverage_telescope, ``logdet_le_scalar, ``ons_leverage_sum_data,
    ``ons_leverage_sum_sharp, ``ons_leverage_sum, ``log_one_sub_quadratic,
    ``tangent, ``tangent_of_subgradient, ``support_of_deriv,
    ``expConcave_lower_of_subgradient, ``expConcave_lower, ``ons_isRun,
    ``exists_onsRun, ``mem, ``energy_update,
    ``dot_bound, ``one_step, ``regret_le_potential,
    ``onsGamma_pos, ``onsEpsilon_pos, ``onsGamma_scale,
    ``onsGamma_inv, ``regret_le_leverage_of_subgradient, ``regret_le_data_of_subgradient,
    ``regret_le_of_subgradient, ``regret_le_best_of_subgradient, ``regret_le_leverage,
    ``regret_le_data, ``regret_le, ``regret_le_best]
  for name in results ++ [``run_iff, ``recursion_eq] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} online Newton signatures plus trajectory and recursion equivalences."

end BookTests.OnlineNewton
