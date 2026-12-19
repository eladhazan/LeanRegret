import LeanOptimization.Adaptive.Benchmark
import LeanOptML.Chapter06
import Lean.Util.CollectAxioms

/-!
# Exact AdaGrad signatures across both books

The books supply statement types and input structures. All regret, energy
and benchmark proofs below use the shared library.
-/

namespace BookTests.Adaptive

open LeanOCO.Chapter05 Matrix Finset
universe v

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {η : ℝ} {T : ℕ}
  {x g v : ℕ → ι → ℝ} {S : ℕ → Matrix ι ι ℝ}

theorem full_iff : IsFullRun K η T x g S v ↔ LeanOptimization.Adaptive.IsFullRun K η T x g S v := by
  constructor <;> intro run <;>
    exact ⟨run.start, run.psd, run.square, run.solve,
      fun t ht => ⟨(run.project t ht).mem, (run.project t ht).minimizes⟩⟩

theorem diag_iff : IsDiagRun K η T x g ↔ LeanOptimization.Adaptive.IsDiagRun K η T x g := by
  constructor <;> intro run <;> exact ⟨run.mem, run.project⟩

theorem weighted_step : type_of% (@LeanOCO.IsWeightedProjection.step.{v}) := by
  intro ι _ H K x u g v hh hK hu hv η z hp
  exact LeanOptimization.Adaptive.IsWeightedProjection.step hh hK hu hv ⟨hp.mem, hp.minimizes⟩

theorem full_step : type_of% (@IsFullRun.energy_le.{v}) := by
  intro ι _ _ K η T x g v S run
  exact (full_iff.mp run).energy_le

theorem full_drift : type_of% (@IsFullRun.regret_le_drift.{v}) := by
  intro ι _ _ K η T x g v S u f run hK hη hu hs
  let r := full_iff.mp run
  exact r.toMetricRun.regret_le_drift r.energy_le hK hη hu hs

theorem diagonal_step : type_of% (@diagEnergy_le.{v}) := by
  intro ι _ g t
  have h := LeanOptimization.Adaptive.diag_energy g t
  simp only [dotProduct, LeanOptimization.Adaptive.diagDirection, ← mul_div_assoc, ← sq] at h
  exact h

theorem diagonal_least : type_of% (@diagFixedCost_least.{v}) := by
  intro ι _ g T
  exact LeanOptimization.Adaptive.diagFixedCost_least g T

theorem full_least : type_of% (@full_cost_minimum.{v}) := by
  intro ι _ _ S g T hs he
  exact LeanOptimization.Adaptive.full_cost_minimum hs he

theorem full_regret : type_of% (@IsFullRun.regret_le.{v}) := by
  intro ι _ _ K η D T x g v S u f run
  exact (full_iff.mp run).regret_le

theorem full_regret_tuned : type_of% (@IsFullRun.regret_le_tuned.{v}) := by
  intro ι _ _ K D T x g v S u f run
  exact (full_iff.mp run).regret_le_tuned

theorem full_regret_diameter : type_of% (@IsFullRun.regret_le_diameter.{v}) := by
  intro ι _ _ K D T x g v S u f run
  exact (full_iff.mp run).regret_le_diameter

theorem diag_regret : type_of% (@IsDiagRun.regret_le.{v}) := by
  intro ι _ K η D T x g u f run
  exact (diag_iff.mp run).regret_le

theorem diag_regret_tuned : type_of% (@IsDiagRun.regret_le_tuned.{v}) := by
  intro ι _ K D T x g u f run
  exact (diag_iff.mp run).regret_le_tuned

theorem diag_regret_diameter : type_of% (@IsDiagRun.regret_le_diameter.{v}) := by
  intro ι _ K D T x g u f run
  exact (diag_iff.mp run).regret_le_diameter

theorem full_optimum : type_of% (@IsFullRun.regret_le_optimum.{v}) := by
  intro ι _ _ K D T x g v S u f run hK hD hd hu hs
  have h := (full_iff.mp run).regret_le_tuned hK hD hd hu hs
  rw [← LeanOptimization.Adaptive.full_trace_eq_sqrt_min (run.psd T le_rfl)
    (run.square T le_rfl)] at h
  exact h

theorem diag_optimal : type_of% (@IsDiagRun.regret_le_optimal.{v}) := by
  intro ι _ K D T x g f u run hK hD hd hu hs
  have h := (diag_iff.mp run).regret_le_tuned hK hD hd hu hs
  rw [← LeanOptimization.Adaptive.sqrt_diagFixedMinimum] at h
  exact h

theorem diag_optimal_diameter : type_of% (@IsDiagRun.regret_le_optimal_diameter.{v}) := by
  intro ι _ K D T x g f u run hK hD hd hu hs
  have h := (diag_iff.mp run).regret_le_diameter hK hD hd hu hs
  rw [← LeanOptimization.Adaptive.sqrt_diagFixedMinimum] at h
  exact h

theorem ml_increment : type_of% (@LeanOptML.Chapter06.trace_increment.{v}) := by
  intro ι _ S C P B _
  exact LeanOptimization.Adaptive.trace_increment

theorem ml_optimum : type_of% (@LeanOptML.Chapter06.trace_optimum.{v}) := by
  intro ι _ S _
  exact LeanOptimization.Adaptive.trace_optimum

theorem ml_benchmark : type_of% (@LeanOptML.Chapter06.full_benchmark.{v}) := by
  intro ι _ K η T x g v S _ run
  exact ⟨LeanOptimization.Adaptive.full_cost_minimum (run.psd T le_rfl) (run.square T le_rfl),
    LeanOptimization.Adaptive.full_trace_eq_sqrt_min (run.psd T le_rfl) (run.square T le_rfl)⟩

theorem ml_energy : type_of% (@LeanOptML.Chapter06.full_energy.{v}) := by
  intro ι _ K η T x g v S _ run
  obtain ⟨w, hw, he⟩ := LeanOptimization.Adaptive.exists_full_solve
    (run.psd T le_rfl) (run.square T le_rfl)
  refine ⟨w, hw, ?_, he⟩
  rw [he]
  let r := full_iff.mp run
  exact r.toMetricRun.energy_sum_le r.energy_le

theorem ml_drift : type_of% (@LeanOptML.Chapter06.metric_drift.{v}) := by
  intro ι _ K D η T x g v S u run hd hu
  let r := full_iff.mp run
  have h := sum_le_sum (s := range T) fun t ht =>
    LeanOptimization.Adaptive.full_drift (r.psd _ (mem_range.mp ht).le) (r.psd _ (mem_range.mp ht))
      (r.update t (mem_range.mp ht)) (hd _ (r.mem t (mem_range.mp ht).le) _ hu)
  rw [← mul_sum, sum_range_sub (fun t => (S t).trace), r.initial, trace_zero, sub_zero] at h
  exact h

theorem ml_trace : type_of% (@LeanOptML.Chapter06.full_regret_trace.{v}) := by
  intro ι _ K D T x g v S u f _ run hK hD hd hu hs
  exact ((full_iff.mp run).regret_le_diameter hK hD hd hu hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hD.le)
      (run.psd T le_rfl).trace_nonneg)

theorem ml_full : type_of% (@LeanOptML.Chapter06.full_adagrad.{v}) := by
  intro ι _ K D T x g v S u f _ run hK hD hd hu hs
  rw [(ml_benchmark run).2]
  exact ml_trace run hK hD hd hu hs

theorem ml_diagonal : type_of% (@LeanOptML.Chapter06.diagonal_adagrad.{v}) := by
  intro ι _ K D T x g u f run hK hD hd hu hs
  exact (diag_optimal_diameter run hK hD hd hu hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hD.le)
      (Real.sqrt_nonneg _))

open Lean in
run_cmd do
  let results := [``weighted_step, ``full_step, ``full_drift, ``diagonal_step, ``diagonal_least,
    ``full_least, ``full_regret, ``full_regret_tuned, ``full_regret_diameter,
    ``diag_regret, ``diag_regret_tuned, ``diag_regret_diameter, ``full_optimum,
    ``diag_optimal, ``diag_optimal_diameter, ``ml_increment, ``ml_optimum,
    ``ml_benchmark, ``ml_energy, ``ml_drift, ``ml_trace, ``ml_full, ``ml_diagonal]
  for name in results ++ [``full_iff, ``diag_iff] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} AdaGrad signatures and two trajectory equivalences."

end BookTests.Adaptive
