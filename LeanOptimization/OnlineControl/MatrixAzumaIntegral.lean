module

public import LeanOptimization.OnlineControl.MatrixAzuma
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Matrix Azuma with scalar expectation hypotheses

On an arbitrary probability space the only centering hypothesis used below
is that the trace expansion's linear term has expectation zero. Integrability,
measurability of the tail event and this centering property are explicit
inputs. The passage from an abstract matrix-valued conditional expectation
to these hypotheses is separate.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.MatrixAzuma

open MeasureTheory Real Finset

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} {σ ε : ℝ} {S : ℕ → Ω → E →ₗ[ℝ] E}

/-- Theorem 8.3 on general probability spaces, under the scalar testing
condition required for the linear term. -/
theorem matrix_azuma_integral (hK : 0 < K) (hσ : 0 < σ) (hε : 0 < ε)
    (sym : ∀ t ω, (S t ω).IsSymmetric)
    (start : ∀ᵐ ω ∂μ, S 0 ω = 0)
    (bound : ∀ᵐ ω ∂μ, ∀ t < K, ∀ x : E, ‖x‖ = 1 →
      ‖(S (t+1) ω - S t ω) x‖ ^ 2 ≤ σ ^ 2)
    (integrable : ∀ t ≤ K, Integrable (fun ω => potential (sym t ω) (ε / (4*σ^2))) μ)
    (center : ∀ t < K,
      Integrable (fun ω => linearTerm (sym t ω) (ε / (4*σ^2)) (S (t+1) ω - S t ω)) μ ∧
      ∫ ω, linearTerm (sym t ω) (ε / (4*σ^2)) (S (t+1) ω - S t ω) ∂μ = 0)
    (meas : MeasurableSet {ω | Reaches (S K ω) (K * ε)}) :
    μ.real {ω | Reaches (S K ω) (K * ε)} ≤
      (Module.finrank ℝ E : ℝ) * exp (-(K : ℝ) * ε ^ 2 / (8 * σ ^ 2)) := by
  let θ := ε / (4 * σ ^ 2)
  let v := θ ^ 2 * σ ^ 2
  let F (t : ℕ) (ω : Ω) := potential (sym t ω) θ
  let L (t : ℕ) (ω : Ω) := linearTerm (sym t ω) θ (S (t+1) ω - S t ω)
  let m (t : ℕ) := ∫ ω, F t ω ∂μ
  let event := {ω | Reaches (S K ω) (K * ε)}
  have nonneg (t : ℕ) (ω : Ω) : 0 ≤ F t ω :=
    sum_nonneg fun _ _ => (exp_pos _).le
  have hi (t : ℕ) (ht : t ≤ K) : Integrable (F t) μ := integrable t ht
  have hθ : 0 ≤ θ := by unfold θ; positivity
  by_cases h : ε ≤ σ
  · have small : v ≤ 1 := by
      calc
        _ = ε ^ 2 / (16 * σ ^ 2) := by unfold v θ; field_simp; ring
        _ ≤ 1 := by
          rw [div_le_iff₀ (by positivity : 0 < 16 * σ ^ 2)]
          nlinarith [sq_nonneg σ]
    have step (t : ℕ) (ht : t < K) : m (t+1) ≤ exp (2*v) * m t := by
      apply scalar_step (v := v) (by unfold v; positivity) small
        (integral_nonneg (nonneg t))
      have hL : Integrable (L t) μ := (center t ht).1
      have zero : ∫ ω, L t ω ∂μ = 0 := (center t ht).2
      have aux := integral_mono_ae ((hi (t+1) ht).const_mul (2-v))
        (((hi t ht.le).const_mul (2+v)).add (hL.const_mul (2*θ)))
        (show (fun ω => (2-v) * F (t+1) ω) ≤ᵐ[μ]
          (fun ω => (2+v) * F t ω + 2*θ * L t ω) from
          bound.mono fun ω hw => trace_step (sym (t+1) ω) (sym t ω) θ σ (hw t ht))
      simp only [Pi.add_apply] at aux
      rw [integral_add ((hi t ht.le).const_mul (2+v)) (hL.const_mul (2*θ)),
        integral_const_mul, integral_const_mul, integral_const_mul, zero, mul_zero, add_zero] at aux
      exact aux
    have moment : ∀ t ≤ K, m t ≤ exp ((t : ℝ) * (2*v)) * (Module.finrank ℝ E : ℝ) := by
      intro t ht
      induction t with
      | zero =>
        have h₀ : F 0 =ᵐ[μ] fun _ => (Module.finrank ℝ E : ℝ) :=
          start.mono fun ω hw => initial_potential (sym 0 ω) hw θ
        simp [m, integral_congr_ae h₀]
      | succ t ih =>
        refine (step t ht).trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht))
          (exp_pos _).le).trans_eq ?_)
        rw [← mul_assoc, ← exp_add, Nat.cast_succ, add_mul, one_mul, add_comm (2 * v)]
    have markov : μ.real event * exp (θ * (K * ε)) ≤ m K := by
      have aux : event.indicator (fun _ => exp (θ * (K * ε))) ≤ F K := by
        intro ω
        by_cases hw : ω ∈ event
        · rw [Set.indicator_of_mem hw]
          obtain ⟨i, hi'⟩ := (reaches_iff (sym K ω) _).mp hw
          exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi' hθ)).trans
            (single_le_sum (f := fun j => exp (θ * (sym K ω).eigenvalues rfl j))
              (fun _ _ => (exp_pos _).le) (mem_univ i))
        · rw [Set.indicator_of_notMem hw]
          exact nonneg K ω
      have est := integral_mono ((integrable_const _).indicator meas) (hi K le_rfl) aux
      rw [integral_indicator_const _ meas, smul_eq_mul] at est
      exact est
    apply le_of_mul_le_mul_right _ (exp_pos (θ * (K * ε)))
    refine (markov.trans (moment K le_rfl)).trans_eq ?_
    rw [mul_assoc, ← exp_add, mul_comm (exp _)]
    congr 2
    unfold v θ
    field_simp
    ring
  · have avoid : ∀ᵐ ω ∂μ, ω ∉ event := by
      filter_upwards [start, bound] with ω h₀ hb
      intro hit
      obtain ⟨i, hval⟩ := (reaches_iff (sym K ω) _).mp hit
      let u := (sym K ω).eigenvectorBasis rfl i
      have hu : ‖u‖ = 1 := OrthonormalBasis.norm_eq_one _ _
      have disp : ‖S K ω u‖ ≤ (K : ℝ) * σ := by
        have tel := sum_range_sub (fun n => S n ω u) K
        rw [h₀, LinearMap.zero_apply, sub_zero] at tel
        rw [← tel]
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _t ∈ range K, σ := by
            apply sum_le_sum
            intro t ht
            have hx := hb t (mem_range.mp ht) u hu
            rw [LinearMap.sub_apply] at hx
            nlinarith only [hx, hσ]
          _ = _ := by simp
      have he : S K ω u = (sym K ω).eigenvalues rfl i • u :=
        (sym K ω).apply_eigenvectorBasis rfl _
      rw [he, norm_smul, hu, mul_one] at disp
      exact h ((mul_le_mul_iff_right₀ (show 0 < (K : ℝ) by exact_mod_cast hK)).mp
        (hval.trans ((le_abs_self _).trans disp)))
    have null : μ event = 0 := by simpa using ae_iff.mp avoid
    change μ.real event ≤ _
    rw [measureReal_def, null, ENNReal.toReal_zero]
    positivity

end LeanOptimization.OnlineControl.MatrixAzuma
