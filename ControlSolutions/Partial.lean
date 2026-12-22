module

public import LeanControl.PartialObservation
public import LeanControl.BlockHistory
public import LeanControl.MemoryExample
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Integration

/-! Exercises 14.1, 14.2, 14.6 and 15.1. The first round is indexed by zero. -/
@[expose] public section
namespace ControlSolutions.Partial

open Finset MeasureTheory ProbabilityTheory LeanOptimization.OnlineControl
open scoped RealInnerProductSpace

section Response
variable {S U Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The difference equation gives both the online recursion and its closed form.
The last input is propagated through zero additional transitions. -/
theorem response (A : ℕ → S →L[ℝ] S) (B : ℕ → U →L[ℝ] S) (C : ℕ → S →L[ℝ] Y)
    (u : ℕ → U) (x x₀ w : ℕ → S) (start : x 0 = x₀ 0)
    (run : ∀ j, x (j+1) = A j (x j) + B j (u j) + w j)
    (base : ∀ j, x₀ (j+1) = A j (x₀ j) + w j) (t : ℕ) :
    let z := x - x₀
    z 0 = 0 ∧ z (t+1) = A t (z t) + B t (u t) ∧
    C t (x₀ t) = C t (x t) - C t (z t) ∧
    z t = ∑ j ∈ range t, PartialObservation.propagate A (j+1) (B j (u j)) (t-1-j) := by
  intro z
  have init : z 0 = 0 := sub_eq_zero.mpr start
  have recn (i) : z (i+1) = A i (z i) + B i (u i) := by
    simp only [z, Pi.sub_apply, run, base, map_sub]
    abel
  exact ⟨init, recn t, by simp [z, map_sub], PartialObservation.time_response A B u z init recn t⟩

end Response

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exercise 14.2. Shift the entire pair and prepend a zero. The coordinates
within a single pair need not be independent. -/
theorem paired_noise {S Y : Type*} [Zero S] [MeasurableSpace S] [MeasurableSpace Y]
    {ξ : ℕ → Ω → S × Y} {ν : Measure (S × Y)}
    (hi : iIndepFun ξ P) (hl : ∀ t, HasLaw (ξ t) ν P) :
    let embed := fun z : S × Y => ((0 : S), z)
    let η := fun t : ℕ => embed ∘ ξ (t+1)
    iIndepFun η P ∧ ∀ t, HasLaw (η t) (ν.map embed) P := by
  intro embed η
  have hm : Measurable embed := measurable_const.prodMk measurable_id
  have h : HasLaw embed (ν.map embed) ν := ⟨hm.aemeasurable, rfl⟩
  exact ⟨(hi.precomp Nat.succ_injective).comp (fun _ => embed) (fun _ => hm),
    fun t => h.comp (hl (t+1))⟩

section Memory

/-- Only the first state coordinate is noisy. The vector disturbances are
independent and have the same (possibly singular) Gaussian law. -/
theorem vector_noise {ξ : ℕ → Ω → ℝ} (hi : iIndepFun ξ P)
    (law : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) :
    let embed := ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)
    let w := fun t => embed ∘ ξ t
    iIndepFun w P ∧ ∀ j, HasGaussianLaw (w j) P ∧
      HasLaw (w j) ((gaussianReal 0 1).map embed) P := by
  intro embed w
  have h : HasLaw embed ((gaussianReal 0 1).map embed) (gaussianReal 0 1) :=
    ⟨embed.measurable.aemeasurable, rfl⟩
  exact ⟨hi.comp (fun _ => embed) (fun _ => embed.measurable),
    fun j => ⟨(law j).hasGaussianLaw.map_fun embed, h.comp (law j)⟩⟩


private theorem inner_product {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hf' hg'
  rw [hf', hg']
  simp [mul_comm]

/-- Exercise 14.6. Start from any sequence of independent standard normal
random variables. In L², form the measured signal a and its hidden delay b.
The loss is the sum of expected squares of the second measured coordinate e.
A policy using the previous measurement pays one, whereas every fixed
observation gain (p,q) pays at least (T-3)/2 over T ≥ 3 rounds. -/
theorem gaussian_memory [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hi : iIndepFun ξ P) (law : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) :
    ∃ (c : Lp ℝ 2 P) (a b : ℕ → Lp ℝ 2 P),
      (⇑c =ᵐ[P] fun _ => (1:ℝ)) ∧ a 0 = 0 ∧ (∀ j, ⇑(a (j+1)) =ᵐ[P] ξ j) ∧
      b 0 = 0 ∧ (∀ j, b (j+1) = a j) ∧
      (∃ e : ℕ → Lp ℝ 2 P, e 0 = c ∧
        (∀ j, e (j+1) = (if j = 0 then 0 else a (j-1)) - b j) ∧
        ∀ T, (∑ t ∈ range (T+1), ∫ ω, (e t ω)^2 ∂P) = 1) ∧
      ∀ (p q : ℝ) (e : ℕ → Lp ℝ 2 P), e 0 = c →
        (∀ j, e (j+1) = p • a j + q • e j - b j) →
        ∀ T : ℕ, (T:ℝ)/2 ≤ ∑ t ∈ range (T+3), ∫ ω, (e t ω)^2 ∂P := by
  have hl (j) : MemLp (ξ j) 2 P := (law j).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  let c := (memLp_const (μ := P) (p := 2) (1:ℝ)).toLp _
  let a : ℕ → Lp ℝ 2 P
    | 0 => 0
    | j+1 => (hl j).toLp _
  let b : ℕ → Lp ℝ 2 P
    | 0 => 0
    | j+1 => a j
  have mean (j) : (∫ ω, ξ j ω ∂P) = 0 := by
    rw [(law j).integral_eq, integral_id_gaussianReal]
  have norm_one {x : Lp ℝ 2 P} (h : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x]
  have unit : ‖c‖ = 1 := by
    apply norm_one
    unfold c
    rw [inner_product]
    simp
  have variance (j : ℕ) : ‖a (j+1)‖ = 1 := by
    apply norm_one
    rw [show a (j+1) = (hl j).toLp _ from rfl, inner_product]
    have hv := (law j).variance_eq
    rw [variance_eq_integral (law j).aemeasurable, mean, variance_id_gaussianReal] at hv
    simpa [sq] using hv
  have center (j) : ⟪a j,c⟫ = 0 := by
    cases j with
    | zero => simp [a]
    | succ j =>
      unfold c
      rw [show a (j+1) = (hl j).toLp _ from rfl, inner_product]
      simp [mean]
  have fresh (j k : ℕ) (hk : k < j) : ⟪a j,a k⟫ = 0 := by
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => simp [a]
      | succ k =>
        rw [show a (j+1) = (hl j).toLp _ from rfl, show a (k+1) = (hl k).toLp _ from rfl,
          inner_product]
        have hf := (hi.indepFun (show j ≠ k by omega)).integral_mul_eq_mul_integral
          (hl j).aestronglyMeasurable (hl k).aestronglyMeasurable
        simpa [mean] using hf
  have loss (x : Lp ℝ 2 P) : (∫ ω, (x ω)^2 ∂P) = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  refine ⟨c, a, b, (memLp_const _).coeFn_toLp, rfl, fun j => (hl j).coeFn_toLp,
    rfl, fun j => rfl, ?_, ?_⟩
  · let e : ℕ → Lp ℝ 2 P := fun j => if j = 0 then c else 0
    have step (j : ℕ) : e (j+1) = (if j = 0 then 0 else a (j-1)) - b j := by
      cases j <;> simp [e,b]
    refine ⟨e, by simp [e], step, fun T => ?_⟩
    simp_rw [loss]
    exact (MemoryExample.memory_loss a b e rfl (fun _ => rfl) (by simpa [e] using unit) step T).2
  · intro p q e he step T
    simp_rw [loss]
    exact MemoryExample.static_total e
      (MemoryExample.static_loss c a b e p q unit rfl rfl he (fun _ => rfl) step
        variance center fresh) T

end Memory
end ControlSolutions.Partial
