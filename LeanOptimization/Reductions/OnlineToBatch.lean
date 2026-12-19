module

public import LeanOptimization.FirstOrder.Averaging
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Online-to-batch conversion

Round `t` contributes an observed excess loss `g t`. The regret certificate
`B` can depend on all observations. Decisions may depend on previous examples.
We first bound the risk at a round drawn independently with probability
proportional to its weight. Convexity then permits returning the barycenter.

The tail bound separates the deterministic regret argument from concentration
of the sampling error. A conditional sub-Gaussian version is included.
-/

@[expose] public section

namespace LeanOptimization.OnlineToBatch

open Finset MeasureTheory ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {T : ℕ} {w : ℕ → ℝ} {B : Ω → ℝ} {g : ℕ → Ω → ℝ}

/-- The expected excess at a random round is bounded by expected regret
per unit weight. Only the mean of the observed excess needs to dominate
the expected population excess. The benchmark `b` is fixed before sampling. -/
theorem expected_random_iterate {r : ℕ → Ω → ℝ} {b : ℝ}
    (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hi : ∀ t < T, Integrable (g t) P) (hb : Integrable B P)
    (hir : ∀ t < T, Integrable (r t) P)
    (hmean : ∀ t < T, (∫ ω, r t ω - b ∂P) ≤ ∫ ω, g t ω ∂P)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w t * g t ω ≤ B ω) :
    (∑ t ∈ range T, w t * ∫ ω, r t ω ∂P) / (∑ t ∈ range T, w t) ≤
      b + (∫ ω, B ω ∂P) / (∑ t ∈ range T, w t) := by
  have hg (t : ℕ) (ht : t ∈ range T) : Integrable (fun ω => w t * g t ω) P :=
    (hi t (mem_range.mp ht)).const_mul _
  have h := integral_mono_ae (integrable_finsetSum _ hg) hb hr
  rw [integral_finsetSum _ hg] at h
  rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne', add_comm, ← sub_le_iff_le_add,
    mul_comm b, sum_mul, ← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) h
  intro t ht
  rw [← mul_sub, integral_const_mul]
  have ht' := mem_range.mp ht
  have hm := hmean t ht'
  rw [integral_sub (hir t ht') (integrable_const b), integral_const, probReal_univ, one_smul] at hm
  exact mul_le_mul_of_nonneg_left hm (hw t ht')

section Fresh

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
variable {ν : Measure Z} [IsProbabilityMeasure ν]

/-- Integrability and agreement of the two means for a decision independent
of the current sample. The decision itself can have an arbitrary law. -/
theorem fresh_example {X : Ω → H} {Y : Ω → Z} {loss : H × Z → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hlaw : P.map Y = ν)
    (hfresh : IndepFun X Y P) (hi : Integrable loss ((P.map X).prod ν)) :
    Integrable (fun ω => ∫ z, loss (X ω, z) ∂ν) P ∧
    Integrable (fun ω => loss (X ω, Y ω)) P ∧
    (∫ ω, ∫ z, loss (X ω, z) ∂ν ∂P) = ∫ ω, loss (X ω, Y ω) ∂P := by
  have hp := hfresh.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  rw [hlaw] at hp
  have hj : Integrable loss (P.map (fun ω => (X ω, Y ω))) := hp.symm ▸ hi
  refine ⟨hi.integral_prod_left.comp_measurable hx, hj.comp_measurable (hx.prodMk hy), ?_⟩
  rw [← integral_map (hx.prodMk hy).aemeasurable hj.aestronglyMeasurable, hp,
    integral_prod loss hi, integral_map hx.aemeasurable hi.integral_prod_left.aestronglyMeasurable]

/-- Sampling from a common population. Pairwise freshness between the current
decision and example suffices, including for a data-dependent regret bound.
The hypothesis space needs no linear or convex structure. -/
theorem random_iterate (loss : H × Z → ℝ)
    (X : ℕ → Ω → H) (Y : ℕ → Ω → Z) (u : H)
    (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hx : ∀ t < T, Measurable (X t)) (hy : ∀ t < T, Measurable (Y t))
    (hlaw : ∀ t < T, P.map (Y t) = ν) (hfresh : ∀ t < T, IndepFun (X t) (Y t) P)
    (hi : ∀ t < T, Integrable loss ((P.map (X t)).prod ν))
    (hu : Integrable (fun z => loss (u, z)) ν) (hb : Integrable B P)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w t * (loss (X t ω, Y t ω) - loss (u, Y t ω)) ≤ B ω) :
    (∑ t ∈ range T, w t * ∫ ω, ∫ z, loss (X t ω, z) ∂ν ∂P) / (∑ t ∈ range T, w t) ≤
      (∫ z, loss (u, z) ∂ν) + (∫ ω, B ω ∂P) / (∑ t ∈ range T, w t) := by
  have hf (t : ℕ) (ht : t < T) :=
    fresh_example (hx t ht) (hy t ht) (hlaw t ht) (hfresh t ht) (hi t ht)
  have hc (t : ℕ) (ht : t < T) : Integrable (fun z => loss (u, z)) (P.map (Y t)) := by
    rw [hlaw t ht]
    exact hu
  have hu' (t : ℕ) (ht : t < T) : Integrable (fun ω => loss (u, Y t ω)) P :=
    (hc t ht).comp_measurable (hy t ht)
  refine expected_random_iterate (b := ∫ z, loss (u, z) ∂ν)
    (g := fun t ω => loss (X t ω, Y t ω) - loss (u, Y t ω))
    (r := fun t ω => ∫ z, loss (X t ω, z) ∂ν) hw hpos
    (fun t ht => (hf t ht).2.1.sub (hu' t ht)) hb (fun t ht => (hf t ht).1) ?_ hr
  intro t ht
  rw [integral_sub (hf t ht).1 (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_sub (hf t ht).2.1 (hu' t ht), (hf t ht).2.2,
    ← integral_map (hy t ht).aemeasurable (hc t ht).aestronglyMeasurable, hlaw t ht]

end Fresh

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set E} {L : E → ℝ} {x : Ω → ℕ → E} {u : E}

/-- Convexity turns the random-round guarantee into one for the weighted
average. The mean comparison allows adaptive sampling without a product
measure assumption. -/
theorem expected_average (hc : ConvexOn ℝ K L)
    (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hm : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hi : ∀ t < T, Integrable (g t) P) (hb : Integrable B P)
    (hx : ∀ t < T, Integrable (fun ω => L (x ω t)) P)
    (ha : Integrable (fun ω => L ((range T).centerMass w (x ω))) P)
    (hmean : ∀ t < T, (∫ ω, L (x ω t) - L u ∂P) ≤ ∫ ω, g t ω ∂P)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w t * g t ω ≤ B ω) :
    (∫ ω, L ((range T).centerMass w (x ω)) ∂P) ≤
      L u + (∫ ω, B ω ∂P) / (∑ t ∈ range T, w t) := by
  refine le_trans ?_ (expected_random_iterate (r := fun t ω => L (x ω t))
    hw hpos hi hb hx hmean hr)
  have hj (t : ℕ) (ht : t ∈ range T) : Integrable (fun ω => w t * L (x ω t)) P :=
    (hx t (mem_range.mp ht)).const_mul _
  rw [le_div_iff₀ hpos, mul_comm, ← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hj]
  apply integral_mono_ae (ha.const_mul _) (integrable_finsetSum _ hj)
  filter_upwards [hm] with ω hω
  have h := centerMass_gap hc hw hpos hω u
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  exact (sub_le_sub_iff_right _).mp h

/-- Transfer any tail estimate for the discrepancy between population and
observed excess losses. The same random budget appears in the conclusion. -/
theorem tail {a δ : ℝ} (hc : ConvexOn ℝ K L)
    (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hm : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w t * g t ω ≤ B ω)
    (htail : P.real {ω | (∑ t ∈ range T, w t) * a <
      ∑ t ∈ range T, w t * (L (x ω t) - L u - g t ω)} ≤ δ) :
    P.real {ω | L u + B ω / (∑ t ∈ range T, w t) + a <
      L ((range T).centerMass w (x ω))} ≤ δ := by
  refine le_trans ?_ htail
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hm, hr] with ω hm' hr'
  intro hω
  have hj := centerMass_gap hc hw hpos hm' u
  have h := mul_lt_mul_of_pos_left (show L u + B ω / (∑ t ∈ range T, w t) + a <
      L ((range T).centerMass w (x ω)) from hω) hpos
  rw [mul_add, mul_add, mul_div_cancel₀ _ hpos.ne'] at h
  simp only [mul_sub, sum_sub_distrib] at hj ⊢
  linarith only [h, hj, hr']

/-- A sampling model for adaptive decisions. Conditional unbiasedness of
observed excess loss gives the mean comparison used by both expectations. -/
theorem mean_of_conditional {F : Filtration ℕ m} {r : ℕ → Ω → ℝ} {b : ℝ}
    (hc : ∀ t < T, P[g t | F t] =ᵐ[P] fun ω => r t ω - b) :
    ∀ t < T, (∫ ω, r t ω - b ∂P) = ∫ ω, g t ω ∂P := by
  intro t ht
  exact (integral_congr_ae (hc t ht).symm).trans (integral_condExp (F.le t))

/-- Conditional sub-Gaussian concentration for a weighted average. Here
`D t` is the weighted sampling discrepancy and `c t` its variance proxy.
The filtration at index `t` includes the observation from round `t`. -/
theorem subgaussian [StandardBorelSpace Ω] {F : Filtration ℕ m} {a : ℝ}
    {D : ℕ → Ω → ℝ} {c : ℕ → NNReal}
    (hc : ConvexOn ℝ K L)
    (hw : ∀ t < T, 0 ≤ w t) (hpos : 0 < ∑ t ∈ range T, w t)
    (hm : ∀ᵐ ω ∂P, ∀ t < T, x ω t ∈ K)
    (hr : ∀ᵐ ω ∂P, ∑ t ∈ range T, w t * g t ω ≤ B ω)
    (hD : ∀ t < T, ∀ ω, w t * (L (x ω t) - L u - g t ω) ≤ D t ω)
    (had : StronglyAdapted F D) (h0 : HasSubgaussianMGF (D 0) (c 0) P)
    (hs : ∀ t < T - 1, HasCondSubgaussianMGF (F t) (F.le t) (D (t+1)) (c (t+1)) P)
    (ha : 0 ≤ a) :
    P.real {ω | L u + B ω / (∑ t ∈ range T, w t) + a <
      L ((range T).centerMass w (x ω))} ≤
      Real.exp (-((∑ t ∈ range T, w t) * a)^2 / (2 * ↑(∑ t ∈ range T, c t))) := by
  refine tail hc hw hpos hm hr ?_
  refine le_trans (measureReal_mono ?_)
    (measure_sum_ge_le_of_hasCondSubgaussianMGF had h0 T hs (mul_nonneg hpos.le ha))
  intro ω hω
  exact le_trans (le_of_lt hω) (sum_le_sum fun t ht => hD t (mem_range.mp ht) ω)

end LeanOptimization.OnlineToBatch
