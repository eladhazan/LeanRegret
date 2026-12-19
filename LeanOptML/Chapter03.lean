module

public import LeanOCO.Chapter02.Polyak
public import LeanOCO.Chapter03.MeasureSGD

/-!
# Optimization for Machine Learning · Chapter 3

For the unconstrained rates the trajectories start at index zero. The T
gradients in the average are evaluated at indices 0 through T - 1. We
bound the initial gap against *every* point, so no minimum need be attained.

The stochastic proof uses LeanOCO's weak form of conditional unbiasedness,
tested against the gradient at the current iterate. Only second moments of
the sampled gradients are bounded. The probability law can be continuous.
-/

@[expose] public section

namespace LeanOptML.Chapter03

open Finset MeasureTheory LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {α β D M η σ : ℝ} {T : ℕ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A bound relative to the infimum implies the comparison used below. -/
theorem initial_gap {a : E} (hb : BddBelow (Set.range f))
    (hm : f a - (⨅ z, f z) ≤ M) (y : E) : f a - f y ≤ M :=
  (sub_le_sub_left (ciInf_le hb y) _).trans hm

/-- Smoothness for a step in *any* direction, separating the error term. -/
theorem descent_step (hs : UpperModel f g β) (hη : 0 ≤ η) (a v : E) :
    η * (‖g a‖ ^ 2 + inner ℝ (v - g a) (g a)) ≤
      f a - f (a - η • v) + β / 2 * η ^ 2 * ‖v‖ ^ 2 := by
  have h := hs a (a - η • v)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right,
    real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hη] at h
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (g a) v]
  linarith only [h]

/-- Theorem 3.2. The sharper factor 2 under the initial gap convention
immediately gives the factor 4 in the notes. -/
theorem gd_stationarity {x : ℕ → E}
    (hs : UpperModel f g β) (hb : 0 < β) (hT : 0 < T)
    (hgap : ∀ z, f (x 0) - f z ≤ M)
    (step : ∀ t < T, x (t + 1) = x t - (1 / β) • g (x t)) :
    (∑ t ∈ range T, ‖g (x t)‖ ^ 2) / (T : ℝ) ≤ 4 * M * β / T := by
  have hM : 0 ≤ M := by simpa using hgap (x 0)
  have he (t : ℕ) (ht : t < T) :
      ‖g (x t)‖ ^ 2 ≤ 2 * β * (f (x t) - f (x (t + 1))) := by
    have h := descent_step hs (by positivity : 0 ≤ 1 / β) (x t) (g (x t))
    rw [sub_self, inner_zero_left, add_zero, ← step t ht] at h
    field_simp at h
    linarith only [h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := sum_le_sum (s := range T) (fun t h => he t (mem_range.mp h))
  rw [← mul_sum, sum_range_sub' (fun t => f (x t))] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left (hgap (x T)) hb.le, mul_nonneg hM hb.le]

omit [InnerProductSpace ℝ E] in
/-- Pick a pre-update iterate of smallest squared gradient norm. -/
theorem best_gradient (x : ℕ → E) (g : E → E) (hT : 0 < T) :
    ∃ i < T, ‖g (x i)‖ ^ 2 ≤ (∑ t ∈ range T, ‖g (x t)‖ ^ 2) / (T : ℝ) := by
  obtain ⟨i, hi, hmin⟩ := (range T).exists_min_image (fun t => ‖g (x t)‖ ^ 2)
    ⟨0, mem_range.mpr hT⟩
  refine ⟨i, mem_range.mp hi, (le_div_iff₀ (by positivity)).mpr ?_⟩
  have h : ∑ _t ∈ range T, ‖g (x i)‖ ^ 2 ≤ ∑ t ∈ range T, ‖g (x t)‖ ^ 2 :=
    sum_le_sum hmin
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm] using h

/-- Lemma 3.3, the convex case. Only the distance of this iterate to
the comparator must be bounded. -/
theorem convex_gap (hc : LowerModel f g 0) {x u : E} (hd : ‖x - u‖ ≤ D) :
    f x - f u ≤ D * ‖g x‖ := by
  have h := hc x u
  rw [← neg_sub x u, inner_neg_right] at h
  linarith only [h, real_inner_le_norm (g x) (x - u),
    mul_le_mul_of_nonneg_left hd (norm_nonneg (g x))]

/-- Lemma 3.3, the strongly convex case, via OCO Lemma 2.4. -/
theorem strong_gap (hc : LowerModel f g α) (ha : 0 < α) (x u : E) :
    f x - f u ≤ ‖g x‖ ^ 2 / (2 * α) :=
  hc.gap_le_gradient ha x u

/-- Constant step in Theorem 3.4. -/
noncomputable def sgdRate (M β σ : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (M / (β * σ ^ 2 * T))

private theorem balance {A : ℝ} (hM : 0 < M) (hb : 0 < β) (hσ : 0 < σ)
    (hT : 0 < T) (hr : η = sgdRate M β σ T)
    (h : η * A ≤ M + β / 2 * η ^ 2 * (T * σ ^ 2)) :
    A / (T : ℝ) ≤ 2 * Real.sqrt (M * β * σ ^ 2 / T) := by
  have hη : 0 < η := by rw [hr, sgdRate]; positivity
  have hs : η ^ 2 = M / (β * σ ^ 2 * T) := by
    rw [hr, sgdRate, Real.sq_sqrt (by positivity)]
  have he : β / 2 * η ^ 2 * (T * σ ^ 2) = M / 2 := by
    rw [hs]
    field_simp
  have hp : η * T * Real.sqrt (M * β * σ ^ 2 / T) = M := by
    have hh : (η * T * Real.sqrt (M * β * σ ^ 2 / T)) ^ 2 = M ^ 2 := by
      rw [mul_pow, mul_pow, hs, Real.sq_sqrt (by positivity)]
      field_simp
    have hh' := congrArg Real.sqrt hh
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hM.le] at hh'
    exact hh'
  rw [he] at h
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hη
  linarith only [hp, h, hM]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {x v : Ω → ℕ → E}

/-- Theorem 3.4. The integral is the expected squared norm at an
independent uniform pre-update index. Smoothness is the only one-sided
model used, so no convexity is required. -/
theorem sgd_stationarity (hs : UpperModel f g β) (hc : Continuous g)
    (hM : 0 < M) (hb : 0 < β) (hσ : 0 < σ) (hT : 0 < T)
    (hr : η = sgdRate M β σ T)
    (hgap : ∀ᵐ ω ∂P, ∀ z, f (x ω 0) - f z ≤ M)
    (step : ∀ᵐ ω ∂P, ∀ t < T, x ω (t + 1) = x ω t - η • v ω t)
    (hunb : ∀ t < T, LeanOCO.Chapter06.UnbiasedAt P (fun ω => x ω t)
      (fun ω => v ω t) (fun ω => g (x ω t)))
    (ig : ∀ t < T, Integrable (fun ω => ‖g (x ω t)‖ ^ 2) P)
    (ie : ∀ t < T, Integrable (fun ω =>
      inner ℝ (v ω t - g (x ω t)) (g (x ω t))) P)
    (iv : ∀ t < T, Integrable (fun ω => ‖v ω t‖ ^ 2) P)
    (hm : ∀ t < T, (∫ ω, ‖v ω t‖ ^ 2 ∂P) ≤ σ ^ 2) :
    (∫ ω, (∑ t ∈ range T, ‖g (x ω t)‖ ^ 2) / (T : ℝ) ∂P)
      ≤ 2 * Real.sqrt (M * β * σ ^ 2 / T) := by
  have hη : 0 < η := by rw [hr, sgdRate]; positivity
  let G := fun t ω => ‖g (x ω t)‖ ^ 2
  let V := fun t ω => ‖v ω t‖ ^ 2
  let R := fun t ω => inner ℝ (v ω t - g (x ω t)) (g (x ω t))
  have iG (t : ℕ) (ht : t ∈ range T) : Integrable (G t) P := ig t (mem_range.mp ht)
  have iV (t : ℕ) (ht : t ∈ range T) : Integrable (V t) P := iv t (mem_range.mp ht)
  have iR (t : ℕ) (ht : t ∈ range T) : Integrable (R t) P := ie t (mem_range.mp ht)
  have hzero : (∫ ω, ∑ t ∈ range T, R t ω ∂P) = 0 := by
    rw [integral_finsetSum _ iR]
    exact sum_eq_zero fun t ht => hunb t (mem_range.mp ht) g hc (iR t ht)
  have hcost : (∫ ω, ∑ t ∈ range T, V t ω ∂P) ≤ T * σ ^ 2 := by
    rw [integral_finsetSum _ iV]
    have h : (∑ t ∈ range T, ∫ ω, V t ω ∂P) ≤ ∑ _t ∈ range T, σ ^ 2 :=
      sum_le_sum fun t ht => hm t (mem_range.mp ht)
    simpa only [sum_const, card_range, nsmul_eq_mul] using h
  have hpath : ∀ᵐ ω ∂P, η * ((∑ t ∈ range T, G t ω) + ∑ t ∈ range T, R t ω)
      ≤ M + β / 2 * η ^ 2 * ∑ t ∈ range T, V t ω := by
    filter_upwards [hgap, step] with ω h₀ hstep
    have h (t : ℕ) (ht : t ∈ range T) :
        η * (G t ω + R t ω) ≤
          f (x ω t) - f (x ω (t + 1)) + β / 2 * η ^ 2 * V t ω := by
      rw [hstep t (mem_range.mp ht)]
      exact descent_step hs hη.le (x ω t) (v ω t)
    have hh := sum_le_sum h
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_range_sub' (fun t => f (x ω t))] at hh
    exact hh.trans (add_le_add (h₀ (x ω T)) le_rfl)
  have il : Integrable (fun ω => η * ((∑ t ∈ range T, G t ω) +
      ∑ t ∈ range T, R t ω)) P :=
    ((integrable_finsetSum _ iG).add (integrable_finsetSum _ iR)).const_mul _
  have ir : Integrable (fun ω => M + β / 2 * η ^ 2 * ∑ t ∈ range T, V t ω) P :=
    (integrable_const _).add ((integrable_finsetSum _ iV).const_mul _)
  have hh := integral_mono_ae il ir hpath
  rw [integral_const_mul, integral_add (integrable_finsetSum _ iG) (integrable_finsetSum _ iR),
    hzero, add_zero, integral_add (integrable_const _) ((integrable_finsetSum _ iV).const_mul _),
    integral_const_mul] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  rw [integral_div]
  apply balance hM hb hσ hT hr
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost (by positivity)))

end LeanOptML.Chapter03

