module

public import LeanOptimization.FirstOrder.Convex
public import LeanOptimization.FirstOrder.Averaging
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform averaging for convex stochastic optimization

The step sizes are independent of the horizon. At each query the oracle
error has zero mean when paired with the displacement from a fixed comparator.
Only the second moments of the sampled directions need a uniform bound.
-/

@[expose] public section

namespace LeanOptimization

open Finset MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {u : E} {f : E → ℝ} {D G : ℝ}

/-- The mean of the queried points, excluding the final updated point. -/
noncomputable def uniformAverage (T : ℕ) (x : ℕ → E) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ range T, x t

/-- The uniform mean over a positive horizon is feasible. -/
theorem uniformAverage_mem {x : ℕ → E} (hK : Convex ℝ K) (hT : 0 < T)
    (hx : ∀ t < T, x t ∈ K) : uniformAverage T x ∈ K := by
  have hpos : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simp [hT]
  have h := hK.centerMass_mem (z := x) (fun _ _ => zero_le_one) hpos
    (fun t ht => hx t (mem_range.mp ht))
  simpa [centerMass, uniformAverage] using h

/-- Jensen's inequality for the mean of the queried points. -/
theorem uniformAverage_gap {x : ℕ → E} (hf : ConvexOn ℝ K f) (hT : 0 < T)
    (hx : ∀ t < T, x t ∈ K) (u : E) :
    T * (f (uniformAverage T x) - f u) ≤ ∑ t ∈ range T, (f (x t) - f u) := by
  have hpos : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simp [hT]
  simpa [centerMass, uniformAverage] using
    centerMass_gap hf (fun _ _ => zero_le_one) hpos hx u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {grad : E → E} {x g : Ω → ℕ → E}

/-- Convex stochastic gradient descent with steps `D / (G * √(t+1))`.
The objective has a supporting direction `grad y` at each feasible `y`.
The oracle may depend on past samples. The scalar condition `hz` is imposed
at the actual random query. -/
theorem uniformAverage_expected_bound
    (run : ∀ᵐ ω ∂P, IsProjectedRun K T (convexRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hz : ∀ t < T, (∫ ω, inner ℝ (g ω t - grad (x ω t)) (x ω t - u) ∂P) = 0)
    (hi : Integrable (fun ω => f (uniformAverage T (x ω))) P)
    (he : ∀ t < T, Integrable (fun ω => inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) (hu : u ∈ K) :
    (∫ ω, f (uniformAverage T (x ω)) ∂P) ≤ f u + 3 * G * D / (2 * Real.sqrt T) := by
  let noise := fun t ω => inner ℝ (g ω t - grad (x ω t)) (x ω t - u)
  let cost := fun t ω => convexRate D G t / 2 * ‖g ω t‖ ^ 2
  let net := fun t ω => cost t ω - noise t ω
  let gap := fun ω => T * (f (uniformAverage T (x ω)) - f u)
  have path : ∀ᵐ ω ∂P, gap ω ≤ G * D * Real.sqrt T / 2 + ∑ t ∈ range T, net t ω := by
    filter_upwards [run] with ω hr
    have hx (t) (ht : t < T) := hr.mem t ht.le
    refine (uniformAverage_gap hf hT hx u).trans ?_
    have h := hr.convex_observed hf.1 hD hG hu (fun t ht => hd _ (hx t ht) u hu)
    unfold net
    conv_rhs => rw [sum_sub_distrib, ← add_sub_assoc]
    rw [le_sub_iff_add_le, ← sum_add_distrib]
    refine (sum_le_sum ?_).trans h
    intro t ht
    have a := hsub _ (hx t (mem_range.mp ht)) u hu
    rw [← neg_sub (x ω t) u, inner_neg_right] at a
    unfold noise
    rw [inner_sub_left]
    linarith only [a]
  have ic (t) (ht : t ∈ range T) : Integrable (cost t) P :=
    (hs t (mem_range.mp ht)).const_mul _
  have inet (t) (ht : t ∈ range T) : Integrable (net t) P :=
    (ic t ht).sub (he t (mem_range.mp ht))
  have budget : (∫ ω, ∑ t ∈ range T, net t ω ∂P) ≤ G * D * Real.sqrt T := by
    rw [integral_finsetSum _ inet]
    refine le_trans (sum_le_sum ?_) (convex_budget hD hG T)
    intro t ht
    have ht' := mem_range.mp ht
    unfold net
    rw [integral_sub (ic t ht) (he t ht'), hz t ht', sub_zero]
    unfold cost
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hg t ht') (by unfold convexRate; positivity)
  have ig : Integrable gap P := (hi.sub (integrable_const (f u))).const_mul _
  have h := integral_mono_ae ig ((integrable_const _).add (integrable_finsetSum _ inet)) path
  unfold gap at h
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_sub hi (integrable_const _),
    integral_add (integrable_const _) (integrable_finsetSum _ inet)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (show 0 < (T : ℝ) by positivity)
  have hsqrt : (T : ℝ) * (3 * G * D / (2 * Real.sqrt T)) =
      3 / 2 * G * D * Real.sqrt T := by
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [hsqrt]
  linarith only [h, budget]

end LeanOptimization
