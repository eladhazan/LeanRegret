module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul

/-!
# Curvature from exp-concavity

Adapted from LeanOCO Chapter 4. A lower bound `-b` on the normalized
linear prediction gives a quadratic coefficient `1 / (2 (1+b))`.
The same scalar estimate bounds the log determinant of a rank-one
update when the prediction is the nonnegative leverage score.
-/

@[expose] public section

namespace LeanOptimization.OnlineNewton

/-- A one-sided domain bound suffices. For nonnegative `z`, take `b = 0`. -/
theorem log_one_sub {b z : ℝ} (hb : 0 ≤ b) (hl : -b ≤ z) (hu : z < 1) :
    Real.log (1 - z) ≤ -z - z ^ 2 / (2 * (1+b)) := by
  let F : ℝ → ℝ := fun t => Real.log (1 - t*z) + t*z + (t*z)^2 / (2*(1+b))
  let F' : ℝ → ℝ := fun t => -(t * z^2 * (b + t*z)) / ((1+b) * (1-t*z))
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - t*z := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h]
    exact sub_pos.mpr ((mul_lt_mul_of_pos_left hu h).trans_le (by simpa using ht.2))
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (F' t) t := by
    have h := (hasDerivAt_id' t).mul_const z
    have he := ((((h.const_sub 1).log (hm t ht).ne').add h).add ((h.pow 2).div_const (2*(1+b))))
    convert he using 1
    unfold F'
    have hpos := hm t ht
    field_simp
    ring
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have hc' : 0 ≤ b + c*z := by
    linarith only [mul_le_mul_of_nonneg_left hl hc.1.le, mul_le_mul_of_nonneg_right hc.2.le hb]
  have hn : F' c ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hc.1.le (sq_nonneg z)) hc'))
      (mul_nonneg (by positivity) (hm _ (Set.Ioo_subset_Icc_self hc)).le)
  rw [he] at hn
  simp [F] at hn
  linarith only [hn]

theorem log_one_sub_quadratic {z : ℝ} (hl : -1 ≤ z) (hu : z < 1) :
    Real.log (1 - z) ≤ -z - z ^ 2 / 4 := by
  simpa only [show (2:ℝ) * (1+1) = 4 by norm_num] using log_one_sub zero_le_one hl hu

variable {ι : Type*} [Fintype ι]

/-- The exponential transform is concave on the feasible set. -/
def ExpConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) (α : ℝ) (f : E → ℝ) : Prop :=
  ConcaveOn ℝ K (fun z => Real.exp (-α * f z))

variable {K : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {x y g : ι → ℝ} {α γ G D : ℝ}

/-- The tangent bound to the exponential transform along the comparison chord. -/
theorem ExpConcaveOn.tangent (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0) :
    Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)) := by
  unfold ExpConcaveOn at hc
  have hc' := hc.comp_affineMap (AffineMap.lineMap y x)
  have ht : HasDerivAt ((fun z => Real.exp (-α * f z)) ∘ (AffineMap.lineMap y x : ℝ →ᵃ[ℝ] _))
      (Real.exp (-α * f y) * (-α * (g ⬝ᵥ (x - y)))) 0 := by
    simpa [Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using (hd.const_mul (-α)).exp
  have hs := hc'.slope_le_of_hasDerivAt (by simpa using hy) (by simpa using hx) zero_lt_one ht
  simp [slope] at hs
  rw [show α * (f y - f x) = -α * f x - -α * f y by ring, Real.exp_sub]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  simp only [dotProduct_sub, neg_mul]
  linarith only [hs]

open Filter Topology

/-- A supporting subgradient of the loss gives a supporting plane from above
for its exponential transform. This includes nonsmooth boundary points. -/
theorem ExpConcaveOn.tangent_of_subgradient (hc : ExpConcaveOn K α f)
    (hy : y ∈ K) (hx : x ∈ K) (ha : 0 < α)
    (hs : ∀ z ∈ K, f y + g ⬝ᵥ (z - y) ≤ f z) :
    Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)) := by
  let w := Real.exp (α * (f y - f x))
  let q := α * (g ⬝ᵥ (x - y))
  have hw : 0 < w := Real.exp_pos _
  -- The chord lies below the exponential of the supporting affine function.
  have chord (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (1 - t) + t * w ≤ Real.exp (-(t * q)) := by
    have hz := hc.1 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hlo := hc.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hsup := hs _ hz
    rw [show (1 - t) • y + t • x - y = t • (x - y) by
      rw [sub_smul, one_smul, smul_sub]
      abel, dotProduct_smul, smul_eq_mul] at hsup
    simp only [smul_eq_mul] at hlo
    have he : Real.exp (-α * f y) * w = Real.exp (-α * f x) := by
      unfold w
      rw [← Real.exp_add]
      congr 1
      ring
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-α * f y))
    rw [mul_add, mul_left_comm _ t w, he, mul_comm _ (1 - t), ← Real.exp_add]
    refine hlo.trans (Real.exp_le_exp.mpr ?_)
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hsup ha.le]
  -- Compare slopes at zero using 1 + tq ≤ exp (tq).
  have hlim : Tendsto (fun t : ℝ => t * ((1 - w) * q)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.mul_const ((1 - w) * q)
  change w ≤ 1 - q
  suffices w - 1 + q ≤ 0 by linarith only [this]
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hnon : 0 ≤ (1 - t) + t * w :=
    add_nonneg (sub_nonneg.mpr ht.2.le) (mul_nonneg ht.1.le hw.le)
  have hprod : ((1 - t) + t * w) * (t * q + 1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * q)) hnon).trans ?_
    refine (mul_le_mul_of_nonneg_right (chord t ht) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hprod]

/-- A derivative along a feasible chord supplies the supporting inequality. -/
theorem ExpConcaveOn.support_of_deriv (hc : ExpConcaveOn K α f)
    (hy : y ∈ K) (hx : x ∈ K) (ha : 0 < α)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0) :
    f y + g ⬝ᵥ (x - y) ≤ f x := by
  have h := (Real.add_one_le_exp _).trans (hc.tangent hy hx hd)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

/-- Only the signed prediction toward a fixed comparator needs to be bounded.
In particular `γ = α / (1 + α * B)` is admissible. -/
theorem lower_of_tangent {B : ℝ}
    (htan : Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)))
    (hB : 0 ≤ B) (hb : -B ≤ g ⬝ᵥ (x - y)) (ha : 0 < α)
    (hγ : γ * (1 + α * B) ≤ α) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 := by
  have hl : -(α * B) ≤ α * (g ⬝ᵥ (x - y)) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hb ha.le
  have hu := sub_pos.mp ((Real.exp_pos _).trans_le htan)
  have hlog := (Real.log_le_log (Real.exp_pos _) htan).trans (log_one_sub (by positivity) hl hu)
  rw [Real.log_exp] at hlog
  rw [← neg_sub x y, dotProduct_neg]
  apply le_of_mul_le_mul_left _ ha
  have hquad : α * (γ / 2 * (g ⬝ᵥ (x - y)) ^ 2) ≤
      (α * (g ⬝ᵥ (x - y))) ^ 2 / (2 * (1 + α * B)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hγ (show 0 ≤ α * (g ⬝ᵥ (x - y)) ^ 2 by positivity)]
  linarith only [hlog, hquad]

/-- The standard two scale constraints imply the more general tuning condition. -/
theorem admissible {B : ℝ} (hγ : 0 < γ) (ha : 2 * γ ≤ α) (hscale : 2 * γ * B ≤ 1) :
    γ * (1 + α * B) ≤ α := by
  have hp : 0 < α := by linarith
  linarith only [ha, mul_le_mul_of_nonneg_left hscale hp.le]

/-- Lemma 4.3 for any chosen subgradient on the feasible set. -/
theorem expConcave_lower_of_subgradient (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hs : ∀ z ∈ K, f y + g ⬝ᵥ (z - y) ≤ f z)
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 :=
  lower_of_tangent (hc.tangent_of_subgradient hy hx
    (lt_of_lt_of_le (by positivity : 0 < 2 * γ) ha) hs)
    ((abs_nonneg _).trans hb) (abs_le.mp hb).1 (lt_of_lt_of_le (by positivity) ha)
    (admissible hγ ha hscale)

/-- Lemma 4.3 when only the derivative toward the comparator is known. -/
theorem expConcave_lower (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0)
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 :=
  lower_of_tangent (hc.tangent hy hx hd)
    ((abs_nonneg _).trans hb) (abs_le.mp hb).1 (lt_of_lt_of_le (by positivity) ha)
    (admissible hγ ha hscale)

end LeanOptimization.OnlineNewton
