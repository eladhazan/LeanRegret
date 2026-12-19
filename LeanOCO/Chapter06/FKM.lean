module

public import LeanOCO.Chapter02.Reduction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The one-point algorithm of Flaxman, Kalai and McMahan

Hazan, *Introduction to Online Convex Optimization*, §6.4, Algorithm 23.
Each recursive call integrates over a fresh direction. This keeps the
dependence of every future center on the observed losses explicit.
-/

@[expose] public section

namespace LeanOCO.Chapter06.FKM

open MeasureTheory Metric LeanOCO.Chapter02
open scoped NNReal Gradient Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {δ η D : ℝ} {K : Set E} {x u : E}

/-- The shrunken body, including the endpoint δ = 1. -/
noncomputable def shrink (K : Set E) (δ : ℝ) : Set E := (1 - δ) • K

theorem shrink_convex (hc : Convex ℝ K) (δ : ℝ) : Convex ℝ (shrink K δ) := hc.smul _

theorem shrink_mem (hu : u ∈ K) (δ : ℝ) : (1 - δ) • u ∈ shrink K δ :=
  ⟨u, hu, rfl⟩

theorem zero_mem (hball : closedBall (0 : E) 1 ⊆ K) (δ : ℝ) :
    (0 : E) ∈ shrink K δ := by
  simpa using shrink_mem (hball (mem_closedBall_self zero_le_one)) δ

/-- All the translates needed for ball smoothing are feasible. -/
theorem query_mem (hc : Convex ℝ K) (hball : closedBall (0 : E) 1 ⊆ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ shrink K δ)
    {z : E} (hz : z ∈ closedBall (0 : E) δ) : x + z ∈ K := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hw : δ⁻¹ • z ∈ K := by
    apply hball
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ,
      inv_mul_le_iff₀ hδ, mul_one]
    simpa [mem_closedBall] using hz
  simpa only [smul_inv_smul₀ hδ.ne'] using
    hc hv hw (sub_nonneg.mpr hδ') hδ.le (by ring)

/-- The action submitted to the loss oracle. -/
noncomputable def query (δ : ℝ) (x : E) (v : sphere (0 : E) 1) : E := x + δ • (v : E)

theorem query_feasible (hc : Convex ℝ K) (hball : closedBall (0 : E) 1 ⊆ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ shrink K δ) (v : sphere (0 : E) 1) :
    query δ x v ∈ K := by
  apply query_mem hc hball hδ hδ' hx
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere,
    Real.norm_of_nonneg hδ.le, mul_one]

/-- The only evaluation of f is at the query. -/
noncomputable def estimate (δ : ℝ) (f : E → ℝ) (x : E) (v : sphere (0 : E) 1) : E :=
  ((Module.finrank ℝ E : ℝ) / δ * f (query δ x v)) • (v : E)

theorem estimate_bound (hδ : 0 < δ) (f : E → ℝ) (x : E) (v : sphere (0 : E) 1)
    (h : |f (query δ x v)| ≤ 1) :
    ‖estimate δ f x v‖ ≤ (Module.finrank ℝ E : ℝ) / δ := by
  rw [estimate, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / δ)]
  exact mul_le_of_le_one_right (by positivity) h

noncomputable def step (proj : E → E) (δ η : ℝ) (f : E → ℝ) (x : E)
    (v : sphere (0 : E) 1) : E :=
  proj (x - η • estimate δ f x v)

variable [MeasurableSpace E] (σ : Measure (sphere (0 : E) 1))

/-- Expected regret relative to u, starting at center x in round t, with
k rounds left. The book's initial condition is t = 0, k = T, x = 0. -/
noncomputable def regret (proj : E → E) (δ η : ℝ) (f : ℕ → E → ℝ) (u : E) :
    ℕ → ℕ → E → ℝ
  | _, 0, _ => 0
  | t, k + 1, x => ∫ v, f t (query δ x v) - f t u +
      regret proj δ η f u (t+1) k (step proj δ η (f t) x v) ∂σ

variable {proj : E → E} {f : ℕ → E → ℝ}

omit [MeasurableSpace E] in
theorem projection_continuous (hc : Convex ℝ K) (hp : ∀ y, IsProjection K y (proj y)) :
    Continuous proj := by
  have h : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (hp x).nonexpansive (hp y) hc
  exact h.continuous

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure σ]

theorem integrable_direction {F : Type*} [NormedAddCommGroup F] {h : sphere (0 : E) 1 → F}
    (hc : Continuous h) : Integrable h σ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Continuity ensures all the iterated expectations are actual integrals. -/
theorem continuous_regret (hp : Continuous proj) (hf : ∀ t, Continuous (f t))
    (δ η : ℝ) (u : E) (t k : ℕ) : Continuous (regret σ proj δ η f u t k) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction k generalizing t with
  | zero =>
    simp only [show regret σ proj δ η f u t 0 = fun _ => 0 from by funext; rw [regret]]
    exact continuous_const
  | succ k ih =>
    let h := fun (x : E) (v : sphere (0 : E) 1) => f t (query δ x v) - f t u +
      regret σ proj δ η f u (t+1) k (step proj δ η (f t) x v)
    have hc : Continuous (Function.uncurry h) := by
      unfold h Function.uncurry step estimate query
      fun_prop
    have hr := continuous_parametric_integral_of_continuous (μ := σ) hc isCompact_univ
    simp only [Measure.restrict_univ] at hr
    convert hr using 1
    funext x
    rw [regret]

theorem integrable_round (hp : Continuous proj) (hf : ∀ t, Continuous (f t))
    (δ η : ℝ) (u : E) (t k : ℕ) (x : E) :
    Integrable (fun v => f t (query δ x v) - f t u +
      regret σ proj δ η f u (t+1) k (step proj δ η (f t) x v)) σ := by
  have hc := continuous_regret σ hp hf δ η u (t+1) k
  apply integrable_direction
  unfold step estimate query
  fun_prop

end LeanOCO.Chapter06.FKM
