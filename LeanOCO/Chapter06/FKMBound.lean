module

public import LeanOCO.Chapter06.FKM
public import LeanOCO.Chapter06.Sphere

/-!
# The cost of querying away from the center

Hazan, *Introduction to Online Convex Optimization*, Theorem 6.9.
The two terms are kept separate. The cost of estimating the gradient
depends on the loss bound, while the approximation cost uses Lipschitzness.
-/

@[expose] public section

namespace LeanOCO.Chapter06.FKM

open MeasureTheory Metric LeanOCO.Chapter02
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {δ η D : ℝ} {K : Set E} {x u : E} {G : ℝ≥0}
variable {proj : E → E}

private theorem distance_step (hη : 0 < η) {M : ℝ} {y z g : E}
    (hd : ‖z - u‖ ≤ ‖y - η • g - u‖) (h : ‖g‖ ≤ M) :
    ‖z - u‖ ^ 2 / (2 * η) + inner ℝ (y-u) g ≤
      ‖y - u‖ ^ 2 / (2 * η) + η / 2 * M ^ 2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [show y - η • g - u = y - u - η • g by abel,
      norm_sub_sq_real (y-u) (η • g), norm_smul, Real.norm_of_nonneg hη.le, real_inner_smul_right] at hs
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg η)
  field_simp
  linarith only [hs,hg]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (σ : Measure (sphere (0 : E) 1))
variable [IsProbabilityMeasure σ]

/-- Pointwise comparison between a queried loss and the true gradient
of its ball average. There are three δG errors and a shrinkage error. -/
theorem query_cost (hc : Convex ℝ K) (hball : closedBall (0 : E) 1 ⊆ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hx : x ∈ shrink K δ) (hu : u ∈ K) (hD : ‖u‖ ≤ D)
    {f : E → ℝ} (hf : ConvexOn ℝ K f) (hl : LipschitzWith G f)
    (v : sphere (0 : E) 1) :
    f (query δ x v) - f u ≤ inner ℝ (x - (1-δ) • u) (∇ (ballSmooth μ δ f) x)
      + (3 + D) * δ * G := by
  have hs := ballSmooth_strongOn μ hδ hl (shrink_convex hc δ) (strongConvexOn_zero.mpr hf)
    (fun _ hx _ hz => query_mem hc hball hδ hδ' hx hz)
  have hg := lowerModel_of_strong hs (ballSmooth_smooth μ hδ hl).2.2 x hx _ (shrink_mem hu δ)
  unfold LeanOptimization.SupportsAt at hg
  rw [inner_sub_right] at hg
  have hq := hl.norm_sub_le (query δ x v) x
  rw [query, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg hδ.le, Real.norm_eq_abs] at hq
  have hu' := hl.norm_sub_le ((1 - δ) • u) u
  rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg hδ.le, Real.norm_eq_abs] at hu'
  rw [real_inner_comm, inner_sub_right, query]
  rw [show u - δ • u = (1-δ) • u by rw [sub_smul, one_smul]] at hu'
  linarith only [(abs_le.mp hq).2, (abs_le.mp hu').2, hg,
    (abs_le.mp (ballSmooth_approx μ hδ hl x)).1,
    (abs_le.mp (ballSmooth_approx μ hδ hl ((1-δ) • u))).2,
    mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (G : ℝ) * δ)]

/-- A proof of Lemma 6.7 can be supplied independently of the online
argument. For one step we only need the identity at feasible centers. -/
def Estimates (δ : ℝ) (K : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ shrink K δ, HasGradientAt (ballSmooth μ δ f) (∫ v, estimate δ f x v ∂σ) x

theorem regret_bound_from (hc : Convex ℝ K) (hball : closedBall (0 : E) 1 ⊆ K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hu : u ∈ K) (hD : ‖u‖ ≤ D)
    (hp : ∀ y, IsProjection (shrink K δ) y (proj y))
    {f : ℕ → E → ℝ} (hcv : ∀ t, ConvexOn ℝ K (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hb : ∀ t, ∀ y ∈ K, |f t y| ≤ 1) (hest : ∀ t, Estimates μ σ δ K (f t))
    (t k : ℕ) (hx : x ∈ shrink K δ) :
    regret σ proj δ η f u t k x ≤ ‖x - (1 - δ) • u‖ ^ 2 / (2 * η) +
      k * (η / 2 * ((Module.finrank ℝ E : ℝ) / δ) ^ 2 + (3 + D) * δ * G) := by
  induction k generalizing t x with
  | zero =>
    rw [regret, Nat.cast_zero, zero_mul, add_zero]
    positivity
  | succ k ih =>
    let w := (1 - δ) • u
    let B := η / 2 * ((Module.finrank ℝ E : ℝ) / δ) ^ 2 + (3 + D) * δ * G
    let a := ‖x - w‖ ^ 2 / (2 * η) + (↑k + 1) * B +
      inner ℝ (x-w) (∇ (ballSmooth μ δ (f t)) x)
    let L := InnerProductSpace.toDual ℝ E (x - w)
    have hfc := fun t => (hl t).continuous
    have hg : Continuous (estimate δ (f t) x) := by
      unfold estimate query
      fun_prop
    have hi := integrable_direction σ hg
    have hj : Integrable (fun v => L (estimate δ (f t) x v)) σ :=
      integrable_direction σ (L.continuous.comp hg)
    rw [regret]
    refine le_trans (integral_mono
      (integrable_round σ (projection_continuous (shrink_convex hc δ) hp) hfc δ η u t k x)
      ((integrable_const a).sub hj) ?_) ?_
    · intro v
      have hstep : IsProjection (shrink K δ) (x - η • estimate δ (f t) x v)
          (step proj δ η (f t) x v) := hp _
      have hnext := ih (t+1) hstep.mem
      have hd := distance_step hη (hstep.norm_sub_le (shrink_convex hc δ) (shrink_mem hu δ))
        (estimate_bound hδ (f t) x v (hb t _ (query_feasible hc hball hδ hδ' hx v)))
      have hq := query_cost μ hc hball hδ hδ' hx hu hD (hcv t) (hl t) v
      change _ ≤ a - L (estimate δ (f t) x v)
      unfold a B L w
      rw [InnerProductSpace.toDual_apply_apply]
      linarith only [hnext, hd, hq]
    · simp only [Pi.sub_apply]
      rw [integral_sub (integrable_const a) hj, L.integral_comp_comm hi, integral_const,
        probReal_univ, one_smul, Nat.cast_succ]
      unfold a L
      rw [InnerProductSpace.toDual_apply_apply, (hest t x hx).gradient, add_sub_cancel_right]

/-- Horizon T and fourth root r. The proof uses the printed parameters. -/
theorem regret_fourth_root (hc : Convex ℝ K) (hball : closedBall (0 : E) 1 ⊆ K)
    {r : ℝ} {T : ℕ} (hr : 1 ≤ r) (hT : (T : ℝ) = r ^ 4)
    (hn : 0 < (Module.finrank ℝ E : ℝ)) (hd : 0 < D) (hu : u ∈ K) (hD : ‖u‖ ≤ D)
    (hp : ∀ y, IsProjection (shrink K (1/r)) y (proj y))
    {f : ℕ → E → ℝ} (hcv : ∀ t, ConvexOn ℝ K (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hb : ∀ t, ∀ y ∈ K, |f t y| ≤ 1) (hest : ∀ t, Estimates μ σ (1/r) K (f t)) :
    regret σ proj (1/r) (D / (Module.finrank ℝ E * r^3)) f u 0 T 0 ≤
      (D * Module.finrank ℝ E + (3 + D) * G) * r^3 := by
  have hr' : 0 < r := by linarith
  have hδ : 1 / r ≤ 1 := (div_le_iff₀ hr').2 (by simpa)
  have hη : 0 < D / (Module.finrank ℝ E * r^3) := by positivity
  have h := regret_bound_from μ σ hc hball (by positivity) hδ hη hu hD hp hcv hl hb hest
    0 T (zero_mem hball _)
  have hdu : ‖(0 : E) - (1 - 1/r) • u‖ ≤ D := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simp [hr'.le])).trans hD
  refine h.trans ((add_le_add (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hdu 2) (by positivity : 0 ≤ 2 * (D /
       (Module.finrank ℝ E * r^3)))) le_rfl).trans_eq ?_)
  rw [hT]
  field_simp
  ring

variable [Nontrivial E]

/-- A canonical projector for every compact feasible set in the theorem. -/
noncomputable def projector (hk : IsCompact K) (hc : Convex ℝ K)
    (hball : closedBall (0 : E) 1 ⊆ K) (δ : ℝ) : E → E :=
  projection ⟨0, zero_mem hball δ⟩ (hk.smul (1-δ)).isClosed (shrink_convex hc δ)

/-- Algorithm 23 with the uniform sphere distribution, the actual projection,
the suggested step and query radius, and no lower bound on G. -/
theorem regret_tuned (hk : IsCompact K) (hc : Convex ℝ K)
    (hball : closedBall (0 : E) 1 ⊆ K)
    {T : ℕ} (hT : 0 < T) (hd : 0 < D) (hu : u ∈ K) (hD : ‖u‖ ≤ D)
    {f : ℕ → E → ℝ} (hcv : ∀ t, ConvexOn ℝ K (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hb : ∀ t, ∀ y ∈ K, |f t y| ≤ 1) :
    regret (uniformSphere μ) (projector hk hc hball (1/(T : ℝ)^(1/4:ℝ)))
      (1/(T : ℝ)^(1/4:ℝ)) (D / (Module.finrank ℝ E * (T : ℝ)^(3/4:ℝ))) f u 0 T 0 ≤
      (D * Module.finrank ℝ E + (3 + D) * G) * (T : ℝ)^(3/4:ℝ) := by
  let r := (T : ℝ)^(1/4:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have h4 : (T : ℝ) = r^4 := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h3 : (T : ℝ)^(3/4:ℝ) = r^3 := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [h3]
  have hn : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  refine regret_fourth_root μ (uniformSphere μ) hc hball hr h4 hn hd hu hD ?_ hcv hl hb ?_
  · exact projection_spec _ _ _
  · intro t x _
    exact sphere_gradient μ (by positivity) (hl t).continuous x

/-- Assuming G ≥ 1 and D ≥ 1 recovers the coefficient printed in Theorem 6.9. -/
theorem normalized_coefficient {d D G : ℝ} (hn : 1 ≤ d) (hd : 1 ≤ D) (hg : 1 ≤ G) :
    D * d + (3 + D) * G ≤ 9 * d * D * G := by
  have hd' : 0 < D := by linarith
  have hg' : 0 < G := by linarith
  have hn' : 0 < d := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ D*d)
  have h₂ := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ D*G)
  have h₃ := mul_le_mul_of_nonneg_right hd hg'.le
  linarith only [h₁, h₂, h₃, hg']

end LeanOCO.Chapter06.FKM
