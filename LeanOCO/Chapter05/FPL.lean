module

public import LeanOCO.Chapter05.RFTL
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Follow the perturbed leader

Hazan, *Introduction to Online Convex Optimization*, §5.5, Theorem 5.8
and Corollary 5.9. A measurable linear minimization oracle fixes a common
tie rule for all rounds. Translating its input converts a one-step change
in expected loss to an integral against a difference of densities.

We use the book's L¹ convention for translation sensitivity. Centering
a scalar loss at the midpoint of its range saves a factor of two. The
dual norm can differ from the ambient Euclidean norm throughout.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory MeasureTheory.Measure Finset Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E]

/-- Probability law represented by a density relative to the reference
measure. The stability hypotheses below imply total mass one. -/
noncomputable def law (μ : Measure E) (p : E → ℝ) : Measure E :=
  μ.withDensity (fun z => ENNReal.ofReal (p z))

/-- As in §5.5, we allow an upper bound on the first moment.
The translation modulus is the integral of the absolute difference,
twice the total variation distance. -/
structure StableDensity (μ : Measure E) (p q : E → ℝ) (σ L : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ p z
  integrable : Integrable p μ
  mass : ∫ z, p z ∂μ = 1
  moment_integrable : Integrable q (law μ p)
  moment : ∫ z, q z ∂law μ p ≤ σ
  sensitivity : ∀ v, ∫ z, |p z - p (z - v)| ∂μ ≤ L * q v
  L_nonneg : 0 ≤ L

/-- Only the nonnegative homogeneity and pairing bound of the dual norm
are needed. The last condition follows from Hölder's inequality and
a primal diameter bound of D. -/
structure Geometry (K : Set E) (q : E → ℝ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  dual_nonneg : ∀ z, 0 ≤ q z
  homogeneous : ∀ a : ℝ, 0 ≤ a → ∀ z, q (a • z) = a * q z
  diameter : ∀ z, ∀ x ∈ K, ∀ y ∈ K, inner ℝ z (x - y) ≤ D * q z

/-- A fixed measurable selection suffices even for a nonconvex K. -/
structure Oracle (K : Set E) (m : E → E) : Prop where
  measurable : Measurable m
  bounded : Bornology.IsBounded K
  mem : ∀ z, m z ∈ K
  optimal : ∀ z, ∀ u ∈ K, inner ℝ z (m z) ≤ inner ℝ z u

variable {μ : Measure E} {p q : E → ℝ} {D σ L η G : ℝ}
  {K : Set E} {m : E → E} {g : ℕ → E} {u : E} {T : ℕ}

omit [InnerProductSpace ℝ E] in
theorem StableDensity.integral_eq (h : StableDensity μ p q σ L) (f : E → ℝ) :
    (∫ z, f z ∂law μ p) = ∫ z, p z * f z ∂μ := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul₀
    h.integrable.aemeasurable.ennreal_ofReal (Eventually.of_forall
      (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (h.nonneg _), smul_eq_mul]

omit [InnerProductSpace ℝ E] in
theorem StableDensity.probability (h : StableDensity μ p q σ L) :
    IsProbabilityMeasure (law μ p) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const, h.mass] using h.integral_eq (fun _ => 1)

variable [BorelSpace E]

omit [InnerProductSpace ℝ E] in
/-- Centering reduces the bound on the absolute loss from the full
width to half the width. The density need not be continuous. -/
theorem StableDensity.translate [μ.IsAddRightInvariant] (h : StableDensity μ p q σ L)
    {f : E → ℝ} (hf : Measurable f) {c B : ℝ} (hb : ∀ z, |f z - c| ≤ B)
    (v : E) :
    (∫ z, f z ∂law μ p) - (∫ z, f (z + v) ∂law μ p) ≤ B * (L * q v) := by
  have := h.probability
  have ii (w : E) : Integrable (fun z => f (z + w)) (law μ p) := by
    refine Integrable.of_bound (hf.comp (measurable_id.add_const w)).aestronglyMeasurable
      (B + |c|) (Eventually.of_forall fun z => ?_)
    change ‖f (z + w)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hb _))
  have i0 : Integrable f (law μ p) := by simpa using ii 0
  let F := fun z => f z - c
  have hm : AEStronglyMeasurable F μ := (hf.sub_const c).aestronglyMeasurable
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have he : (∫ z, f z ∂law μ p) - (∫ z, f (z + v) ∂law μ p) =
      (∫ z, F z ∂law μ p) - (∫ z, F (z + v) ∂law μ p) := by
    unfold F
    rw [integral_sub i0 (integrable_const c), integral_sub (ii v) (integrable_const c)]
    ring
  let S := fun z => p (z - v)
  have hS : Integrable S μ := by
    simpa only [S, sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right μ (-v)).integrable_comp_of_integrable h.integrable
  have hi {r : E → ℝ} (hr : Integrable r μ) : Integrable (fun z => r z * F z) μ := by
    simpa only [mul_comm] using hr.bdd_mul hm (c := B)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have shift : (∫ z, p z * F (z + v) ∂μ) = ∫ z, S z * F z ∂μ := by
    simpa only [S, add_sub_cancel_right] using (measurePreserving_add_right μ v).integral_comp
      (MeasurableEquiv.addRight v).measurableEmbedding (fun z => S z * F z)
  rw [he, h.integral_eq, h.integral_eq, shift, ← integral_sub (hi h.integrable) (hi hS)]
  calc
    _ ≤ ∫ z, B * |p z - S z| ∂μ := by
      refine integral_mono ((hi h.integrable).sub (hi hS))
        ((h.integrable.sub hS).abs.const_mul B) fun z => ?_
      change p z * F z - S z * F z ≤ B * |p z - S z|
      rw [← sub_mul, mul_comm B]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h.sensitivity v) hB

/-- Algorithm 17. Here the initial play minimizes the same signed perturbation
as all later plays. Only gradients strictly before round t enter the sum. -/
noncomputable def play (m : E → E) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) : E :=
  m (z + η • ∑ s ∈ range t, g s)

/-- Algorithm 16. The gradients in the prefix are evaluated at past means. -/
noncomputable def mean (μ : Measure E) (p : E → ℝ) (m : E → E) (g : ℕ → E)
    (η : ℝ) (t : ℕ) : E := ∫ z, play m g η t z ∂law μ p

omit [MeasurableSpace E] [BorelSpace E] in
theorem play_succ (m : E → E) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) :
    play m g η (t+1) z = play m g η t (z + η • g t) := by
  unfold play
  rw [sum_range_succ, smul_add, add_comm (η • _), add_assoc]

omit [BorelSpace E] in
theorem Oracle.run (hm : Oracle K m) (g : ℕ → E) (hη : 0 < η) (T : ℕ) (z : E) :
    IsRFTLRun K (fun x => inner ℝ z x) g (fun t => play m g η t z) η T := by
  refine ⟨hη, fun t _ => hm.mem _, ?_⟩
  intro t _ a ha
  simpa only [inner_add_left, real_inner_smul_left, sum_inner, play, rftlObjective] using
    hm.optimal (z + η • ∑ s ∈ range t, g s) a ha

omit [BorelSpace E] in
private theorem Oracle.lookahead (hm : Oracle K m) (geo : Geometry K q D)
    (g : ℕ → E) (hη : 0 < η) (T : ℕ) (hu : u ∈ K) (z : E) :
    (∑ t ∈ range T, inner ℝ (g t) (play m g η (t+1) z - u)) ≤ D * q z / η := by
  have run := hm.run g hη T z
  have h := run.be_the_leader hu
  have hd := geo.diameter z u hu _ (run.mem 0 (Nat.zero_le T))
  rw [inner_sub_right] at hd
  simp only [inner_sub_right, sum_sub_distrib]
  rw [le_div_iff₀ hη]
  linarith only [h, hd]

theorem Oracle.measurable_play (hm : Oracle K m) (g : ℕ → E) (η : ℝ) (t : ℕ) :
    Measurable (play m g η t) :=
  hm.measurable.comp (measurable_id.add_const _)

variable [FiniteDimensional ℝ E]

theorem Oracle.integrable_play (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (g : ℕ → E) (η : ℝ) (t : ℕ) : Integrable (play m g η t) (law μ p) := by
  have := h.probability
  obtain ⟨C, hC⟩ := hm.bounded.exists_norm_le
  exact Integrable.of_bound (hm.measurable_play g η t).aestronglyMeasurable C
    (Eventually.of_forall (fun _ => hC _ (hm.mem _)))

theorem Oracle.mean_mem (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (hK : Convex ℝ K) (hcl : IsClosed K) (g : ℕ → E) (η : ℝ) (t : ℕ) :
    mean μ p m g η t ∈ K := by
  have := h.probability
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hK.integral_mem hcl (Eventually.of_forall fun _ => hm.mem _)
    (hm.integrable_play h g η t)

private theorem Oracle.integrable_gap (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (g : ℕ → E) (η : ℝ) (t : ℕ) (v u : E) :
    Integrable (fun z => inner ℝ v (play m g η t z - u)) (law μ p) := by
  have := h.probability
  exact (innerSL ℝ v).integrable_comp ((hm.integrable_play h g η t).sub (integrable_const u))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Oracle.center (hm : Oracle K m) (geo : Geometry K q D) (v u : E) :
    ∃ c : ℝ, ∀ x ∈ K, |inner ℝ v (x - u) - c| ≤ D * q v / 2 := by
  refine ⟨(inner ℝ v (m v - u) + inner ℝ v (m (-v) - u)) / 2, ?_⟩
  intro x hx
  have hl := hm.optimal v x hx
  have hh := hm.optimal (-v) x hx
  have hd := geo.diameter v _ (hm.mem (-v)) _ (hm.mem v)
  rw [inner_neg_left, inner_neg_left] at hh
  rw [inner_sub_right] at hd
  simp only [inner_sub_right]
  exact abs_le.mpr ⟨by linarith only [hl, hd], by linarith only [hh, hd]⟩

variable [μ.IsAddRightInvariant]

omit [FiniteDimensional ℝ E] in
/-- The expected change in linearized loss is bounded by the range of
that loss times the total variation distance. -/
theorem Oracle.stability (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (g : ℕ → E) (t : ℕ) (u : E) :
    (∫ z, inner ℝ (g t) (play m g η t z - u) ∂law μ p) -
      (∫ z, inner ℝ (g t) (play m g η (t+1) z - u) ∂law μ p) ≤
      η * L * D * q (g t) ^ 2 / 2 := by
  obtain ⟨c, hc⟩ := hm.center geo (g t) u
  have hf : Measurable (fun z => inner ℝ (g t) (play m g η t z - u)) :=
    (innerSL ℝ (g t)).continuous.measurable.comp ((hm.measurable_play g η t).sub_const u)
  have he := h.translate hf (fun z => hc _ (hm.mem _)) (η • g t)
  simp only [play_succ, geo.homogeneous η hη.le] at he ⊢
  exact he.trans_eq (by ring)

/-- Corollary 5.9 for linear losses fixed independently of the single
perturbation. The refined bound charges the observed squared dual norms.
No convexity is required for a sampled play. -/
theorem Oracle.sampled_regret (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (g : ℕ → E) (T : ℕ) (hu : u ∈ K) :
    (∫ z, ∑ t ∈ range T, inner ℝ (g t) (play m g η t z - u) ∂law μ p) ≤
      η * L * D * (∑ t ∈ range T, q (g t) ^ 2) / 2 + σ * D / η := by
  let A (t : ℕ) (z : E) := inner ℝ (g t) (play m g η t z - u)
  let B (t : ℕ) (z : E) := inner ℝ (g t) (play m g η (t+1) z - u)
  have ia (t : ℕ) (_ : t ∈ range T) : Integrable (A t) (law μ p) :=
    hm.integrable_gap h g η t (g t) u
  have ib (t : ℕ) (_ : t ∈ range T) : Integrable (B t) (law μ p) :=
    hm.integrable_gap h g η (t+1) (g t) u
  have hsum : (∑ t ∈ range T, ∫ z, B t z ∂law μ p) ≤ σ * D / η := by
    rw [← integral_finsetSum _ ib]
    refine (integral_mono (integrable_finsetSum _ ib)
      ((h.moment_integrable.const_mul D).div_const η) (hm.lookahead geo g hη T hu)).trans ?_
    rw [integral_div, integral_const_mul, mul_comm σ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.moment geo.nonneg) hη.le
  have hd : (∑ t ∈ range T, ((∫ z, A t z ∂law μ p) - ∫ z, B t z ∂law μ p)) ≤
      ∑ t ∈ range T, η * L * D * q (g t) ^ 2 / 2 :=
    sum_le_sum fun t _ => hm.stability h geo hη g t u
  rw [sum_sub_distrib, ← sum_div, ← mul_sum] at hd
  rw [integral_finsetSum _ ia]
  exact (sub_le_iff_le_add.mp hd).trans (add_le_add le_rfl hsum)

omit [μ.IsAddRightInvariant] in
/-- Each expected linearized gap equals the gap at the barycenter. This
identity needs only linearity, even when a single perturbation is reused. -/
theorem Oracle.integral_gap (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (g : ℕ → E) (η : ℝ) (t : ℕ) (u : E) :
    (∫ z, inner ℝ (g t) (play m g η t z - u) ∂law μ p) =
      inner ℝ (g t) (mean μ p m g η t - u) := by
  have := h.probability
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi := hm.integrable_play h g η t
  have he := (innerSL ℝ (g t)).integral_comp_comm (hi.sub (integrable_const u))
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi (integrable_const u), integral_const] at he
  simpa only [probReal_univ, one_smul, innerSL_apply_apply, mean] using he

/-- Algorithm 16 with a supporting hyperplane at each actual mean.
In particular the losses may be convex and nonsmooth. -/
theorem Oracle.mean_regret (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (hu : u ∈ K)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T,
      f t (mean μ p m g η t) + inner ℝ (g t) (u - mean μ p m g η t) ≤ f t u) :
    ∑ t ∈ range T, (f t (mean μ p m g η t) - f t u) ≤
      η * L * D * (∑ t ∈ range T, q (g t) ^ 2) / 2 + σ * D / η := by
  refine le_trans ?_ (hm.sampled_regret h geo hη g T hu)
  rw [integral_finsetSum _ (fun t _ => hm.integrable_gap h g η t (g t) u)]
  refine sum_le_sum (fun t ht => ?_)
  rw [hm.integral_gap h, inner_sub_right]
  have hs := hsub t (mem_range.mp ht)
  rw [inner_sub_right] at hs
  linarith only [hs]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddRightInvariant] in
theorem sum_sq_bound (geo : Geometry K q D) (hg : ∀ t < T, q (g t) ≤ G) :
    (∑ t ∈ range T, q (g t) ^ 2) ≤ G ^ 2 * T := by
  calc
    _ ≤ ∑ _t ∈ range T, G ^ 2 := sum_le_sum fun t ht =>
      pow_le_pow_left₀ (geo.dual_nonneg _) (hg t (mem_range.mp ht)) 2
    _ = _ := by simp [mul_comm]

/-- Theorem 5.8 with half the stability term using the L¹ definition
of L. Increasing that term by a factor of two gives the displayed bound. -/
theorem Oracle.regret_le (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (hu : u ∈ K) (hg : ∀ t < T, q (g t) ≤ G)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T,
      f t (mean μ p m g η t) + inner ℝ (g t) (u - mean μ p m g η t) ≤ f t u) :
    ∑ t ∈ range T, (f t (mean μ p m g η t) - f t u) ≤
      η * L * D * G ^ 2 * T / 2 + σ * D / η := by
  refine (hm.mean_regret h geo hη hu hsub).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc (η * L * D)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_sq_bound geo hg)
    (mul_nonneg (mul_nonneg hη.le h.L_nonneg) geo.nonneg)) (by norm_num)

/-- A positive learning rate minimizing the two-term upper bound. -/
noncomputable def tuned (σ L G : ℝ) (T : ℕ) : ℝ := 2 * σ / (G * √(2 * L * σ * T))

/-- The optimized rate scales with the square root of the translation
modulus. No lower bound on L other than positivity is needed. -/
theorem Oracle.regret_le_tuned (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hσ : 0 < σ) (hL : 0 < L) (hG : 0 < G) (hT : 0 < T)
    (hu : u ∈ K) (hg : ∀ t < T, q (g t) ≤ G)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T,
      f t (mean μ p m g (tuned σ L G T) t) +
        inner ℝ (g t) (u - mean μ p m g (tuned σ L G T) t) ≤ f t u) :
    ∑ t ∈ range T, (f t (mean μ p m g (tuned σ L G T) t) - f t u) ≤
      D * G * √(2 * L * σ * T) := by
  have hη : 0 < tuned σ L G T := by unfold tuned; positivity
  refine (hm.regret_le h geo hη hu hg hsub).trans_eq ?_
  unfold tuned
  have hp : 0 < √(2 * L * σ * T) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

end LeanOCO.Chapter05.FPL
