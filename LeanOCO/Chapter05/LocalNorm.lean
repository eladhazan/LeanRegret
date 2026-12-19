module

public import LeanOCO.Chapter05.Equivalence
public import LeanOCO.Chapter05.MirrorDescent
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The intermediate Hessian in §5.1

Taylor's theorem on the chord between two plays identifies the Bregman
divergence with half the squared length in an intermediate Hessian.
This connects the calculus assumptions to the local geometry in Theorem 5.2.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Filter Topology Finset

/-- Order-two Taylor formula on the unit interval, by Rolle's theorem. -/
private theorem chord_remainder {f g h : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (h t) t) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, f 1 - f 0 - g 0 = h c / 2 := by
  let r := f 1 - f 0 - g 0
  let F : ℝ → ℝ := fun t => f 1 - f t - (1 - t) * g t - r * (1 - t) ^ 2
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt F ((1 - t) * (2 * r - h t)) t := by
    have hu := (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hh := (((hf t ht).const_sub (f 1)).sub (hu.mul (hg t ht))).sub
      ((hu.pow 2).const_mul r)
    convert hh using 1
    ring
  have hc : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have he : F 0 = F 1 := by simp [F, r]
  obtain ⟨c, hmem, hz⟩ := exists_hasDerivAt_eq_zero (f' := fun t => (1 - t) * (2 * r - h t))
    zero_lt_one hc he (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hmem.2).ne'
  exact ⟨c, hmem, show r = h c / 2 by linarith only [hz']⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {R : E → ℝ} {dR : E → E} {H : E → E →L[ℝ] E}

private theorem chord_grad {x v : E} {t : ℝ}
    (hg : HasGradientAt R (dR (x + t • v)) (x + t • v)) :
    HasDerivAt (fun a : ℝ => R (x + a • v)) (inner ℝ (dR (x + t • v)) v) t := by
  have hl : HasDerivAt (fun a : ℝ => x + a • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt t hl

/-- The order of the endpoints is significant. The base point of this
Taylor expansion is y and the displacement is x − y. -/
theorem bregman_intermediate (hK : Convex ℝ K)
    (hg : ∀ w ∈ K, HasGradientAt R (dR w) w)
    (hh : ∀ w ∈ K, HasFDerivAt dR (H w) w) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, y + c • (x - y) ∈ K ∧
      bregman R dR x y = inner ℝ (H (y + c • (x - y)) (x - y)) (x - y) / 2 := by
  let v := x - y
  let z : ℝ → E := fun t => y + t • v
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z t ∈ K := by
    rw [show z t = (1 - t) • y + t • x by
      unfold z v
      rw [sub_smul, one_smul, smul_sub]
      abel]
    exact hK hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hline (t : ℝ) : HasDerivAt z v t := by
    simpa [z] using ((hasDerivAt_id t).smul_const v).const_add y
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun a => inner ℝ (dR (z a)) v) (inner ℝ (H (z t) v) v) t := by
    have hc := (hh _ (hz t ht)).comp_hasDerivAt t (hline t)
    simpa [Function.comp_def] using hc.inner ℝ (hasDerivAt_const t v)
  obtain ⟨c, hc, he⟩ := chord_remainder (f := fun t => R (z t))
    (g := fun t => inner ℝ (dR (z t)) v) (h := fun t => inner ℝ (H (z t) v) v)
    (fun t ht => chord_grad (x := y) (v := v) (hg _ (hz t ht))) hder
  refine ⟨c, hc, hz c (Set.Ioo_subset_Icc_self hc), ?_⟩
  simpa [z, v, bregman] using he

/-- A positive definite self-adjoint operator with a supplied inverse.
Only a right inverse is used, so its linearity is unnecessary. -/
structure IsHessianMetric (A : E →L[ℝ] E) (B : E → E) : Prop where
  symm : ∀ v w, inner ℝ (A v) w = inner ℝ (A w) v
  pos : ∀ v, v ≠ 0 → 0 < inner ℝ (A v) v
  right_inv : ∀ v, A (B v) = v

noncomputable def hessianNorm (A : E →L[ℝ] E) (w : E) := Real.sqrt (inner ℝ (A w) w)

noncomputable def inverseNorm (B : E → E) (v : E) := Real.sqrt (inner ℝ v (B v))

variable {A : E →L[ℝ] E} {B : E → E}

omit [CompleteSpace E] in
theorem IsHessianMetric.nonneg (hm : IsHessianMetric A B) (w : E) :
    0 ≤ inner ℝ (A w) w := by
  by_cases hw : w = 0
  · simp [hw]
  exact (hm.pos w hw).le

omit [CompleteSpace E] in
/-- The generalized Cauchy–Schwarz inequality for the local norm and
the dual norm in §5.1. -/
theorem IsHessianMetric.pairing (hm : IsHessianMetric A B) (v w : E) :
    inner ℝ v w ≤ inverseNorm B v * hessianNorm A w := by
  by_cases hw : w = 0
  · simp [hw, hessianNorm]
  have hq : 0 ≤ inner ℝ v (B v) := by
    simpa only [hm.right_inv] using hm.nonneg (B v)
  unfold inverseNorm hessianNorm
  rw [← Real.sqrt_mul hq]
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ (hm.pos w hw)
  have he : inner ℝ (A w) (B v) = inner ℝ v w := by rw [hm.symm, hm.right_inv]
  have h := hm.nonneg (inner ℝ (A w) w • B v - inner ℝ v w • w)
  simp only [map_sub, map_smul, hm.right_inv, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, he] at h
  linarith only [h]

variable {x : ℕ → E} {T : ℕ} {p q : ℕ → E → ℝ}

/-- The one-sided derivative in the leader proof agrees with the Bregman
formulation when the regularizer has a gradient at the next play. -/
theorem localGeometry_iff
    (hg : ∀ t < T, HasGradientAt R (dR (x (t + 1))) (x (t + 1))) :
    LocalGeometry R x p q T ↔
      (∀ t < T, bregman R dR (x t) (x (t + 1)) = p t (x t - x (t + 1)) ^ 2 / 2) ∧
      (∀ t < T, ∀ v w, inner ℝ v w ≤ q t v * p t w) := by
  have hlim (t : ℕ) (ht : t < T) :
      Tendsto (fun a : ℝ => (R (x (t+1) + a • (x t - x (t+1))) - R (x (t+1))) / a)
        (𝓝[>] 0) (𝓝 (inner ℝ (dR (x (t+1))) (x t - x (t+1)))) := by
    have hh := chord_grad (x := x (t+1)) (v := x t - x (t+1)) (t := 0)
      (R := R) (dR := dR) (by simpa using hg t ht)
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hh.tendsto_slope_zero_right
  constructor
  · intro hm
    refine ⟨fun t ht => ?_, hm.pairing⟩
    unfold bregman
    linarith only [tendsto_nhds_unique (hlim t ht) (hm.directional t ht)]
  · rintro ⟨hb, hp⟩
    refine ⟨fun t ht => ?_, hp⟩
    rw [← hb t ht, bregman, sub_sub_cancel]
    exact hlim t ht

/-- Existence of the local norms used by Theorem 5.2. Each evaluation
point lies strictly between the two times along their closed chord,
allowing coincident plays. -/
theorem exists_localGeometry (hK : Convex ℝ K) (hx : ∀ t ≤ T, x t ∈ K)
    (hg : ∀ w ∈ K, HasGradientAt R (dR w) w)
    (hh : ∀ w ∈ K, HasFDerivAt dR (H w) w) {invH : E → E → E}
    (hm : ∀ w ∈ K, IsHessianMetric (H w) (invH w)) :
    ∃ z : ℕ → E, (∀ t < T, z t ∈ K ∧ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      z t = x (t+1) + c • (x t - x (t+1))) ∧
      LocalGeometry R x (fun t => hessianNorm (H (z t))) (fun t => inverseNorm (invH (z t))) T := by
  have hex : ∀ t, ∃ z : E, t < T → (z ∈ K ∧ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      z = x (t+1) + c • (x t - x (t+1))) ∧
      bregman R dR (x t) (x (t+1)) = hessianNorm (H z) (x t - x (t+1)) ^ 2 / 2 := by
    intro t
    by_cases ht : t < T
    · obtain ⟨c, hc, hz, he⟩ := bregman_intermediate hK hg hh (hx t ht.le) (hx (t+1) ht)
      refine ⟨_, fun _ => ⟨⟨hz, c, hc, rfl⟩, ?_⟩⟩
      rw [hessianNorm, Real.sq_sqrt ((hm _ hz).nonneg _)]
      exact he
    · exact ⟨0, fun h => (ht h).elim⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hex
  refine ⟨z, fun t ht => (hz t ht).1, ?_⟩
  apply (localGeometry_iff (dR := dR) (fun t ht => hg _ (hx (t+1) ht))).mpr
  exact ⟨fun t ht => (hz t ht).2, fun t ht => (hm _ (hz t ht).1.1).pairing⟩

variable {g y : ℕ → E} {η : ℝ} {u : E} {f : ℕ → E → ℝ} {invH : E → E → E}

/-- Theorem 5.2 in Hessian notation. The intermediate points are obtained
from the actual trajectory. No local geometry certificate is required. -/
theorem IsRFTLRun.regret_le_hessian (run : IsRFTLRun K R g x η T)
    (hK : Convex ℝ K) (hg : ∀ w ∈ K, HasGradientAt R (dR w) w)
    (hh : ∀ w ∈ K, HasFDerivAt dR (H w) w)
    (hm : ∀ w ∈ K, IsHessianMetric (H w) (invH w))
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∃ z : ℕ → E, (∀ t < T, z t ∈ K ∧ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      z t = x (t+1) + c • (x t - x (t+1))) ∧
      (∀ t < T, bregman R dR (x t) (x (t+1)) =
        hessianNorm (H (z t)) (x t - x (t+1)) ^ 2 / 2) ∧
      ∑ t ∈ range T, (f t (x t) - f t u) ≤
        2 * η * (∑ t ∈ range T, inverseNorm (invH (z t)) (g t) ^ 2) + (R u - R (x 0)) / η := by
  obtain ⟨z, hz, geom⟩ := exists_localGeometry hK run.mem hg hh hm
  have hb := ((localGeometry_iff (dR := dR) (fun t ht => hg _ (run.mem (t+1) ht))).mp geom).1
  exact ⟨z, hz, hb, run.regret_le hK geom hu hsub⟩

/-- Agile mirror descent using the very same §5.1 Hessian convention
as regularized follow the leader. This is the reversed divergence estimate. -/
theorem IsAgileOMDRun.regret_le_hessian (run : IsAgileOMDRun K R dR η T x y g)
    (hη : 0 < η) (hK : Convex ℝ K) (hg : ∀ w ∈ K, HasGradientAt R (dR w) w)
    (hh : ∀ w ∈ K, HasFDerivAt dR (H w) w)
    (hm : ∀ w ∈ K, IsHessianMetric (H w) (invH w))
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∃ z : ℕ → E, (∀ t < T, z t ∈ K ∧ ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      z t = x (t+1) + c • (x t - x (t+1))) ∧
      (∀ t < T, bregman R dR (x t) (x (t+1)) =
        hessianNorm (H (z t)) (x t - x (t+1)) ^ 2 / 2) ∧
      ∑ t ∈ range T, (f t (x t) - f t u) ≤
        (R u - R (x 0)) / η + 2 * η * ∑ t ∈ range T, inverseNorm (invH (z t)) (g t) ^ 2 := by
  obtain ⟨z, hz, geom⟩ := exists_localGeometry hK run.mem hg hh hm
  have hb := ((localGeometry_iff (dR := dR) (fun t ht => hg _ (run.mem (t+1) ht))).mp geom).1
  have hc : ContinuousOn dR K := fun w hw => (hh _ hw).continuousAt.continuousWithinAt
  exact ⟨z, hz, hb, run.regret_le_reverse hη hK hc hs hu hsub
    (d := fun t => hessianNorm (H (z t)) (x t - x (t+1)))
    (fun t ht => geom.pairing t ht _ _) (fun t ht => (hb t ht).ge)⟩

end LeanOCO.Chapter05
