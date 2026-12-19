module

public import LeanOptML.NewtonLocal
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# From a diagonal third derivative to the mixed bound

On two unit spheres maximize |T(x,y,y)| and, among maximizing pairs,
maximize ‖x+y‖. Polarizing the last two slots replaces the pair by
(y, (x+y)/‖x+y‖), so maximality forces x = y or x = -y.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessian is represented in local orthonormal coordinates.
T is the third derivative in those coordinates. Only cyclic symmetry
is needed. No mixed third derivative bound is imposed. -/
structure ThirdDerivative (K : Set E) (H : E → E → ℝ) where
  S : E → E ≃ₗ[ℝ] E
  T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  metric : ∀ x ∈ K, ∀ w, H x w = ‖S x w‖
  cyclic : ∀ x ∈ K, ∀ a b c, T x a b c = T x b c a
  along : ∀ x w v : E, ∀ t : ℝ, x + t • w ∈ K →
    let z := x + t • w
    HasDerivAt (fun s : ℝ => H (x + s • w) v ^ 2)
      (T z (S z w) (S z v) (S z v)) t

private theorem unit_scale {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

variable {T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}

private theorem from_unit {M : ℝ}
    (hu : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → |T a b b| ≤ M) (x y : E) :
    |T x y y| ≤ M * ‖x‖ * ‖y‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have h := hu _ _ (unit_scale hx) (unit_scale hy)
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hx'), abs_of_pos (inv_pos.mpr hy')] at h
  field_simp at h
  linarith only [h]

private theorem split_cubic (cyclic : ∀ a b c, T a b c = T b c a) (x y : E) :
    4 * |T x y y| ≤ |T y (x+y) (x+y)| + |T y (x-y) (x-y)| := by
  have he : T y (x+y) (x+y) - T y (x-y) (x-y) = 4 * T x y y := by
    simp only [map_add, map_sub, add_apply, sub_apply]
    linarith only [cyclic y x y, cyclic y y x]
  have h := abs_sub (T y (x+y) (x+y)) (T y (x-y) (x-y))
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  exact h

private theorem closer {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) (hs : x + y ≠ 0) :
    ‖x + y‖ < ‖y + ‖x+y‖⁻¹ • (x+y)‖ := by
  have hs' := norm_pos_iff.mpr hs
  have hu := unit_scale hs
  have hp := norm_add_sq_real x y
  have hm := norm_sub_sq_real x y
  rw [hx, hy] at hp hm
  have hlt : ‖x + y‖ < 2 := by
    nlinarith only [hp, hm, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)), hs']
  have hi : inner ℝ y (‖x+y‖⁻¹ • (x+y)) = ‖x+y‖ / 2 := by
    rw [real_inner_smul_right, inner_add_right, real_inner_comm x y,
      real_inner_self_eq_norm_sq, hy]
    field_simp
    linarith only [hp]
  have hn := norm_add_sq_real y (‖x+y‖⁻¹ • (x+y))
  rw [hy, hu, hi] at hn
  nlinarith only [hn, mul_pos (sub_pos.mpr hlt) (show 0 < ‖x+y‖ + 1 by positivity),
    hs', norm_nonneg (y + ‖x+y‖⁻¹ • (x+y))]

variable [ProperSpace E]

/-- Sharp polarization for a symmetric real cubic on a finite-dimensional
inner product space. The mixed and diagonal estimates have the same constant. -/
theorem cubic_polarization (cyclic : ∀ a b c, T a b c = T b c a)
    (diag : ∀ z, |T z z z| ≤ 2 * ‖z‖ ^ 3) (a b : E) :
    |T a b b| ≤ 2 * ‖a‖ * ‖b‖ ^ 2 := by
  apply from_unit
  intro i j hi hj
  let S : Set E := {z | ‖z‖ = 1}
  have hs : IsCompact S := by
    simpa [S, Metric.sphere] using isCompact_sphere (0 : E) 1
  let F (z : E × E) := |T z.1 z.2 z.2|
  have hf : Continuous F := by
    unfold F
    fun_prop
  obtain ⟨p, hp, hmax⟩ := (hs.prod hs).exists_isMaxOn
    (show (S ×ˢ S).Nonempty from ⟨(i,j),hi,hj⟩) hf.continuousOn
  let M := F p
  have hbound (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |T x y y| ≤ M :=
    hmax (show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)
  let C := (S ×ˢ S) ∩ {z | F z = M}
  have hC : IsCompact C := (hs.prod hs).inter_right (isClosed_eq hf continuous_const)
  have hc : Continuous (fun z : E × E => ‖z.1 + z.2‖) :=
    (continuous_fst.add continuous_snd).norm
  obtain ⟨⟨x,y⟩, hxy, best⟩ := hC.exists_isMaxOn ⟨p,hp,rfl⟩ hc.continuousOn
  have hx : ‖x‖ = 1 := hxy.1.1
  have hy : ‖y‖ = 1 := hxy.1.2
  have hm : |T x y y| = M := hxy.2
  refine (hbound i j hi hj).trans ?_
  by_cases he : x = y
  · rw [← hm, he]
    simpa [hy] using diag y
  by_cases hz : x + y = 0
  · have hn : x = -y := eq_neg_of_add_eq_zero_left hz
    rw [← hm, hn]
    simpa [hy] using diag y
  let z := ‖x+y‖⁻¹ • (x+y)
  have hu : ‖z‖ = 1 := unit_scale hz
  have hsum : ‖x+y‖ ^ 2 + ‖x-y‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hx, hy]
    ring
  have hd := from_unit hbound y (x-y)
  rw [hy, mul_one] at hd
  have hsplit := split_cubic cyclic x y
  rw [hm] at hsplit
  have hscale : |T y (x+y) (x+y)| = |T y z z| * ‖x+y‖ ^ 2 := by
    have hp' := norm_pos_iff.mpr hz
    unfold z
    simp only [map_smul, smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hp')]
    field_simp
  have heq : |T y z z| = M := by
    apply le_antisymm (hbound _ _ hy hu)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
    linarith only [hscale, hsplit, hd, congrArg (fun r : ℝ => M * r) hsum]
  have hmem : (y,z) ∈ C := ⟨⟨hy,hu⟩,heq⟩
  exact ((not_lt.mpr (show ‖y + z‖ ≤ ‖x + y‖ from best hmem))
    (closer hx hy he hz)).elim

variable {K : Set E} {f : E → ℝ} {g : E → E} {H : E → E → ℝ} {l : E → ℝ}
    {x w u : E}

theorem mixed_of_diagonal (sc : IsSelfConcordant K H) (D : ThirdDerivative K H) :
    MixedBound K H := by
  intro x w v t hx
  let z := x + t • w
  have hz : z ∈ K := hx
  have diag (y : E) : |D.T z y y y| ≤ 2 * ‖y‖ ^ 3 := by
    obtain ⟨a, rfl⟩ := (D.S z).surjective y
    have h0 : z + (0 : ℝ) • a ∈ K := by simpa using hz
    obtain ⟨c, hc, hb⟩ := sc z a 0 h0
    have hd := D.along z a a 0 h0
    have he := hc.unique hd
    simp only [zero_smul, add_zero, D.metric z hz] at he hb
    rw [← he]
    exact hb
  refine ⟨_, D.along x w v t hx, ?_⟩
  change |D.T z (D.S z w) (D.S z v) (D.S z v)| ≤ 2 * H z w * H z v ^ 2
  rw [D.metric z hz, D.metric z hz]
  exact cubic_polarization (D.cyclic z hz) diag _ _

/-- Lemma 10.3 starting with the diagonal third-derivative hypothesis.
The derivative tensor is expressed in local orthonormal coordinates. -/
theorem hessian_comparison_of_diagonal (m : NewtonModel K f g H l u)
    (D : ThirdDerivative K H) (hx : x ∈ K) (hw : H x w < 1) (v : E) :
    (1 - H x w) ^ 2 * H x v ^ 2 ≤ H (x + w) v ^ 2 ∧
    H (x + w) v ^ 2 ≤ H x v ^ 2 / (1 - H x w) ^ 2 :=
  hessian_comparison m (mixed_of_diagonal m.third D) hx hw v

end LeanOptML.Chapter10
