module

public import LeanOCO.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smoothness from a mixed difference estimate

A calculus step for the smoothing argument in §2.4.2 of Hazan,
*Introduction to Online Convex Optimization*. A uniform bound on mixed
increments gives a Lipschitz derivative with the same constant. This
argument applies to any real normed space. It constructs the derivative
from dyadic difference quotients, without assuming convexity.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {L : ℝ}

private noncomputable def dyad (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

private noncomputable def diffQuot (f : E → ℝ) (x h : E) (n : ℕ) : ℝ :=
  (f (x + dyad n • h) - f x) / dyad n

private theorem diffQuot_lipschitz
    (hm : ∀ x y h, |(f (x+h) - f x) - (f (y+h) - f y)| ≤ L * ‖x - y‖ * ‖h‖)
    (x y h : E) (n : ℕ) :
    |diffQuot f x h n - diffQuot f y h n| ≤ L * ‖x - y‖ * ‖h‖ := by
  have hp := dyad_pos n
  unfold diffQuot
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact (hm x y (dyad n • h)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hp.le]; ring)

/-- Comparing the two half-steps gives geometric convergence with the
factor 1/4 needed for the final 1/2 in the Taylor remainder. -/
private theorem diffQuot_step
    (hm : ∀ x y h, |(f (x+h) - f x) - (f (y+h) - f y)| ≤ L * ‖x - y‖ * ‖h‖)
    (x h : E) (n : ℕ) :
    dist (diffQuot f x h n) (diffQuot f x h (n+1)) ≤
      L / 4 * ‖h‖ ^ 2 * (1 / 2 : ℝ) ^ n := by
  have he : dyad n = dyad (n+1) + dyad (n+1) := by
    unfold dyad
    rw [pow_succ]
    ring
  have hsplit : diffQuot f x h n - diffQuot f x h (n+1) =
      (diffQuot f (x + dyad (n+1) • h) h (n+1) - diffQuot f x h (n+1)) / 2 := by
    unfold diffQuot
    rw [he, add_smul, ← add_assoc]
    have hp := dyad_pos (n+1)
    field_simp
    ring
  rw [Real.dist_eq, hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := diffQuot_lipschitz hm (x + dyad (n+1) • h) x h (n+1)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (dyad_pos (n+1)).le] at hh
  refine (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold dyad
  rw [pow_succ]
  ring

private theorem diffQuot_add
    (hm : ∀ x y h, |(f (x+h) - f x) - (f (y+h) - f y)| ≤ L * ‖x - y‖ * ‖h‖)
    (x h k : E) (n : ℕ) :
    |diffQuot f x (h + k) n - diffQuot f x h n - diffQuot f x k n| ≤
      L * ‖h‖ * ‖k‖ * dyad n := by
  have he : diffQuot f x (h + k) n - diffQuot f x h n = diffQuot f (x + dyad n • h) k n := by
    unfold diffQuot
    rw [smul_add, ← add_assoc, ← sub_div, sub_sub_sub_cancel_right]
  rw [he]
  have hh := diffQuot_lipschitz hm (x + dyad n • h) x k n
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (dyad_pos n).le] at hh
  exact hh.trans_eq (by ring)

/-- A limit exists for every direction. Its approximation error controls
the full Fréchet remainder uniformly in the direction. -/
private theorem diffQuot_limit
    (hm : ∀ x y h, |(f (x+h) - f x) - (f (y+h) - f y)| ≤ L * ‖x - y‖ * ‖h‖)
    (x h : E) :
    ∃ a : ℝ, Tendsto (diffQuot f x h) atTop (𝓝 a) ∧
      |f (x+h) - f x - a| ≤ L / 2 * ‖h‖ ^ 2 := by
  have hs := diffQuot_step hm x h
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ one_half_lt_one hs)
  refine ⟨a, ha, ?_⟩
  have hb := dist_le_of_le_geometric_of_tendsto₀ _ _ one_half_lt_one hs ha
  rw [Real.dist_eq, show diffQuot f x h 0 = f (x+h) - f x by simp [diffQuot, dyad]] at hb
  exact hb.trans_eq (by ring)

/-- Additivity follows because the error in separating the increments h
and k vanishes at the dyadic scale. Continuity of f then upgrades this
additive map to a continuous real-linear map. -/
private theorem diffQuot_linear (hc : Continuous f)
    (hm : ∀ x y h, |(f (x+h) - f x) - (f (y+h) - f y)| ≤ L * ‖x - y‖ * ‖h‖)
    (x : E) :
    ∃ A : E →L[ℝ] ℝ, (∀ h, Tendsto (diffQuot f x h) atTop (𝓝 (A h))) ∧
      ∀ h, |f (x+h) - f x - A h| ≤ L / 2 * ‖h‖ ^ 2 := by
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (diffQuot_limit hm x)
  have hadd (h k : E) : a (h + k) = a h + a k := by
    have hlim := (((ha (h+k)).1.sub (ha h).1).sub (ha k).1).abs
    have hs : Tendsto dyad atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) one_half_lt_one
    have hle := le_of_tendsto_of_tendsto' hlim (hs.const_mul (L * ‖h‖ * ‖k‖))
      (diffQuot_add hm x h k)
    rw [mul_zero, abs_nonpos_iff] at hle
    linarith only [hle]
  have hz : a 0 = 0 := by simpa using (hadd 0 0).symm
  let A : E →+ ℝ := { toFun := a, map_zero' := hz, map_add' := hadd }
  have hres : Tendsto (fun h => f (x+h) - f x - a h) (𝓝 0) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero (fun _ => abs_nonneg _) (fun h => (ha h).2)
    have hnorm : Tendsto (fun h : E => ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : E))
    simpa using (hnorm.pow 2).const_mul (L / 2)
  have hinc : Tendsto (fun h => f (x+h) - f x) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun h => f (x+h) - f x) :=
      (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    simpa using hh.tendsto 0
  have hcA : ContinuousAt A 0 := by
    change Tendsto a (𝓝 0) (𝓝 (a 0))
    rw [hz]
    simpa only [sub_sub_cancel, sub_zero] using hinc.sub hres
  exact ⟨A.toRealLinearMap (continuous_of_continuousAt_zero A hcA),
    fun h => (ha h).1, fun h => (ha h).2⟩

/-- A quadratic remainder yields differentiability with the stated map. -/
private theorem quadratic_hasFDerivAt {x : E} {A : E →L[ℝ] ℝ}
    (hrem : ∀ h, |f (x + h) - f x - A h| ≤ L / 2 * ‖h‖ ^ 2) :
    HasFDerivAt f A x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun h : E => L / 2 * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E)).const_mul (L / 2)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with h hh
  rw [Real.norm_eq_abs]
  exact (hrem h).trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

/-- The uniform mixed increment bound implies differentiability, an
L-Lipschitz derivative and the Taylor inequality with constant L/2. -/
theorem mixed_difference_smooth (hc : Continuous f) (hL : 0 ≤ L)
    (hm : ∀ x y h, |(f (x+h) - f x) - (f (y+h) - f y)| ≤ L * ‖x - y‖ * ‖h‖) :
    Differentiable ℝ f ∧ (∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖) ∧
    ∀ x h, |f (x+h) - f x - fderiv ℝ f x h| ≤ L / 2 * ‖h‖ ^ 2 := by
  obtain ⟨A, hA⟩ := Classical.axiomOfChoice (diffQuot_linear hc hm)
  have hd (x : E) : HasFDerivAt f (A x) x := quadratic_hasFDerivAt (hA x).2
  refine ⟨fun x => (hd x).differentiableAt, ?_, ?_⟩
  · intro x y
    rw [(hd x).fderiv, (hd y).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    rw [sub_apply, Real.norm_eq_abs]
    exact le_of_tendsto' (((hA x).1 h).sub ((hA y).1 h)).abs (diffQuot_lipschitz hm x y h)
  · intro x h
    rw [(hd x).fderiv]
    exact (hA x).2 h

end LeanOCO.Chapter02
