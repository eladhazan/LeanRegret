module

public import LeanOptimization.OnlineControl.Stabilization

/-!
# A single stabilizing policy and a closed feasibility test

Theorem 4.1 asks for one policy for every initial condition. The open-loop
necessity proof in Stabilization applies to the trajectories of that policy.
For Theorem 4.3, scaling both unknowns removes the strict matrix inequality.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Stabilization

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]

/-- State trajectory driven by a possibly nonlinear and time-dependent policy. -/
def closedLoop (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] E) (π : ℕ → E → F) (s : E) : ℕ → E
  | 0 => s
  | t+1 => A (closedLoop A B π s t) + B (π t (closedLoop A B π s t))

def PolicyStabilizable (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] E) : Prop :=
  ∃ π : ℕ → E → F, ∀ s, Tendsto (closedLoop A B π s) atTop (𝓝 0)

variable [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] E}

/-- Theorem 4.1. The stabilizing policy can be chosen stationary and linear. -/
theorem policy_stabilizable_iff :
    PolicyStabilizable A B ↔ ∃ K : E →ₗ[ℝ] F, rho (A + B.comp K) < 1 := by
  constructor
  · rintro ⟨π, hπ⟩
    apply stabilizable_iff.mp
    intro s
    exact ⟨closedLoop A B π s, fun t => π t (closedLoop A B π s t), rfl,
      fun _ => rfl, hπ s⟩
  · rintro ⟨K, hK⟩
    refine ⟨fun _ => K, fun s => ?_⟩
    have eq : closedLoop A B (fun _ => K) s = fun n : ℕ => ((A + B.comp K)^n) s := by
      funext n
      induction n with
      | zero => simp [closedLoop]
      | succ n ih => rw [closedLoop, ih, pow_succ', Module.End.mul_apply]; rfl
    rw [eq]
    exact (rho_lt_one_iff _).mp hK s

/-- Domination by the identity is homogeneous. The ratio is bounded on
the unit sphere because the strict certificate is positive there. -/
theorem Certificate.normalize {P : E →ₗ[ℝ] E} {L : E →ₗ[ℝ] F} (h : Certificate A B P L) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ a b : E, ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤
      ⟪a, (c • P) a⟫ + 2 * ⟪b, A ((c • P) a) + B ((c • L) a)⟫ + ⟪b, (c • P) b⟫ := by
  let q (z : E × E) := ⟪z.1, P z.1⟫ + 2 * ⟪z.2, A (P z.1) + B (L z.1)⟫ + ⟪z.2, P z.2⟫
  let v (z : E × E) := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  let H := Metric.sphere (0 : E × E) 1
  have pos (z : E × E) (hz : z ∈ H) : 0 < q z := by
    apply h.block
    by_contra! he
    have h0 : z = 0 := Prod.ext he.1 he.2
    simp [H, h0] at hz
  have cont : Continuous q :=
    ((continuous_fst.inner (P.continuous_of_finiteDimensional.comp continuous_fst)).add
      (continuous_const.mul (continuous_snd.inner
        ((A.comp P + B.comp L).continuous_of_finiteDimensional.comp continuous_fst)))).add
      (continuous_snd.inner (P.continuous_of_finiteDimensional.comp continuous_snd))
  have cv : Continuous v := (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
  obtain ⟨d, hd⟩ := (isCompact_sphere (0 : E × E) 1).bddAbove_image
    (cv.continuousOn.div cont.continuousOn (fun z hz => (pos z hz).ne'))
  let c := max 1 d
  refine ⟨c, le_max_left _ _, fun a b => ?_⟩
  by_cases hz : (a,b) = (0 : E × E)
  · have ha : a = 0 := congrArg Prod.fst hz
    have hb : b = 0 := congrArg Prod.snd hz
    simp [ha, hb]
  let r := ‖(a,b)‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hs : r • (a,b) ∈ H := by
    simp only [H, Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hz
  have ratio : v (r • (a,b)) / q (r • (a,b)) ≤ c :=
    (hd (Set.mem_image_of_mem _ hs)).trans (le_max_right _ _)
  have bound := (div_le_iff₀ (pos _ hs)).mp ratio
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  simp only [v, q, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, LinearMap.smul_apply, map_smul, ← smul_add,
    real_inner_smul_left, real_inner_smul_right] at bound ⊢
  linarith only [bound]

/-- The full block can dominate the identity without changing the set of
stabilizable systems. Its leading block then automatically dominates I. -/
theorem feedback_iff_normalized :
    (∃ K : E →ₗ[ℝ] F, rho (A + B.comp K) < 1) ↔
    ∃ (P : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F), (∀ a b, ⟪a, P b⟫ = ⟪b, P a⟫) ∧
      ∀ a b, ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ⟪a, P a⟫ + 2 * ⟪b, A (P a) + B (L a)⟫ + ⟪b, P b⟫ := by
  rw [feedback_iff_certificate]
  constructor
  · rintro ⟨P, L, h⟩
    obtain ⟨c, _, hc⟩ := h.normalize
    refine ⟨c • P, c • L, fun a b => ?_, hc⟩
    simp only [LinearMap.smul_apply, real_inner_smul_right, h.symm a b]
  · rintro ⟨P, L, symm, h⟩
    refine ⟨P, L, symm, fun a => ?_, fun a b hab => ?_⟩
    · simpa using h a 0
    refine lt_of_lt_of_le ?_ (h a b)
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb))

end

end LeanOptimization.OnlineControl.Stabilization
