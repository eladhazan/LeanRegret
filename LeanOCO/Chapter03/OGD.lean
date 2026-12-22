module

meta import LeanOCO.BookAliases

public import LeanOCO.Chapter02.Projection
public import LeanOptimization.FirstOrder.Convex
public import LeanOptimization.FirstOrder.Strong

/-!
# Online gradient descent

Algorithm 8 and Theorems 3.1 and 3.3 of Hazan, *Introduction to Online
Convex Optimization* (arXiv:1909.05207v3). Time starts at zero. Subgradient
inequalities need hold only at the plays, even for adaptive losses.
-/

@[expose] public section

namespace LeanOCO.Chapter03

open Finset LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algorithm 8 with a projection map and a subgradient oracle. -/
noncomputable def ogd (proj : E → E) (x₀ : E) (η : ℕ → ℝ) (grad : ℕ → E → E) :
    ℕ → E
  | 0 => x₀
  | t + 1 =>
    let x := ogd proj x₀ η grad t
    proj (x - η t • grad t x)

/-- A finite run of Algorithm 8. The realized subgradients are `g t`. -/
structure IsOGDRun (K : Set E) (T : ℕ) (η : ℕ → ℝ) (x g : ℕ → E) : Prop where
  start : x 0 ∈ K
  step : ∀ t < T, IsProjection K (x t - η t • g t) (x (t + 1))

variable {K : Set E} {T : ℕ} {η : ℕ → ℝ} {x g : ℕ → E} {u : E}
variable {f : ℕ → E → ℝ} {D G α : ℝ}

/-- The recursive iterates satisfy the finite-run specification. -/
theorem ogd_isRun {proj : E → E} (hp : ∀ y, IsProjection K y (proj y))
    {x₀ : E} (h₀ : x₀ ∈ K) (T : ℕ) (η : ℕ → ℝ) (grad : ℕ → E → E) :
    IsOGDRun K T η (ogd proj x₀ η grad) (fun t => grad t (ogd proj x₀ η grad t)) := by
  constructor
  · simpa only [ogd] using h₀
  · intro t _
    rw [ogd]
    exact hp _

/-- Existence of an actual projected run for every oracle on a nonempty
closed convex domain in a real Hilbert space. -/
theorem exists_ogd_run [CompleteSpace E] (hcl : IsClosed K) (hK : Convex ℝ K)
    {x₀ : E} (h₀ : x₀ ∈ K) (T : ℕ) (η : ℕ → ℝ) (grad : ℕ → E → E) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsOGDRun K T η x (fun t => grad t (x t)) := by
  have hne : K.Nonempty := ⟨x₀, h₀⟩
  exact ⟨ogd (projection hne hcl hK) x₀ η grad, rfl,
    ogd_isRun (projection_spec hne hcl hK) h₀ T η grad⟩

theorem IsOGDRun.mem (run : IsOGDRun K T η x g) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t + 1, ht => (run.step t ht).mem

/-- The book's projection certificates give a shared projected trajectory. -/
theorem IsOGDRun.projected (run : IsOGDRun K T η x g) :
    LeanOptimization.IsProjectedRun K T η x g :=
  LeanOptimization.isProjectedRun_iff.mpr ⟨run.start, run.step⟩

/-- The trajectory specifications agree for every schedule, including at horizon zero. -/
theorem isOGDRun_iff_isProjectedRun :
    IsOGDRun K T η x g ↔ LeanOptimization.IsProjectedRun K T η x g :=
  ⟨IsOGDRun.projected, fun h =>
    ⟨h.mem 0 (Nat.zero_le _), h.project⟩⟩

/-- Equations (3.3) and (3.5) with `w = 1 / η t`. -/
theorem IsOGDRun.two_inner_le (run : IsOGDRun K T η x g) (hK : Convex ℝ K)
    (hu : u ∈ K) {t : ℕ} (ht : t < T) (hg : ‖g t‖ ≤ G) (hη : 0 < η t)
    {w : ℝ} (hw : η t * w = 1) :
    2 * inner ℝ (g t) (x t - u) ≤
      w * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) + η t * G ^ 2 := by
  have hsq := run.projected.step hK hu ht
  have hg2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, ← mul_assoc (η t) w, hw, one_mul]
  linarith only [hsq, mul_le_mul_of_nonneg_left hg2 (sq_nonneg (η t))]

/-- Theorem 3.1 uses no advance knowledge of the horizon. -/
noncomputable def ogdRate (D G : ℝ) (t : ℕ) : ℝ :=
  LeanOptimization.convexRate D G t

run_cmd LeanOCO.bookAliases `LeanOptimization.convexRate `LeanOCO.Chapter03.ogdRate [`eq_1]

/-- Theorem 3.1 against an arbitrary fixed comparator. -/
theorem IsOGDRun.regret_le (run : IsOGDRun K T (ogdRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z)
    (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * G * D * Real.sqrt T := by
  exact run.projected.convex_regret hK hD hG hu
    (fun t ht => hd _ (run.mem t ht.le) u hu) hg (fun t ht => hsub t ht u hu)

/-- For strongly convex losses the growing inverse step matches the curvature. -/
noncomputable def ogdStrongRate (α : ℝ) (t : ℕ) : ℝ :=
  LeanOptimization.strongRate α t

/-- Theorem 3.3 against any comparator. The strong subgradient inequality
is exactly the curvature assumption used in (3.4). No diameter is needed. -/
theorem IsOGDRun.regret_le_log (run : IsOGDRun K T (ogdStrongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hT : 0 < T) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) + α / 2 * ‖z - x t‖ ^ 2 ≤ f t z)
    (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ G ^ 2 / (2 * α) * (1 + Real.log T) := by
  have _ := hT  -- The shared bound also covers horizon zero.
  exact run.projected.strong_regret hK hα hu hg (fun t ht => hsub t ht u hu)

/-- Theorem 3.1 with the infimum over all fixed decisions in hindsight. -/
theorem IsOGDRun.regret_le_best (run : IsOGDRun K T (ogdRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      3 / 2 * G * D * Real.sqrt T :=
  LeanOptimization.regret_inf ⟨_, run.start⟩
    (fun _ hz => run.regret_le hK hD hG hd hg hsub hz)

/-- Theorem 3.3 with the infimum over all fixed decisions in hindsight. -/
theorem IsOGDRun.regret_le_log_best (run : IsOGDRun K T (ogdStrongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hT : 0 < T) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) + α / 2 * ‖z - x t‖ ^ 2 ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      G ^ 2 / (2 * α) * (1 + Real.log T) :=
  LeanOptimization.regret_inf ⟨_, run.start⟩
    (fun _ hz => run.regret_le_log hK hα hT hg hsub hz)

end LeanOCO.Chapter03
