module

public import LeanOCO.Chapter07.Progress
public import LeanOCO.Chapter07.Tuning

/-!
# Algorithm 27. Online conditional gradient

We use zero-based rounds. The vector `prefixGrad η g t` uses only the first
`t` gradients. In particular, the first oracle query is the zero vector.
All choices of minimizing atoms are allowed.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaled cumulative gradient strictly before round `t`. -/
noncomputable def prefixGrad (η : ℝ) (g : ℕ → E) (t : ℕ) : E :=
  η • ∑ s ∈ range t, g s

@[simp] theorem prefixGrad_zero (η : ℝ) (g : ℕ → E) : prefixGrad η g 0 = 0 := by
  simp [prefixGrad]

theorem prefixGrad_succ (η : ℝ) (g : ℕ → E) (t : ℕ) :
    prefixGrad η g (t + 1) = prefixGrad η g t + η • g t := by
  rw [prefixGrad, sum_range_succ, smul_add, prefixGrad]

/-- The linear oracle and update rule in Algorithm 27. The center is the first play. -/
structure IsOCGRun (K : Set E) (T : ℕ) (η : ℝ) (x g : ℕ → E) : Prop where
  start : x 0 ∈ K
  step : ∀ t < T, ∃ v ∈ K,
    (∀ z ∈ K, inner ℝ (quadGrad (x 0) (prefixGrad η g t) (x t)) v ≤
              inner ℝ (quadGrad (x 0) (prefixGrad η g t) (x t)) z) ∧
    x (t + 1) = x t + ocgStep t • (v - x t)

variable {K : Set E} {T : ℕ} {η : ℝ} {x g : ℕ → E}

theorem IsOCGRun.mem (run : IsOCGRun K T η x g) (hK : Convex ℝ K) :
    ∀ t ≤ T, x t ∈ K := by
  intro t
  induction t with
  | zero => exact fun _ => run.start
  | succ t ih =>
    intro ht
    obtain ⟨v, hv, _, hup⟩ := run.step t ht
    rw [hup, show x t + ocgStep t • (v - x t) =
        (1 - ocgStep t) • x t + ocgStep t • v by
      rw [sub_smul, one_smul, smul_sub]
      abel]
    exact hK (ih (Nat.le_of_succ_le ht)) hv
      (sub_nonneg.mpr (ocgStep_le_one t)) (ocgStep_pos t).le (by ring)

/-- Evaluate the objective from Algorithm 27 at any comparator. -/
theorem objective_eq (c z : E) (η : ℝ) (g : ℕ → E) (t : ℕ) :
    quadratic c (prefixGrad η g t) z =
      ‖z - c‖ ^ 2 + η * ∑ s ∈ range t, inner ℝ (g s) z := by
  induction t with
  | zero => simp [quadratic]
  | succ t ih =>
    rw [prefixGrad_succ, quadratic_update, ih, sum_range_succ]
    ring

/-- Auxiliary leaders for the proof, with existence supplied by compactness. -/
theorem exists_leaders (hc : IsCompact K) (hne : K.Nonempty)
    (c : E) (η : ℝ) (g : ℕ → E) :
    ∃ y : ℕ → E, ∀ t, y t ∈ K ∧ ∀ z ∈ K,
      quadratic c (prefixGrad η g t) (y t) ≤ quadratic c (prefixGrad η g t) z := by
  have hex : ∀ t : ℕ, ∃ y ∈ K, ∀ z ∈ K,
      quadratic c (prefixGrad η g t) y ≤ quadratic c (prefixGrad η g t) z := by
    intro t
    have hcont : Continuous (quadratic c (prefixGrad η g t)) := by
      unfold quadratic
      exact ((continuous_id.sub continuous_const).norm.pow 2).add
        (continuous_const.inner continuous_id)
    obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn hne hcont.continuousOn
    exact ⟨y, hy, fun z hz => hm hz⟩
  exact Classical.axiomOfChoice hex

end LeanOCO.Chapter07
