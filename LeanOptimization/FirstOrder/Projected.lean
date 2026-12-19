module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Projected gradient trajectories

The decision at index `t` is made before receiving `g t`. A finite trajectory
records the points and oracle outputs, without imposing how losses are chosen.
Existence uses completeness of the feasible set. The estimates only need convexity.
-/

@[expose] public section

namespace LeanOptimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every update minimizes distance to the unconstrained step over `K`.
The terminal point is feasible even for a horizon of zero. -/
structure IsProjectedRun (K : Set E) (T : ℕ) (η : ℕ → ℝ) (x g : ℕ → E) : Prop where
  mem : ∀ t ≤ T, x t ∈ K
  nearest : ∀ t < T, ∀ z ∈ K,
    ‖x t - η t • g t - x (t + 1)‖ ≤ ‖x t - η t • g t - z‖

variable {K : Set E} {T : ℕ} {x g : ℕ → E} {η : ℕ → ℝ} {u : E}

/-- For each oracle the update defines a feasible trajectory on a complete
convex set. There is no boundedness assumption. -/
theorem exists_projected_run {a : E} (ha : a ∈ K) (hc : IsComplete K)
    (hK : Convex ℝ K) (T : ℕ) (η : ℕ → ℝ) (oracle : ℕ → E → E) :
    ∃ x : ℕ → E, x 0 = a ∧ IsProjectedRun K T η x (fun t => oracle t (x t)) := by
  have hne : K.Nonempty := ⟨a, ha⟩
  choose proj hmem hmin using
    fun y : E => exists_norm_eq_iInf_of_complete_convex hne hc hK y
  let x : ℕ → E := Nat.rec a (fun t z => proj (z - η t • oracle t z))
  refine ⟨x, rfl, ?_, ?_⟩
  · rintro (_ | t) _
    · exact ha
    · exact hmem _
  · intro t _ z hz
    let y := x t - η t • oracle t (x t)
    change ‖y - proj y‖ ≤ ‖y - z‖
    rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : K)

/-- The projection residual can be retained as a saving on constrained steps. -/
theorem IsProjectedRun.pythagorean (run : IsProjectedRun K T η x g)
    (hK : Convex ℝ K) (hu : u ∈ K) {t : ℕ} (ht : t < T) :
    ‖x t - η t • g t - x (t+1)‖ ^ 2 + ‖x (t+1) - u‖ ^ 2 ≤
      ‖x t - η t • g t - u‖ ^ 2 := by
  let y := x t - η t • g t
  have hx := run.mem (t+1) ht
  let _ : Nonempty K := ⟨⟨u, hu⟩⟩
  have hmin : ‖y - x (t+1)‖ = ⨅ z : K, ‖y - (z : E)‖ :=
    le_antisymm (le_ciInf fun z => run.nearest t ht z z.property)
      (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨_, hx⟩ : K))
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hx).mp hmin u hu
  have hs := norm_sub_sq_real (y - x (t+1)) (u - x (t+1))
  rw [sub_sub_sub_cancel_right, norm_sub_rev u] at hs
  unfold y at h hs
  linarith only [hs, h]

/-- The one-step inequality before dividing by a step size. It holds for
arbitrary real steps and retains the actual squared oracle norm. -/
theorem IsProjectedRun.step (run : IsProjectedRun K T η x g)
    (hK : Convex ℝ K) (hu : u ∈ K) {t : ℕ} (ht : t < T) :
    2 * η t * inner ℝ (g t) (x t - u) ≤
      ‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2 + η t ^ 2 * ‖g t‖ ^ 2 := by
  have h := run.pythagorean hK hu ht
  rw [show x t - η t • g t - u = x t - u - η t • g t by abel,
    norm_sub_sq_real (x t - u) (η t • g t), real_inner_smul_right,
    real_inner_comm (g t), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h, sq_nonneg ‖x t - η t • g t - x (t+1)‖]

end LeanOptimization
