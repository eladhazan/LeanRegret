module

public import LeanOptimization.FirstOrder.Projection
public import LeanOptimization.FirstOrder.Models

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

/-- A feasible start and one projection per round suffice, even at horizon zero. -/
theorem isProjectedRun_iff :
    IsProjectedRun K T η x g ↔ x 0 ∈ K ∧
      ∀ t < T, IsProjection K (x t - η t • g t) (x (t+1)) := by
  refine ⟨fun h => ⟨h.mem 0 (Nat.zero_le _), fun t ht =>
    ⟨h.mem (t+1) ht, h.nearest t ht⟩⟩, ?_⟩
  rintro ⟨start, proj⟩
  refine ⟨?_, fun t ht => (proj t ht).minimizes⟩
  rintro (_ | t) ht
  · exact start
  · exact (proj t ht).mem

theorem IsProjectedRun.project (run : IsProjectedRun K T η x g) (t : ℕ) (ht : t < T) :
    IsProjection K (x t - η t • g t) (x (t+1)) :=
  (isProjectedRun_iff.mp run).2 t ht

/-- For each oracle the update defines a feasible trajectory on a complete
convex set. There is no boundedness assumption. -/
theorem exists_projected_run {a : E} (ha : a ∈ K) (hc : IsComplete K)
    (hK : Convex ℝ K) (T : ℕ) (η : ℕ → ℝ) (oracle : ℕ → E → E) :
    ∃ x : ℕ → E, x 0 = a ∧ IsProjectedRun K T η x (fun t => oracle t (x t)) := by
  have hne : K.Nonempty := ⟨a, ha⟩
  choose proj hp using exists_projection hne hc hK
  let x : ℕ → E := Nat.rec a (fun t z => proj (z - η t • oracle t z))
  exact ⟨x, rfl, isProjectedRun_iff.mpr ⟨ha, fun _ _ => hp _⟩⟩

/-- The projection residual can be retained as a saving on constrained steps. -/
theorem IsProjectedRun.pythagorean (run : IsProjectedRun K T η x g)
    (hK : Convex ℝ K) (hu : u ∈ K) {t : ℕ} (ht : t < T) :
    ‖x t - η t • g t - x (t+1)‖ ^ 2 + ‖x (t+1) - u‖ ^ 2 ≤
      ‖x t - η t • g t - u‖ ^ 2 :=
  (run.project t ht).pythagorean hK hu

/-- The one-step inequality before dividing by a step size. It holds for
arbitrary real steps and retains the actual squared oracle norm. -/
theorem IsProjectedRun.step (run : IsProjectedRun K T η x g)
    (hK : Convex ℝ K) (hu : u ∈ K) {t : ℕ} (ht : t < T) :
    2 * η t * inner ℝ (g t) (x t - u) ≤
      ‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2 + η t ^ 2 * ‖g t‖ ^ 2 :=
  (run.project t ht).step hK hu

end LeanOptimization
