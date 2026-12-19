module

public import LeanOCO.Chapter05.FullDrift
public import LeanOCO.Chapter05.FullOpt

/-!
# Full-matrix AdaGrad

Algorithm 19 and Theorem 5.12 in Hazan, *Introduction to Online Convex
Optimization*, §5.6. Time zero is the first play. The metric after
observing gradient `g t` is `S (t+1)`. The analysis works for all solutions
of each linear system and all minimizers of the projection problem.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algorithm 19, full variant. The square-root and solve equations allow
singular metrics, including the initial zero matrix. -/
structure IsFullRun (K : Set (ι → ℝ)) (η : ℝ) (T : ℕ) (x g : ℕ → ι → ℝ)
    (S : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) : Prop where
  start : x 0 ∈ K
  psd : ∀ t ≤ T, (S t).PosSemidef
  square : ∀ t ≤ T, S t * S t = ∑ s ∈ range t, vecMulVec (g s) (g s)
  solve : ∀ t < T, S (t+1) *ᵥ v t = g t
  project : ∀ t < T, IsWeightedProjection K (S (t+1)) (x t - η • v t) (x (t+1))

variable {K : Set (ι → ℝ)} {η D : ℝ} {T : ℕ} {x g v : ℕ → ι → ℝ}
variable {S : ℕ → Matrix ι ι ℝ} {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
/-- Keep the chosen solve and projection even when the root is singular. -/
theorem IsFullRun.adaptive (run : IsFullRun K η T x g S v) :
    LeanOptimization.Adaptive.IsFullRun K η T x g S v :=
  ⟨run.start, run.psd, run.square, run.solve, fun t ht =>
    ⟨(run.project t ht).mem, (run.project t ht).minimizes⟩⟩

omit [DecidableEq ι] in
theorem IsFullRun.mem (run : IsFullRun K η T x g S v) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t+1, ht => (run.project t ht).mem

omit [DecidableEq ι] in
theorem IsFullRun.initial (run : IsFullRun K η T x g S v) : S 0 = 0 :=
  run.adaptive.initial

omit [DecidableEq ι] in
theorem IsFullRun.update (run : IsFullRun K η T x g S v) (t : ℕ) (ht : t < T) :
    S (t+1) * S (t+1) = S t * S t + vecMulVec (g t) (g t) :=
  run.adaptive.update t ht

omit [DecidableEq ι] in
theorem full_metric_exists (g : ℕ → ι → ℝ) (t : ℕ) :
    ∃ H : Matrix ι ι ℝ, H.PosSemidef ∧ H * H = ∑ s ∈ range t, vecMulVec (g s) (g s) := by
  apply exists_psd_sqrt
  apply posSemidef_sum
  intro s _
  simpa using posSemidef_vecMulVec_self_star (g s)

/-- The positive semidefinite square root of the prefix Gram matrix. -/
noncomputable def fullScale (g : ℕ → ι → ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  (full_metric_exists g t).choose

theorem full_direction_exists (g : ℕ → ι → ℝ) (t : ℕ) :
    ∃ w, fullScale g (t+1) *ᵥ w = g t := by
  obtain ⟨h, he⟩ := (full_metric_exists g (t+1)).choose_spec
  obtain ⟨w, hw, _⟩ := exists_full_solve h he
  exact ⟨w t, hw t (Nat.lt_succ_self t)⟩

/-- A direction selected from the solutions for the current metric. -/
noncomputable def fullDirection (g : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  (full_direction_exists g t).choose

omit [DecidableEq ι] in
theorem exists_full_projector (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ), ∀ H y, IsWeightedProjection K H y (proj H y) :=
  Classical.axiomOfChoice fun H => Classical.axiomOfChoice (exists_weightedProjection hc hne H)

/-- Recursive plays, with a fixed projection selector on the domain. -/
noncomputable def fullAdaGrad (proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ))
    (η : ℝ) (g : ℕ → ι → ℝ) (a : ι → ℝ) : ℕ → ι → ℝ
  | 0 => a
  | t+1 => proj (fullScale g (t+1)) (fullAdaGrad proj η g a t - η • fullDirection g t)

theorem fullAdaGrad_isRun {proj : Matrix ι ι ℝ → (ι → ℝ) → (ι → ℝ)}
    (hp : ∀ H y, IsWeightedProjection K H y (proj H y))
    {a : ι → ℝ} (ha : a ∈ K) (η : ℝ) (g : ℕ → ι → ℝ) (T : ℕ) :
    IsFullRun K η T (fullAdaGrad proj η g a) g (fullScale g) (fullDirection g) := by
  refine ⟨?_, fun t _ => (full_metric_exists g t).choose_spec.1,
    fun t _ => (full_metric_exists g t).choose_spec.2,
    fun t _ => (full_direction_exists g t).choose_spec, ?_⟩
  · simpa only [fullAdaGrad] using ha
  · intro t _
    rw [fullAdaGrad]
    exact hp _ _

/-- The updated optimum pays for the current gradient and the full cost
of the previous prefix. This is the be-the-leader argument of Lemma 5.13. -/
theorem IsFullRun.energy_le (run : IsFullRun K η T x g S v) (t : ℕ) (ht : t < T) :
    g t ⬝ᵥ v t ≤ 2 * ((S (t+1)).trace - (S t).trace) := by
  obtain ⟨w, hw, he⟩ := exists_full_solve (run.psd (t+1) ht) (run.square (t+1) ht)
  have hc := full_opt_penalized (run.psd t ht.le) (run.square t ht.le)
    (run.psd (t+1) ht) (v := w) (fun s hs => hw s (Nat.lt_succ_of_lt hs))
  rw [sum_range_succ, full_solve_cost_eq (run.psd (t+1) ht)
    (hw t (Nat.lt_succ_self t)) (run.solve t ht)] at he
  linarith only [hc, he]

theorem IsFullRun.energy_sum_le (run : IsFullRun K η T x g S v) :
    (∑ t ∈ range T, g t ⬝ᵥ v t) ≤ 2 * (S T).trace :=
  run.adaptive.toMetricRun.energy_sum_le run.energy_le

/-- Variation of the squared distance at the current play when the
metric is updated. -/
noncomputable def fullDrift (S : ℕ → Matrix ι ι ℝ) (x : ℕ → ι → ℝ)
    (u : ι → ℝ) (t : ℕ) : ℝ :=
  energy (S (t+1)) (x t - u) - energy (S t) (x t - u)

omit [DecidableEq ι] in
theorem IsFullRun.drift_le (run : IsFullRun K η T x g S v)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K) :
    (∑ t ∈ range T, fullDrift S x u t) ≤ D ^ 2 * (S T).trace :=
  full_drift_sum (x := x) (u := u) run.initial run.psd run.update
    (fun t ht => hd _ (run.mem t ht.le) _ hu)

/-- Lemma 5.13 for the full matrix. By Lemma 5.14, the terminal dual
cost and the terminal trace are equal. -/
theorem IsFullRun.regret_le_drift (run : IsFullRun K η T x g S v)
    (hK : Convex ℝ K) (hη : 0 < η) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      η * (S T).trace + (∑ t ∈ range T, fullDrift S x u t) / (2 * η) :=
  run.adaptive.toMetricRun.regret_le_drift run.energy_le hK hη hu hsub

/-- The full-matrix regret bound at any positive learning rate. -/
theorem IsFullRun.regret_le (run : IsFullRun K η T x g S v) (hK : Convex ℝ K)
    (hη : 0 < η) (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (η + D ^ 2 / (2 * η)) * (S T).trace := by
  refine (run.regret_le_drift hK hη hu hsub).trans ?_
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (run.drift_le hd hu) (by positivity))

/-- Theorem 5.12 with the tuning used in the proof. -/
theorem IsFullRun.regret_le_tuned (run : IsFullRun K (D / Real.sqrt 2) T x g S v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ Real.sqrt 2 * D * (S T).trace := by
  refine (run.regret_le hK (by positivity) hd hu hsub).trans_eq ?_
  rw [LeanOptimization.Adaptive.tuned_coefficient hD]

/-- Theorem 5.12 expressed using the attainable optimum over all fixed
positive semidefinite metrics of trace at most one. -/
theorem IsFullRun.regret_le_optimum (run : IsFullRun K (D / Real.sqrt 2) T x g S v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      Real.sqrt 2 * D * Real.sqrt (sInf (fullDualCosts g T)) := by
  rw [full_trace_eq_sqrt_min (run.psd T le_rfl) (run.square T le_rfl)]
  exact run.regret_le_tuned hK hD hd hu hsub

/-- A valid bound for the learning rate in the statement of Theorem 5.12. -/
theorem IsFullRun.regret_le_diameter (run : IsFullRun K D T x g S v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * D * (S T).trace := by
  refine (run.regret_le hK hD hd hu hsub).trans_eq ?_
  rw [LeanOptimization.Adaptive.diameter_coefficient hD]

end LeanOCO.Chapter05
