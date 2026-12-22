module

meta import LeanOCO.BookAliases

public import LeanOCO.Basic
public import Mathlib.Analysis.Real.Sqrt
public import LeanOptimization.Adaptive.AdaGrad

/-!
# Algorithm 19 and diagonal AdaGrad

Hazan, *Introduction to Online Convex Optimization*, §5.6. Index zero is
the initial point, and the step on round `t` uses the scale after adding
the gradient from that round. Unused coordinates have scale zero. Their
Newton direction is zero and they contribute nothing to the projection
objective. All choices of minimizer are allowed.

The general bound specializes to the coefficient √2 at the step size used
in the proof of Theorem 5.12 and to 3/2 at the step size in its statement.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset

variable {ι : Type*} [Fintype ι]

/-- Diagonal of the square root of the diagonal accumulated squared gradients. -/
noncomputable def diagScale (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  LeanOptimization.Adaptive.diagScale g t i

/-- Trace of the diagonal matrix after `t` gradients. -/
noncomputable def diagTrace (g : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  LeanOptimization.Adaptive.diagTrace g t

/-- Squared distance in a diagonal metric, possibly degenerate. -/
noncomputable def diagDistSq (h a b : ι → ℝ) : ℝ :=
  LeanOptimization.Adaptive.diagDistSq h a b

/-- Unprojected update. Lean's division by zero agrees here with setting
the inverse of an unused coordinate to zero. -/
noncomputable def diagStep (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (a : ι → ℝ) : ι → ℝ :=
  LeanOptimization.Adaptive.diagStep η g t a

run_cmd
  bookAliases `LeanOptimization.Adaptive `LeanOCO.Chapter05
    [`diagScale.eq_1, `diagTrace.eq_1, `diagDistSq.eq_1, `diagStep.eq_1]

/-- The diagonal branch of Algorithm 19 with exact weighted projection. -/
abbrev IsDiagRun (K : Set (ι → ℝ)) (η : ℝ) (T : ℕ) (x g : ℕ → ι → ℝ) : Prop :=
  LeanOptimization.Adaptive.IsDiagRun K η T x g

run_cmd
  bookAliases `LeanOptimization.Adaptive.IsDiagRun `LeanOCO.Chapter05.IsDiagRun
    [`mk, `mem, `project, `rec, `recOn, `casesOn]
    [(`LeanOptimization.Adaptive, `LeanOCO.Chapter05)]

variable {K : Set (ι → ℝ)} {η D : ℝ} {T : ℕ} {x g : ℕ → ι → ℝ} {u : ι → ℝ}
  {f : ℕ → (ι → ℝ) → ℝ}

/-- The shared diagonal run accepts any minimizing projection. -/
theorem IsDiagRun.adaptive (run : IsDiagRun K η T x g) :
    LeanOptimization.Adaptive.IsDiagRun K η T x g :=
  run

omit [Fintype ι] in
theorem diagScale_nonneg (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) : 0 ≤ diagScale g t i :=
  LeanOptimization.Adaptive.diagScale_nonneg g t i

omit [Fintype ι] in
theorem diagScale_sq (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    diagScale g t i ^ 2 = ∑ s ∈ range t, g s i ^ 2 :=
  LeanOptimization.Adaptive.diagScale_sq g t i

omit [Fintype ι] in
@[simp] theorem diagScale_zero (g : ℕ → ι → ℝ) (i : ι) : diagScale g 0 i = 0 :=
  LeanOptimization.Adaptive.diagScale_zero g i

@[simp] theorem diagTrace_zero (g : ℕ → ι → ℝ) : diagTrace g 0 = 0 :=
  LeanOptimization.Adaptive.diagTrace_zero g

omit [Fintype ι] in
theorem diagScale_succ_sq (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    diagScale g (t + 1) i ^ 2 = diagScale g t i ^ 2 + g t i ^ 2 :=
  LeanOptimization.Adaptive.diagScale_succ_sq g t i

omit [Fintype ι] in
theorem diagScale_le_succ (g : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    diagScale g t i ≤ diagScale g (t + 1) i :=
  LeanOptimization.Adaptive.diagScale_le_succ g t i

omit [Fintype ι] in
theorem grad_zero_of_diagScale_zero (t : ℕ) (i : ι) (h : diagScale g (t + 1) i = 0) :
    g t i = 0 :=
  LeanOptimization.Adaptive.grad_zero_of_diagScale_zero t i h

/-- A weighted projection decreases distance to every feasible point, even
if the seminorm vanishes on a nontrivial subspace. -/
theorem diag_projection (hK : Convex ℝ K) {h a y : ι → ℝ} (hh : ∀ i, 0 ≤ h i)
    (ha : a ∈ K) (hu : u ∈ K)
    (hp : ∀ z ∈ K, diagDistSq h a y ≤ diagDistSq h z y) :
    diagDistSq h a u ≤ diagDistSq h u y := by
  classical
  have hm : (Matrix.diagonal h).PosSemidef := Matrix.PosSemidef.diagonal hh
  have p : LeanOptimization.Adaptive.IsWeightedProjection K (Matrix.diagonal h) y a := by
    refine ⟨ha, fun z hz => ?_⟩
    rw [LeanOptimization.Adaptive.diagonal_energy, LeanOptimization.Adaptive.diagonal_energy]
    exact hp z hz
  have b := (le_add_of_nonneg_left (LeanOptimization.Adaptive.energy_nonneg hm _)).trans (p.pythagorean hK hm hu)
  rw [LeanOptimization.Adaptive.diagonal_energy, LeanOptimization.Adaptive.diagonal_energy] at b
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => congrArg (h i * ·) (sub_sq_comm (a i) (u i)))) b

/-- A projection selector suffices for all trajectories on a compact domain. -/
theorem exists_diag_projector (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ proj : (ι → ℝ) → (ι → ℝ) → (ι → ℝ), ∀ h y,
      proj h y ∈ K ∧ ∀ z ∈ K, diagDistSq h (proj h y) y ≤ diagDistSq h z y := by
  classical
  have hex : ∀ h y : ι → ℝ, ∃ a ∈ K, ∀ z ∈ K, diagDistSq h a y ≤ diagDistSq h z y := by
    intro h y
    obtain ⟨a, ha⟩ := LeanOptimization.Adaptive.exists_weightedProjection hc hne (Matrix.diagonal h) y
    refine ⟨a, ha.mem, fun z hz => ?_⟩
    have hp := ha.minimizes z hz
    rw [LeanOptimization.Adaptive.diagonal_energy, LeanOptimization.Adaptive.diagonal_energy] at hp
    exact hp
  exact Classical.axiomOfChoice fun h => Classical.axiomOfChoice (hex h)

/-- Algorithm 19 given an observed gradient sequence and a projection selector. -/
noncomputable def diagAdaGrad (proj : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (η : ℝ) (g : ℕ → ι → ℝ) (a : ι → ℝ) : ℕ → ι → ℝ
  | 0 => a
  | t + 1 => proj (diagScale g (t+1)) (diagStep η g t (diagAdaGrad proj η g a t))

theorem diagAdaGrad_isRun {proj : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)}
    (hp : ∀ h y, proj h y ∈ K ∧ ∀ z ∈ K, diagDistSq h (proj h y) y ≤ diagDistSq h z y)
    {a : ι → ℝ} (ha : a ∈ K) (η : ℝ) (g : ℕ → ι → ℝ) (T : ℕ) :
    IsDiagRun K η T (diagAdaGrad proj η g a) g := by
  constructor
  · intro t _
    cases t with
    | zero => simpa only [diagAdaGrad] using ha
    | succ t => rw [diagAdaGrad]; exact (hp _ _).1
  · intro t _ z hz
    rw [diagAdaGrad]
    exact (hp _ _).2 z hz

/-- Lemma 5.14, including zero coordinates. -/
theorem diag_terminal_energy (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ i, (∑ s ∈ range T, g s i ^ 2) / diagScale g T i) = diagTrace g T := by
  rw [diagTrace.eq_1]
  apply sum_congr rfl
  intro i _
  rw [← diagScale_sq, sq]
  by_cases h : diagScale g T i = 0
  · simp [h]
  exact mul_div_cancel_right₀ _ h

/-- Dual norm squared of the current gradient in the new metric. -/
noncomputable def diagEnergy (g : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ i, g t i ^ 2 / diagScale g (t + 1) i

theorem diagEnergy_le (g : ℕ → ι → ℝ) (t : ℕ) :
    diagEnergy g t ≤ 2 * (diagTrace g (t + 1) - diagTrace g t) := by
  have h := LeanOptimization.Adaptive.diag_energy g t
  simp only [dotProduct, LeanOptimization.Adaptive.diagDirection, ← mul_div_assoc, ← sq] at h
  exact h

theorem diagEnergy_sum_le (g : ℕ → ι → ℝ) (T : ℕ) :
    ∑ t ∈ range T, diagEnergy g t ≤ 2 * diagTrace g T := by
  refine (sum_le_sum (s := range T) fun t _ => diagEnergy_le g t).trans_eq ?_
  rw [← mul_sum, sum_range_sub (diagTrace g), diagTrace_zero, sub_zero]

/-- Metric change evaluated at the current displacement. -/
noncomputable def diagDrift (g x : ℕ → ι → ℝ) (u : ι → ℝ) (t : ℕ) : ℝ :=
  diagDistSq (diagScale g (t + 1)) (x t) u - diagDistSq (diagScale g t) (x t) u

/-- Lemma 5.15. Coordinate diameters control changes in the diagonal metric. -/
theorem IsDiagRun.drift_le (run : IsDiagRun K η T x g)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K) :
    ∑ t ∈ range T, diagDrift g x u t ≤ D ^ 2 * diagTrace g T := by
  have hstep (t : ℕ) (ht : t < T) :
      diagDrift g x u t ≤ D ^ 2 * (diagTrace g (t + 1) - diagTrace g t) := by
    unfold diagDrift diagDistSq diagTrace LeanOptimization.Adaptive.diagDistSq
      LeanOptimization.Adaptive.diagTrace
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sub_mul, mul_comm (D ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (diagScale_le_succ g t i))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd _ (run.mem t ht.le) _ hu i) _
  refine (sum_le_sum (s := range T) fun t ht => hstep t (mem_range.mp ht)).trans_eq ?_
  rw [← mul_sum, sum_range_sub (diagTrace g), diagTrace_zero, sub_zero]

/-- Expand the unprojected update. A gradient is zero whenever its new
coordinate scale is zero. -/
theorem diagStep_expansion (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (a u : ι → ℝ) :
    diagDistSq (diagScale g (t + 1)) u (diagStep η g t a) =
      diagDistSq (diagScale g (t + 1)) a u -
      2 * η * (∑ i, g t i * (a i - u i)) + η ^ 2 * diagEnergy g t := by
  unfold diagDistSq LeanOptimization.Adaptive.diagDistSq diagEnergy
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [diagStep.eq_1]
  by_cases h : diagScale g (t+1) i = 0
  · simp [h, grad_zero_of_diagScale_zero t i h]
  · field_simp
    ring

/-- One step of the adaptive regularization estimate (5.8). -/
theorem IsDiagRun.one_step (run : IsDiagRun K η T x g) (hK : Convex ℝ K)
    (hu : u ∈ K) {t : ℕ} (ht : t < T) :
    2 * η * (∑ i, g t i * (x t i - u i)) ≤
      diagDistSq (diagScale g t) (x t) u - diagDistSq (diagScale g (t+1)) (x (t+1)) u +
      (η ^ 2 * diagEnergy g t + diagDrift g x u t) := by
  have hp := diag_projection hK (diagScale_nonneg g (t+1)) (run.mem (t+1) ht) hu
    (run.project t ht)
  rw [diagStep_expansion] at hp
  unfold diagDrift
  linarith only [hp]

/-- Lemma 5.13 for the diagonal update, keeping the sum of metric changes. -/
theorem IsDiagRun.regret_le_drift (run : IsDiagRun K η T x g) (hK : Convex ℝ K)
    (hη : 0 < η) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      η * diagTrace g T + (∑ t ∈ range T, diagDrift g x u t) / (2 * η) := by
  classical
  have h := run.adaptive.toMetricRun.regret_le_drift (fun t _ => by
    rw [Matrix.trace_diagonal, Matrix.trace_diagonal]
    exact LeanOptimization.Adaptive.diag_energy g t) hK hη hu (f := f) hsub
  have symm (a : ι → ℝ) (t : ℕ) :
      LeanOptimization.Adaptive.diagDistSq a u (x t) = diagDistSq a (x t) u := by
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (sub_sq_comm _ _)
  simp only [Matrix.trace_diagonal, LeanOptimization.Adaptive.drift,
    LeanOptimization.Adaptive.diagonal_energy, symm] at h
  exact h

/-- Diagonal AdaGrad with an arbitrary positive learning rate. -/
theorem IsDiagRun.regret_le (run : IsDiagRun K η T x g) (hK : Convex ℝ K) (hη : 0 < η)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (η + D ^ 2 / (2 * η)) * diagTrace g T :=
  run.adaptive.regret_le hK hη hd hu hsub

/-- The diagonal bound of Theorem 5.12 with the learning rate in its proof. -/
theorem IsDiagRun.regret_le_tuned (run : IsDiagRun K (D / Real.sqrt 2) T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ Real.sqrt 2 * D * diagTrace g T :=
  run.adaptive.regret_le_tuned hK hD hd hu hsub

/-- A valid coefficient at the learning rate in the statement of Theorem 5.12. -/
theorem IsDiagRun.regret_le_diameter (run : IsDiagRun K D T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * D * diagTrace g T :=
  run.adaptive.regret_le_diameter hK hD hd hu hsub

end LeanOCO.Chapter05
