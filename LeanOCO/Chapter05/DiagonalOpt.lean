module

meta import LeanOCO.BookAliases

public import LeanOCO.Chapter05.Diagonal
public import LeanOptimization.Adaptive.Benchmark

/-!
# The optimal fixed diagonal metric for AdaGrad

Hazan, *Introduction to Online Convex Optimization*, §5.6.1.
In Proposition 5.16 only the diagonal entries of the cumulative Gram
matrix matter when the metric is diagonal. This file therefore starts
with a vector of nonnegative diagonal entries.

For a singular diagonal metric, the dual cost is finite on its range.
We impose this range condition explicitly. Coordinates on which every
gradient is zero may have weight zero, including the all-zero case.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset

variable {ι : Type*} [Fintype ι]

/-- Every active coordinate has positive weight. -/
def DiagCovers (a h : ι → ℝ) : Prop :=
  LeanOptimization.Adaptive.DiagCovers a h

/-- The trace of the square root of the diagonal part. -/
noncomputable def diagOptTrace (a : ι → ℝ) : ℝ :=
  LeanOptimization.Adaptive.diagOptTrace a

/-- The pairing with the diagonal pseudoinverse. On the admissible set
the only zero denominators occur at zero numerators. -/
noncomputable def diagDualCost (a h : ι → ℝ) : ℝ :=
  LeanOptimization.Adaptive.diagDualCost a h

/-- The diagonal optimizer with trace budget one. All weights vanish
if no coordinate is active. -/
noncomputable def diagOptWeights (a : ι → ℝ) : ι → ℝ :=
  LeanOptimization.Adaptive.diagOptWeights a

variable {a h : ι → ℝ}

theorem diagOptTrace_nonneg (a : ι → ℝ) : 0 ≤ diagOptTrace a :=
  LeanOptimization.Adaptive.diagOptTrace_nonneg a

theorem diagOptWeights_feasible (a : ι → ℝ) :
    DiagCovers a (diagOptWeights a) ∧ ∑ i, diagOptWeights a i ≤ 1 :=
  LeanOptimization.Adaptive.diagOptWeights_feasible a

/-- Completing a square with a common scalar k gives both minimizations. -/
theorem diagOpt_lower (ha : ∀ i, 0 ≤ a i) (hh : DiagCovers a h) (k : ℝ) :
    2 * k * diagOptTrace a ≤ diagDualCost a h + k ^ 2 * ∑ i, h i := by
  unfold diagOptTrace diagDualCost LeanOptimization.Adaptive.diagOptTrace
    LeanOptimization.Adaptive.diagDualCost
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases (ha i).eq_or_lt with hi | hi
  · rw [← hi, Real.sqrt_zero, mul_zero, zero_div, zero_add]
    exact mul_nonneg (sq_nonneg _) (hh.1 i)
  have hp := hh.2 i hi
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  have hs := sq_nonneg (Real.sqrt (a i) - k * h i)
  rw [sub_sq, Real.sq_sqrt hi.le] at hs
  linarith only [hs]

theorem diagOptWeights_cost (ha : ∀ i, 0 ≤ a i) :
    diagDualCost a (diagOptWeights a) = diagOptTrace a ^ 2 :=
  LeanOptimization.Adaptive.diagOptWeights_cost ha

/-- Proposition 5.16, trace-constrained diagonal problem. -/
theorem diagOptWeights_min (ha : ∀ i, 0 ≤ a i) :
    IsMinOn (diagDualCost a) {h | DiagCovers a h ∧ ∑ i, h i ≤ 1} (diagOptWeights a) := by
  intro h hh
  change diagDualCost a (diagOptWeights a) ≤ diagDualCost a h
  rw [diagOptWeights_cost ha]
  have hc := diagOpt_lower ha hh.1 (diagOptTrace a)
  have ht := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (diagOptTrace a))
  linarith only [hc, ht]

/-- Proposition 5.16, penalized diagonal problem. The value of the
penalized objective at a minimizing diagonal is twice its trace. -/
theorem diagOpt_penalized (ha : ∀ i, 0 ≤ a i) :
    let r := fun i => Real.sqrt (a i)
    DiagCovers a r ∧ diagDualCost a r = diagOptTrace a ∧
      IsMinOn (fun h => diagDualCost a h + ∑ i, h i) {h | DiagCovers a h} r := by
  have he : diagDualCost a (fun i => Real.sqrt (a i)) = diagOptTrace a :=
    sum_congr rfl fun i _ => LeanOptimization.Adaptive.div_sqrt_eq_sqrt (ha i)
  dsimp only
  refine ⟨⟨fun _ => Real.sqrt_nonneg _, fun _ hi => Real.sqrt_pos.mpr hi⟩, he, ?_⟩
  intro h hh
  change diagDualCost a (fun i => Real.sqrt (a i)) + diagOptTrace a ≤
    diagDualCost a h + ∑ i, h i
  rw [he]
  linarith only [diagOpt_lower ha hh 1]

/-- Diagonal of the cumulative gradient Gram matrix. -/
noncomputable def diagCumulative (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) : ℝ :=
  LeanOptimization.Adaptive.diagCumulative g T i

/-- Sum of squared dual costs computed with one fixed metric. -/
noncomputable def diagFixedCost (g : ℕ → ι → ℝ) (T : ℕ) (h : ι → ℝ) : ℝ :=
  LeanOptimization.Adaptive.diagFixedCost g T h

/-- Metrics with trace at most one. This permits inactive
coordinates to have zero weight. -/
def diagComparators (g : ℕ → ι → ℝ) (T : ℕ) : Set (ι → ℝ) :=
  LeanOptimization.Adaptive.diagComparators g T

/-- The minimum over the fixed diagonal competitors in Lemma 5.11. -/
noncomputable def diagFixedMinimum (g : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  LeanOptimization.Adaptive.diagFixedMinimum g T

run_cmd
  bookAliases `LeanOptimization.Adaptive `LeanOCO.Chapter05
    [`diagDualCost.eq_1, `diagCumulative.eq_1, `diagFixedCost.eq_1, `diagFixedMinimum.eq_1]

variable (g : ℕ → ι → ℝ) (T : ℕ)

omit [Fintype ι] in
theorem diagCumulative_nonneg (i : ι) : 0 ≤ diagCumulative g T i :=
  LeanOptimization.Adaptive.diagCumulative_nonneg g T i

omit [Fintype ι] in
/-- The diagonal range condition can be checked on individual gradients. -/
theorem diagCovers_iff :
    DiagCovers (diagCumulative g T) h ↔
      (∀ i, 0 ≤ h i) ∧ (∀ t < T, ∀ i, g t i ≠ 0 → 0 < h i) := by
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨hn, fun t ht i hti => hp i ?_⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hti)
      (single_le_sum (f := fun s => g s i ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr ht))
  · rintro ⟨hn, hp⟩
    refine ⟨hn, fun i hi => ?_⟩
    by_contra hneg
    have hz : diagCumulative g T i = 0 := by
      rw [diagCumulative.eq_1]
      apply sum_eq_zero
      intro t ht
      have hzero : g t i = 0 := by
        by_contra hne
        exact hneg (hp t (mem_range.mp ht) i hne)
      simp [hzero]
    exact (ne_of_gt hi) hz

/-- Variational form of squared dual length, evaluated at a test vector.
Taking the supremum also detects directions of infinite dual length. -/
noncomputable def diagDualTest (v h z : ι → ℝ) : ℝ :=
  ∑ i, (2 * v i * z i - h i * z i ^ 2)

theorem diagDualTest_greatest (v : ι → ℝ) (hn : ∀ i, 0 ≤ h i)
    (hp : ∀ i, v i ≠ 0 → 0 < h i) :
    IsGreatest (Set.range (diagDualTest v h)) (∑ i, v i ^ 2 / h i) := by
  constructor
  · refine ⟨fun i => v i / h i, sum_congr rfl ?_⟩
    intro i _
    by_cases hz : v i = 0
    · simp [hz]
    have hi := hp i hz
    field_simp
    ring
  · rintro _ ⟨z, rfl⟩
    apply sum_le_sum
    intro i _
    by_cases hz : v i = 0
    · simp only [hz, mul_zero, zero_mul, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      exact neg_nonpos.mpr (mul_nonneg (hn i) (sq_nonneg _))
    apply (le_div_iff₀ (hp i hz)).mpr
    linarith only [sq_nonneg (v i - h i * z i)]

/-- The range condition is equivalent to finiteness of every squared
dual length. A single uncovered coordinate admits arbitrarily large
test values along its coordinate axis. -/
theorem diagCovers_iff_bounded (hn : ∀ i, 0 ≤ h i) :
    DiagCovers (diagCumulative g T) h ↔
      ∀ t < T, BddAbove (Set.range (diagDualTest (g t) h)) := by
  classical
  rw [diagCovers_iff]
  constructor
  · rintro ⟨_, hp⟩ t ht
    have hm := diagDualTest_greatest (g t) hn (hp t ht)
    exact ⟨_, hm.2⟩
  · intro hb
    refine ⟨hn, fun t ht i hgi => ?_⟩
    obtain ⟨M, hM⟩ := hb t ht
    by_contra hneg
    have hzero : h i = 0 := le_antisymm (le_of_not_gt hneg) (hn i)
    let z := fun j => if j = i then (M + 1) / (2 * g t i) else 0
    have hbad : diagDualTest (g t) h z ≤ M := hM ⟨z, rfl⟩
    unfold diagDualTest at hbad
    rw [sum_eq_single i (fun j _ hji => by simp [z, hji]) (by simp)] at hbad
    have hne : 2 * g t i ≠ 0 := mul_ne_zero (by norm_num) hgi
    simp only [z, ite_true, hzero, zero_mul, sub_zero, mul_div_cancel₀ _ hne] at hbad
    linarith only [hbad]

theorem diagFixedCost_eq (h : ι → ℝ) :
    diagFixedCost g T h = diagDualCost (diagCumulative g T) h :=
  LeanOptimization.Adaptive.diagFixedCost_eq g T h

/-- Line 5 of Algorithm 19 and Lemma 5.14 for the diagonal update. -/
theorem diagScale_optimal :
    DiagCovers (diagCumulative g T) (diagScale g T) ∧
      diagFixedCost g T (diagScale g T) = diagTrace g T ∧
      IsMinOn (fun h => diagFixedCost g T h + ∑ i, h i)
        {h | DiagCovers (diagCumulative g T) h} (diagScale g T) := by
  simp only [diagFixedCost_eq]
  exact diagOpt_penalized (diagCumulative_nonneg g T)

/-- Lemma 5.11, with attainment at the normalized diagonal square root. -/
theorem diagFixedCost_least :
    IsLeast (diagFixedCost g T '' diagComparators g T) (diagTrace g T ^ 2) :=
  LeanOptimization.Adaptive.diagFixedCost_least g T

/-- Corollary 5.17, including the case of zero total energy. -/
theorem sqrt_diagFixedMinimum :
    Real.sqrt (diagFixedMinimum g T) = diagTrace g T :=
  LeanOptimization.Adaptive.sqrt_diagFixedMinimum g T

/-- If the pseudoinverse is used without the range condition, the zero
matrix has trace zero and minimizes the criterion for every gradient stream. -/
theorem unrestricted_diagFixedCost_least :
    IsLeast (diagFixedCost g T '' {h | (∀ i, 0 ≤ h i) ∧ ∑ i, h i ≤ 1}) 0 := by
  refine ⟨⟨0, by simp, by simp [diagFixedCost, LeanOptimization.Adaptive.diagFixedCost]⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  rw [diagFixedCost.eq_1]
  exact sum_nonneg fun _ _ => sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hh.1 i)

/-- The penalty suffers the same issue. On a single coordinate with
energy one, the unrestricted zero weight beats the proposed square root. -/
theorem unrestricted_diagPenalty_counterexample :
    let a : Unit → ℝ := fun _ => 1
    let r := fun i => Real.sqrt (a i)
    diagDualCost a 0 + (∑ _i : Unit, (0 : ℝ)) < diagDualCost a r + ∑ i, r i := by
  norm_num [diagDualCost, LeanOptimization.Adaptive.diagDualCost]

/-- One step of the explicit square-root update on [0,1] with unit
gradient and step size one. The learner pays one against a comparator
with loss zero, while the unrestricted pseudoinverse benchmark is zero. -/
theorem unrestricted_diagRegret_counterexample :
    let K := Set.Icc (0 : Unit → ℝ) 1
    let x := fun t : ℕ => if t = 0 then (1 : Unit → ℝ) else 0
    let g := fun _ : ℕ => (1 : Unit → ℝ)
    let f := fun (_ : ℕ) (z : Unit → ℝ) => z ()
    let u : Unit → ℝ := 0
    let m := sInf (diagFixedCost g 1 '' {h | (∀ i, 0 ≤ h i) ∧ ∑ i, h i ≤ 1})
    Convex ℝ K ∧ IsDiagRun K 1 1 x g ∧ u ∈ K ∧
      (∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ 1) ∧
      (∀ t < (1 : ℕ), ∀ z ∈ K, f t (x t) + ∑ i, g t i * (z i - x t i) ≤ f t z) ∧
      Real.sqrt 2 * 1 * Real.sqrt m < ∑ t ∈ range 1, (f t (x t) - f t u) := by
  dsimp only
  rw [(unrestricted_diagFixedCost_least _ _).csInf_eq]
  refine ⟨convex_Icc _ _, ⟨?_, ?_⟩, by simp [Set.mem_Icc], ?_, ?_, by norm_num⟩
  · intro t _
    split <;> simp [Set.mem_Icc]
  · intro t ht z _
    have ht0 : t = 0 := by omega
    subst t
    norm_num [diagDistSq, diagStep, diagScale, LeanOptimization.Adaptive.diagDistSq,
      LeanOptimization.Adaptive.diagStep, LeanOptimization.Adaptive.diagScale]
    positivity
  · intro a ha b hb i
    rw [abs_le]
    have ha' : 0 ≤ a i ∧ a i ≤ 1 := ⟨ha.1 i, ha.2 i⟩
    have hb' : 0 ≤ b i ∧ b i ≤ 1 := ⟨hb.1 i, hb.2 i⟩
    constructor <;> linarith
  · intro t _ z _
    simp

variable {K : Set (ι → ℝ)} {D : ℝ} {T : ℕ} {x g : ℕ → ι → ℝ}
  {f : ℕ → (ι → ℝ) → ℝ} {u : ι → ℝ}

/-- The fixed-metric form of the diagonal estimate in Theorem 5.12
with the step size used in its proof. -/
theorem IsDiagRun.regret_le_optimal (run : IsDiagRun K (D / Real.sqrt 2) T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ Real.sqrt 2 * D * Real.sqrt (diagFixedMinimum g T) := by
  rw [sqrt_diagFixedMinimum]
  exact run.regret_le_tuned hK hD hd hu hsub

/-- Fixed-metric estimate at the diameter step size in the statement. -/
theorem IsDiagRun.regret_le_optimal_diameter (run : IsDiagRun K D T x g)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * D * Real.sqrt (diagFixedMinimum g T) := by
  rw [sqrt_diagFixedMinimum]
  exact run.regret_le_diameter hK hD hd hu hsub

end LeanOCO.Chapter05
