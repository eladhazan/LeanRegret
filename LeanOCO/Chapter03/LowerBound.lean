module

public import LeanOCO.Chapter03.RandomWalk
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A lower bound from independent linear losses

Hazan, *Introduction to Online Convex Optimization*, Theorem 3.2
(arXiv:1909.05207v3). A one-dimensional instance suffices. The two possible
losses have slopes `G` and `-G`, each chosen with probability one half in
every round. The domain is the interval of diameter `D` centered at zero.

The most recent sign is the head of the list. On `b :: s` the learner
plays `A s`, so it sees all past signs but cannot see the fresh sign `b`.
The same distribution works for every strategy. For a finite random seed
independent of the losses, one common sequence witnesses the lower bound
in expectation over the seed.
-/

@[expose] public section

namespace LeanOCO.Chapter03

/-- A causal strategy taking values in the feasible interval. -/
abbrev IntervalPlayer (D : ℝ) := List Bool → ↥(Set.Icc (-(D / 2)) (D / 2))

/-- The two possible cost functions of the stationary adversary. -/
noncomputable def signCost (G : ℝ) (b : Bool) (x : ℝ) : ℝ := G * coin b * x

variable {D G : ℝ}

theorem interval_diameter_le {x y : ℝ} (hx : x ∈ Set.Icc (-(D / 2)) (D / 2))
    (hy : y ∈ Set.Icc (-(D / 2)) (D / 2)) : ‖x - y‖ ≤ D := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

theorem signCost_convexOn (G : ℝ) (b : Bool) :
    ConvexOn ℝ Set.univ (signCost G b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c _ _ _
  simp only [signCost, smul_eq_mul]
  exact le_of_eq (by ring)

theorem signCost_hasGradientAt (G : ℝ) (b : Bool) (x : ℝ) :
    HasGradientAt (signCost G b) (G * coin b) x := by
  apply HasDerivAt.hasGradientAt'
  unfold signCost
  simpa only [mul_one] using! (hasDerivAt_id' x).const_mul (G * coin b)

theorem signCost_gradient_norm (hG : 0 ≤ G) (b : Bool) (x : ℝ) :
    ‖gradient (signCost G b) x‖ = G := by
  rw [(signCost_hasGradientAt G b x).gradient, Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
  cases b <;> simp [coin]

/-- Cumulative cost of a sequence of online decisions. -/
noncomputable def playerLoss (G : ℝ) (A : IntervalPlayer D) : List Bool → ℝ
  | [] => 0
  | b :: s => signCost G b (A s) + playerLoss G A s

/-- Cumulative cost at a fixed point in hindsight. -/
noncomputable def fixedLoss (G : ℝ) (s : List Bool) (u : ℝ) : ℝ :=
  G * walk s * u

theorem playerLoss_const (G : ℝ) (s : List Bool) (u : ↥(Set.Icc (-(D / 2)) (D / 2))) :
    playerLoss G (fun _ => u) s = fixedLoss G s u := by
  induction s with
  | nil => simp [playerLoss, fixedLoss, walk]
  | cons b s ih =>
    rw [playerLoss, ih]
    simp only [signCost, fixedLoss, walk]
    ring

/-- The better endpoint is opposite to the sum of the signs. -/
noncomputable def bestEndpoint (D : ℝ) (s : List Bool) : ℝ :=
  if 0 ≤ walk s then -(D / 2) else D / 2

theorem bestEndpoint_isMin (hD : 0 ≤ D) (hG : 0 ≤ G) (s : List Bool) :
    bestEndpoint D s ∈ Set.Icc (-(D / 2)) (D / 2) ∧
    IsMinOn (fixedLoss G s) (Set.Icc (-(D / 2)) (D / 2)) (bestEndpoint D s) := by
  have hd : -(D / 2) ≤ D / 2 := by linarith
  unfold bestEndpoint
  split
  next h => exact ⟨⟨le_rfl, hd⟩, fun _ hu => mul_le_mul_of_nonneg_left hu.1 (mul_nonneg hG h)⟩
  next h => exact ⟨⟨hd, le_rfl⟩, fun _ hu =>
    mul_le_mul_of_nonpos_left hu.2 (mul_nonpos_of_nonneg_of_nonpos hG (le_of_not_ge h))⟩

/-- Regret against the optimal fixed feasible action. -/
noncomputable def intervalRegret (G : ℝ) (A : IntervalPlayer D) (s : List Bool) : ℝ :=
  playerLoss G A s - fixedLoss G s (bestEndpoint D s)

theorem intervalRegret_eq (G : ℝ) (A : IntervalPlayer D) (s : List Bool) :
    intervalRegret G A s = playerLoss G A s + D * G / 2 * |walk s| := by
  unfold intervalRegret fixedLoss bestEndpoint
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

/-- Conditioning on the past, the two fresh signs cancel exactly. -/
theorem signMean_playerLoss (G : ℝ) (A : IntervalPlayer D) (T : ℕ) :
    signMean T (playerLoss G A) = 0 := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [signMean_succ]
    refine Eq.trans ?_ ih
    congr 1
    funext s
    simp only [playerLoss, signCost, coin, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- Theorem 3.2 for i.i.d. fair signs. The expected regret comes entirely
from the hindsight comparator. -/
theorem expected_regret_lower_bound (hD : 0 ≤ D) (hG : 0 ≤ G) (A : IntervalPlayer D) (T : ℕ) :
    D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤ signMean T (intervalRegret G A) := by
  rw [show intervalRegret G A = fun s => playerLoss G A s + D * G / 2 * |walk s|
      from funext (intervalRegret_eq G A), signMean_add, signMean_playerLoss, zero_add,
      signMean_mul]
  exact mul_le_mul_of_nonneg_left (signMean_walk_abs T) (by positivity)

/-- Theorem 3.2 in worst-case form. -/
theorem worst_case_regret_lower_bound (hD : 0 ≤ D) (hG : 0 ≤ G) (A : IntervalPlayer D) (T : ℕ) :
    ∃ s : List Bool, s.length = T ∧
      D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤ intervalRegret G A s := by
  obtain ⟨s, hs, hle⟩ := signMean_exists_ge (T := T) (intervalRegret G A)
  exact ⟨s, hs, (expected_regret_lower_bound hD hG A T).trans hle⟩

private theorem signMean_sum {ι : Type*} (T : ℕ) (I : Finset ι) (f : ι → List Bool → ℝ) :
    signMean T (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, signMean T (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [signMean_const]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi, signMean_add, ih]

/-- Finite randomized strategies also incur this expected regret when the seed
and the i.i.d. sequence of losses are independent. -/
theorem randomized_expected_regret_lower_bound {ι : Type*} [Fintype ι]
    (hD : 0 ≤ D) (hG : 0 ≤ G) (A : ι → IntervalPlayer D) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (T : ℕ) :
    D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      signMean T (fun s => ∑ i, p i * intervalRegret G (A i) s) := by
  rw [signMean_sum T Finset.univ (fun i s => p i * intervalRegret G (A i) s)]
  calc
    _ = ∑ i, p i * (D * G / 2 * (Real.sqrt T / Real.sqrt 3)) := by
      rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [signMean_mul]
      exact mul_le_mul_of_nonneg_left (expected_regret_lower_bound hD hG (A i) T) (hp i)

/-- The bad sequence is chosen *before* the learner's seed is drawn. -/
theorem randomized_regret_lower_bound {ι : Type*} [Fintype ι]
    (hD : 0 ≤ D) (hG : 0 ≤ G) (A : ι → IntervalPlayer D) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (T : ℕ) :
    ∃ s : List Bool, s.length = T ∧ D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      ∑ i, p i * intervalRegret G (A i) s := by
  obtain ⟨s, hs, hle⟩ := signMean_exists_ge (T := T)
    (fun s => ∑ i, p i * intervalRegret G (A i) s)
  exact ⟨s, hs, (randomized_expected_regret_lower_bound hD hG A p hp hsum T).trans hle⟩

end LeanOCO.Chapter03
