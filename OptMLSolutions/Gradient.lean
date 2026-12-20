module

public import OCOSolutions.Gradient
public import LeanOptimization.FirstOrder.Stochastic

@[expose] public section

/-! # Strong convexity and lower bounds
The OCO proofs supply the uniform-average bounds and the sign game.
The first round is indexed by zero. Expert losses below take values in {0,1}. -/
set_option autoImplicit false
noncomputable section
namespace OptMLSolutions.Gradient

open Finset LeanOCO.Chapter03

/-- 4.1. Finite distributions of entire trajectories, with unbiasedness only
conditional on the query. Apply the strongly convex regret bound to quadratic
surrogates centered at the iterates, then replace only the linear terms. -/
alias strongSGD := OCOSolutions.Gradient.strongSGD

/-- Optional weighted output, with linear weights and rate 2/(α(t+2)). -/
alias weightedSGD := LeanOptimization.linearAverage_expected_bound

section RandomWalk

/-- 4.3(a). Complement the fourth-moment estimate in the book library
with an upper bound, by averaging a pointwise quadratic majorant. -/
alias walk_estimates := OCOSolutions.Gradient.walk_estimates

/-- 4.3(b). Encode a distribution (p, 1-p) by its signed imbalance. -/
def expertPlay (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) : IntervalPlayer 2 :=
  OCOSolutions.Gradient.expertPlay p

theorem expertLoss (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (s : List Bool) (b : Bool) :
    signCost 1 b (expertPlay p s) =
      (p s : ℝ) * coin b + (1 - (p s : ℝ)) * (-coin b) :=
  OCOSolutions.Gradient.expertLoss p s b

theorem experts_regret (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (T : ℕ) :
    signMean T (intervalRegret 1 (expertPlay p)) = signMean T (fun s => |walk s|) :=
  OCOSolutions.Gradient.experts_regret p T

/-- Normalization of the two sign losses to complementary binary losses. -/
def binaryCost (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (s : List Bool) (b : Bool) : ℝ :=
  (p s : ℝ) * ((1 + coin b) / 2) + (1 - (p s : ℝ)) * ((1 - coin b) / 2)

def binaryLoss (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) : List Bool → ℝ
  | [] => 0
  | b :: s => binaryCost p s b + binaryLoss p s

theorem binaryLoss_eq (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (s : List Bool) :
    binaryLoss p s = (s.length + playerLoss 1 (expertPlay p) s) / 2 := by
  induction s with
  | nil => simp [binaryLoss,playerLoss]
  | cons b s ih =>
    rw [binaryLoss, ih, playerLoss, expertLoss, binaryCost, List.length_cons]
    push_cast
    ring

/-- The better expert has loss (T - |walk|)/2. -/
theorem best_binary (s : List Bool) :
    min (((s.length : ℝ) + walk s) / 2) (((s.length : ℝ) - walk s) / 2) =
      (s.length - |walk s|) / 2 := by
  rcases le_total 0 (walk s) with h|h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]
    ring

/-- 4.3(b). The exact expected regret equals half the mean absolute walk. -/
theorem binary_regret (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (T : ℕ) :
    signMean T (fun s => binaryLoss p s -
      min (((s.length : ℝ) + walk s) / 2) (((s.length : ℝ) - walk s) / 2)) =
        (1/2 : ℝ) * signMean T (fun s => |walk s|) := by
  rw [← experts_regret p, ← signMean_mul]
  congr 1
  funext s
  rw [binaryLoss_eq, best_binary, intervalRegret_eq]
  ring

/-- 4.3(b,c). A single sequence works in expectation over a finite seed
distribution. Specializing to an interval of length 2 and G=1 gives the
experts construction via expertPlay. Any diameter D is realized in 1D. -/
alias oblivious_lower_bound := OCOSolutions.Gradient.oblivious_lower_bound

end RandomWalk

/-- 4.1 on a general probability space. The assumptions on integrability
concern only the output and the scalar errors tested in the proof. -/
alias strongSGD_measure := OCOSolutions.Gradient.strongSGD_measure

section Diameter

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {a b v : E} {D G : ℝ}

/-- 4.3(c). Project onto the diameter axis, recentered at its midpoint. -/
def axis (D : ℝ) (b v x : E) := OCOSolutions.Gradient.axis D b v x

theorem axis_ends (hv : ‖v‖ = 1) (hab : a - b = D • v) :
    axis D b v a = D/2 ∧ axis D b v b = -(D/2) :=
  OCOSolutions.Gradient.axis_ends hv hab

theorem axis_range (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    {x : E} (hx : x ∈ K) :
    axis D b v x ∈ Set.Icc (-(D/2)) (D/2) :=
  OCOSolutions.Gradient.axis_range ha hb hd hv hab hx

alias diameter_direction := OCOSolutions.Gradient.diameter_direction

theorem axis_gradient [CompleteSpace E] (D : ℝ) (b : E)
    (hG : 0 ≤ G) (hv : ‖v‖ = 1) (q : Bool) (x : E) :
    ‖gradient (fun y => signCost G q (axis D b v y)) x‖ = G :=
  OCOSolutions.Gradient.axis_gradient D b hG hv q x

theorem axis_convex (D G : ℝ) (b v : E) (q : Bool) :
    ConvexOn ℝ Set.univ (fun y => signCost G q (axis D b v y)) :=
  OCOSolutions.Gradient.axis_convex D G b v q

def onAxis (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    (A : List Bool → ↥K) : IntervalPlayer D :=
  OCOSolutions.Gradient.onAxis ha hb hd hv hab A

/-- The better endpoint attains the interval optimum in the original domain. -/
theorem best_axis (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    (hG : 0 ≤ G) (s : List Bool) :
    ∃ z ∈ K, axis D b v z = bestEndpoint D s ∧
      IsMinOn (fun x => fixedLoss G s (axis D b v x)) K z :=
  OCOSolutions.Gradient.best_axis ha hb hd hv hab hG s

/-- The same fixed sequence works in expectation over any independent
random seed, assuming measurability and integrability of terminal regret. -/
theorem diameter_regret {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    (hG : 0 ≤ G) (A : Ω → List Bool → ↥K) (T : ℕ)
    (hi : ∀ s : List Bool, s.length = T →
      Integrable (fun ω => intervalRegret G (onAxis ha hb hd hv hab (A ω)) s) P) :
    ∃ s : List Bool, s.length = T ∧ ∃ z ∈ K,
      IsMinOn (fun x => fixedLoss G s (axis D b v x)) K z ∧
      D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      ∫ ω, playerLoss G (onAxis ha hb hd hv hab (A ω)) s -
        fixedLoss G s (axis D b v z) ∂P :=
  OCOSolutions.Gradient.diameter_regret ha hb hd hv hab hG A T hi

end Diameter

end OptMLSolutions.Gradient
