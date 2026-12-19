module

public import LeanOptimization.Regularization.Geometry

/-!
# Mirror descent from variational inequalities

Only the played points appear in a run. Two constructors discharge the
variational inequalities from Bregman minimization, with different analytic
hypotheses. Both lead to the same pathwise regret decomposition.
-/

@[expose] public section

namespace LeanOptimization

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Agile mirror descent. A dual coordinate is required only at the iterates.
The initial play minimizes the regularizer in the first-order sense. -/
structure MirrorRun (K : Set E) (v : E → E) (η : ℝ) (T : ℕ)
    (x g : ℕ → E) : Prop where
  mem : ∀ t ≤ T, x t ∈ K
  initial : ∀ z ∈ K, 0 ≤ inner ℝ (v (x 0)) (z - x 0)
  step : ∀ t < T, ∀ z ∈ K,
    0 ≤ inner ℝ (v (x (t+1)) - (v (x t) - η • g t)) (z - x (t+1))

variable {K : Set E} {R : E → ℝ} {v : E → E} {η : ℝ} {T : ℕ}
    {x y g : ℕ → E} {u : E} {f : ℕ → E → ℝ} {d G : ℕ → ℝ}

/-- The auxiliary point may be infeasible and need not be unique. -/
theorem MirrorRun.of_auxiliary (hx : ∀ t ≤ T, x t ∈ K) (h0 : v (y 0) = 0)
    (hstep : ∀ t < T, v (y (t+1)) = v (x t) - η • g t)
    (hstat : ∀ t ≤ T, ∀ z ∈ K, 0 ≤ inner ℝ (v (x t) - v (y t)) (z - x t)) :
    MirrorRun K v η T x g := by
  refine ⟨hx, ?_, ?_⟩
  · simpa only [h0, sub_zero] using hstat 0 (Nat.zero_le T)
  · intro t ht
    rw [← hstep t ht]
    exact hstat (t+1) ht

/-- Continuous supports on the feasible set suffice in arbitrary real
inner product spaces. -/
theorem MirrorRun.of_support (hx : ∀ t ≤ T, x t ∈ K) (h0 : v (y 0) = 0)
    (hstep : ∀ t < T, v (y (t+1)) = v (x t) - η • g t)
    (hp : ∀ t ≤ T, ∀ z ∈ K, divergence R v (x t) (y t) ≤ divergence R v z (y t))
    (hK : Convex ℝ K) (hc : ContinuousOn v K)
    (hs : ∀ a ∈ K, ∀ z ∈ K, R a + inner ℝ (v a) (z - a) ≤ R z) :
    MirrorRun K v η T x g :=
  .of_auxiliary hx h0 hstep fun t ht _ hu =>
    stationary_of_support hK (hx t ht) (hc _ (hx t ht))
      (fun _ hz => hs _ hz _ (hx t ht)) (hp t ht) hu

/-- The gradient hypothesis concerns only the actual plays. -/
theorem MirrorRun.of_gradient [CompleteSpace E]
    (hx : ∀ t ≤ T, x t ∈ K) (h0 : v (y 0) = 0)
    (hstep : ∀ t < T, v (y (t+1)) = v (x t) - η • g t)
    (hp : ∀ t ≤ T, ∀ z ∈ K, divergence R v (x t) (y t) ≤ divergence R v z (y t))
    (hK : Convex ℝ K) (hd : ∀ t ≤ T, HasGradientAt R (v (x t)) (x t)) :
    MirrorRun K v η T x g :=
  .of_auxiliary hx h0 hstep fun t ht _ hu =>
    stationary_of_gradient hK (hx t ht) (hd t ht) (hp t ht) hu

/-- Descent in the potential measured from a single comparator. -/
theorem mirror_step (R : E → ℝ) {a b w : E}
    (h : 0 ≤ inner ℝ (v b - (v a - η • w)) (u - b)) :
    η * inner ℝ w (b - u) ≤
      divergence R v u a - divergence R v u b - divergence R v b a := by
  rw [three_point, ← neg_sub u b, inner_neg_right]
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left] at h
  rw [inner_sub_left]
  linarith only [h]

/-- The movement cost can vary freely across rounds. It includes a rebate
equal to the forward divergence from the current play to its successor. -/
theorem MirrorRun.movement (run : MirrorRun K v η T x g) (hη : 0 < η)
    (hu : u ∈ K) (hterm : 0 ≤ divergence R v u (x T))
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    {c : ℕ → ℝ} (hc : ∀ t < T, η * inner ℝ (g t) (x t - x (t+1)) -
      divergence R v (x (t+1)) (x t) ≤ c t) :
    η * ∑ t ∈ range T, (f t (x t) - f t u) ≤ R u - R (x 0) + ∑ t ∈ range T, c t := by
  let Φ (t : ℕ) := divergence R v u (x t)
  have h (t : ℕ) (ht : t ∈ range T) :
      η * (f t (x t) - f t u) ≤ Φ t - Φ (t+1) + c t := by
    have j := mem_range.mp ht
    have hs := mirror_step R (run.step t j u hu)
    have hm := hc t j
    have hl := mul_le_mul_of_nonneg_left (hsub t j) hη.le
    rw [inner_sub_right] at hs hm hl
    unfold Φ
    linarith only [hs, hm, hl]
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_range_sub' Φ]
  exact add_le_add ((sub_le_self _ hterm).trans (sub_le_self _ (run.initial u hu))) le_rfl

/-- Direct curvature in the forward direction gives coefficient η/2. -/
theorem MirrorRun.regret_forward (run : MirrorRun K v η T x g) (hη : 0 < η)
    (hu : u ∈ K) (hterm : 0 ≤ divergence R v u (x T))
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hp : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G t * d t)
    (hc : ∀ t < T, d t ^ 2 / 2 ≤ divergence R v (x (t+1)) (x t)) :
    (∑ t ∈ range T, (f t (x t) - f t u)) ≤
      (R u - R (x 0)) / η + η / 2 * ∑ t ∈ range T, G t ^ 2 := by
  apply le_of_mul_le_mul_left _ hη
  conv_rhs => rw [mul_add, mul_div_cancel₀ _ hη.ne', ← mul_assoc, mul_sum]
  apply run.movement hη hu hterm hsub
  intro t ht
  linarith only [hc t ht, mul_le_mul_of_nonneg_left (hp t ht) hη.le,
    sq_nonneg (η * G t - d t)]

/-- Reverse curvature uses the previous play as a second comparator.
Nonnegativity of the forward divergence is needed only along the steps. -/
theorem MirrorRun.regret_reverse (run : MirrorRun K v η T x g) (hη : 0 < η)
    (hu : u ∈ K) (hterm : 0 ≤ divergence R v u (x T))
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hp : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G t * d t)
    (hc : ∀ t < T, d t ^ 2 / 2 ≤ divergence R v (x t) (x (t+1)))
    (hn : ∀ t < T, 0 ≤ divergence R v (x (t+1)) (x t)) :
    (∑ t ∈ range T, (f t (x t) - f t u)) ≤
      (R u - R (x 0)) / η + 2 * η * ∑ t ∈ range T, G t ^ 2 := by
  apply le_of_mul_le_mul_left _ hη
  conv_rhs => rw [mul_add, mul_div_cancel₀ _ hη.ne', ← mul_assoc, mul_sum]
  apply run.movement hη hu hterm hsub
  intro t ht
  have h := mirror_step R (run.step t ht _ (run.mem t ht.le))
  rw [divergence_self, ← neg_sub (x t) (x (t+1)), inner_neg_right] at h
  have hb := movement_bound hη (hp t ht) (by linarith only [h, hc t ht, hn t ht])
  linarith only [mul_le_mul_of_nonneg_left hb hη.le, hn t ht]

end LeanOptimization
