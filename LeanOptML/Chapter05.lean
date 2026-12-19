module

public import LeanOptimization.Regularization.Mirror
public import LeanOCO.Chapter01.Majority
public import LeanOCO.Chapter02.Projection
public import LeanOCO.Chapter05.Equivalence
public import LeanOCO.Chapter05.MirrorDescent
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Optimization for Machine Learning · Chapter 5

The experts, the Bregman divergence, and both mirror descent algorithms
are shared with LeanOCO. For Theorem 5.7, we derive the projection
inequality at the actual iterates. In particular there is no requirement
that the regularizer have a derivative at a boundary comparator.
-/

@[expose] public section

namespace LeanOptML.Chapter05

/- Theorem 5.1, Theorem 5.2, Lemmas 5.3 and 5.4, and Theorem 5.5.
Here the randomized prediction is represented by its expected loss
against a fixed loss table. The deterministic bound is strict when
there are at least two experts. -/
export LeanOCO.Chapter01
  (deterministic_lower_bound expert_guarantees weighted_majority rwm hedge)

/- Definition 5.6 and Algorithms 7-8. The equivalence with linearized
RFTL holds for lazy OMD. The final declaration is the simplex result
for the exponential weights update, including boundary comparators. -/
export LeanOCO.Chapter05
  (bregman IsRFTLRun IsAgileOMDRun IsLazyOMDRun lazyOMDRun_iff_rftlRun eg_regret_le_tuned)

open Finset
open LeanOCO.Chapter05 (bregman_nonneg bregman_three_point bregman_self)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set E} {R : E → ℝ} {dR : E → E} {η : ℝ} {T : ℕ}
    {x y g : ℕ → E} {f : ℕ → E → ℝ} {u : E}

/-- A Bregman projection requires differentiability of R only at the
point of projection for the first-order condition. -/
theorem projection_optimality {a b : E} (hK : Convex ℝ K) (ha : a ∈ K)
    (hd : HasGradientAt R (dR a) a)
    (hp : ∀ z ∈ K, bregman R dR a b ≤ bregman R dR z b) (hu : u ∈ K) :
    0 ≤ inner ℝ (dR a - dR b) (u - a) := by
  exact LeanOptimization.stationary_of_gradient (v := dR) (b := b) hK ha hd hp hu

/-- One step of the agile update, with a possibly nonsmooth comparator. -/
theorem agile_step (run : IsAgileOMDRun K R dR η T x y g)
    (hK : Convex ℝ K) {t : ℕ} (ht : t < T)
    (hd : HasGradientAt R (dR (x (t+1))) (x (t+1))) (hu : u ∈ K) :
    η * inner ℝ (g t) (x (t+1) - u) ≤
      bregman R dR u (x t) - bregman R dR u (x (t+1)) -
        bregman R dR (x (t+1)) (x t) := by
  have hp := projection_optimality hK (run.mem (t+1) ht) hd (run.proj (t+1) ht) hu
  rw [run.step t ht] at hp
  exact LeanOptimization.mirror_step R hp

/-- Theorem 5.7. The local norm of the **actual displacement** is d t,
and its dual bounds the pairing by G t times d t. The Taylor bound uses
B(x_t,x_{t+1}), in this order. The supporting inequalities are needed
only at the plays, including the final projection. -/
theorem agile_regret (run : IsAgileOMDRun K R dR η T x y g)
    (hη : 0 < η) (hK : Convex ℝ K)
    (hd : ∀ t ≤ T, HasGradientAt R (dR (x t)) (x t))
    (hs : ∀ t ≤ T, ∀ z ∈ K, R (x t) + inner ℝ (dR (x t)) (z - x t) ≤ R z)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    {d G : ℕ → ℝ}
    (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G t * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x t) (x (t+1))) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (R u - R (x 0)) / η + 2 * η * ∑ t ∈ range T, G t ^ 2 := by
  have r := LeanOptimization.MirrorRun.of_gradient (R := R) (v := dR) run.mem
    run.start run.step run.proj hK hd
  exact r.regret_reverse (R := R) hη hu (bregman_nonneg (hs T le_rfl _ hu))
    hsub hpair hcurv (fun t ht => bregman_nonneg (hs t ht.le _ (run.mem (t+1) ht)))

/-- The tuned bound following Theorem 5.7, with D the square root
of the range of the regularizer and G a uniform dual bound. -/
theorem agile_regret_tuned {D G : ℝ}
    (run : IsAgileOMDRun K R dR (D / (G * Real.sqrt (2 * T))) T x y g)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hK : Convex ℝ K)
    (hd : ∀ t ≤ T, HasGradientAt R (dR (x t)) (x t))
    (hs : ∀ t ≤ T, ∀ z ∈ K, R (x t) + inner ℝ (dR (x t)) (z - x t) ≤ R z)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hrange : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2)
    {d : ℕ → ℝ} (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x t) (x (t+1))) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * D * G * Real.sqrt (2 * T) := by
  have hroot : 0 < Real.sqrt (2 * (T : ℝ)) := by positivity
  have hη : 0 < D / (G * Real.sqrt (2 * T)) := by positivity
  refine (agile_regret run hη hK hd hs hu hsub (G := fun _ => G) hpair hcurv).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (hrange u hu _ (run.mem 0 (Nat.zero_le T))) hη.le) le_rfl).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2 * (T : ℝ) by positivity)]

end LeanOptML.Chapter05

