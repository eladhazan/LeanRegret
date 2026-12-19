module

public import LeanOCO.Chapter05.Bregman
public import LeanOCO.Chapter05.RFTL

/-!
# Lazy mirror descent and regularized follow the leader

Hazan, *Introduction to Online Convex Optimization*, §§5.3.1 and 5.4.1.
At each prefix both methods minimize the same objective up to an additive
constant. Equality of their sets of plays accounts for arbitrary ties.
For linear losses the sequence of gradients is common to both methods.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {R : E → ℝ} {dR : E → E} {g x y : ℕ → E} {η : ℝ} {T : ℕ}

private theorem lazy_iff :
    IsLazyOMDRun K R dR g x y η T ↔ LeanOptimization.LazyRun K R dR g x y η T :=
  ⟨fun r => ⟨r.positive, r.initial, r.step, r.mem, r.project⟩,
   fun r => ⟨r.positive, r.initial, r.step, r.mem, r.project⟩⟩

private theorem leader_iff :
    IsRFTLRun K R g x η T ↔ LeanOptimization.LeaderRun K R g x η T :=
  ⟨IsRFTLRun.leader, fun r => ⟨r.positive, r.mem, r.optimal⟩⟩

/-- Lemma 5.5 for complete runs of Algorithms 13 and 14. This version only
requires the dual updates to be attainable along the sequence at hand. -/
theorem lazyOMDRun_iff_rftlRun (h0 : dR (y 0) = 0)
    (hstep : ∀ s < T, dR (y (s + 1)) = dR (y s) - η • g s) :
    IsLazyOMDRun K R dR g x y η T ↔ IsRFTLRun K R g x η T := by
  rw [lazy_iff, leader_iff]
  exact LeanOptimization.lazy_iff_leader h0 hstep

theorem IsLazyOMDRun.toRFTL (run : IsLazyOMDRun K R dR g x y η T) :
    IsRFTLRun K R g x η T :=
  (lazyOMDRun_iff_rftlRun run.initial run.step).mp run

/-- If the gradient map is onto, every RFTL run admits auxiliary mirror
points. Only existence of preimages is needed, even for the initialization. -/
theorem exists_lazyOMDRun_iff_rftlRun (hsurj : Function.Surjective dR) :
    (∃ y, IsLazyOMDRun K R dR g x y η T) ↔ IsRFTLRun K R g x η T := by
  simp only [lazy_iff, leader_iff]
  exact LeanOptimization.exists_lazy_iff_leader fun _ _ => hsurj _

variable {f : ℕ → E → ℝ} {u : E} {p q : ℕ → E → ℝ}

/-- Theorem 5.2 transfers to the lazy variant via Lemma 5.5. -/
theorem IsLazyOMDRun.regret_le (run : IsLazyOMDRun K R dR g x y η T)
    (hK : Convex ℝ K) (geom : LocalGeometry R x p q T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * η * (∑ t ∈ range T, q t (g t) ^ 2) + (R u - R (x 0)) / η :=
  run.toRFTL.regret_le hK geom hu hsub

/-- §5.4.1. Lazy online gradient descent with the comparator's distance
to the center, without a uniform bound on the diameter or gradients. -/
theorem IsLazyOMDRun.regret_le_quadratic {c : E}
    (run : IsLazyOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) g x y η T)
    (hK : Convex ℝ K) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * η * (∑ t ∈ range T, ‖g t‖ ^ 2) + ‖u - c‖ ^ 2 / (2 * η) := by
  refine (run.regret_le hK (euclideanGeometry c x T) hu hsub).trans ?_
  rw [div_mul_eq_div_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_self _ (by positivity)) run.positive.le)

/-- The final bound in §5.4.1. Only the comparator needs to be within
distance `D` of the center. -/
theorem IsLazyOMDRun.regret_le_quadratic_tuned {c : E} {D G : ℝ}
    (run : IsLazyOMDRun K (fun w : E => ‖w - c‖ ^ 2 / 2) (fun w => w - c) g x y
      (D / (2 * G * Real.sqrt T)) T)
    (hK : Convex ℝ K) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ‖u - c‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * G * D * Real.sqrt T := by
  have hs : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 := by
    calc
      _ ≤ ∑ _t ∈ range T, G ^ 2 :=
        sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  refine (run.regret_le_quadratic hK hu hsub).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (by positivity))).trans ?_
  apply le_of_eq
  have hroot : 0 < Real.sqrt T := by positivity
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]

end LeanOCO.Chapter05
