module

public import LeanOCO.Chapter02.PolyakRates
public import Lemmata.FrankWolfe.Proof.Calculus

/-!
# Optimization for Machine Learning · Chapter 2

The same objective, subgradient selection and trajectory appear in every
rate. The update uses the optimal *value*, while the proofs compare with
an arbitrary minimizer. Index zero denotes initialization.
-/

@[expose] public section

namespace LeanOptML.Chapter02

open LeanOCO.Chapter02
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {x y z u x₀ : E} {f : E → ℝ} {g : E → E}
variable {α β G : ℝ} {T : ℕ}

/-- Theorem 2.1, with existence of a closest point supplied separately. -/
theorem projection_distance (hp : IsProjection K y x) (hK : Convex ℝ K)
    (hz : z ∈ K) : ‖x - z‖ ≤ ‖y - z‖ :=
  hp.norm_sub_le hK hz

/-- Theorem 2.2. The normal inequality uses the derivative at the minimizer. -/
theorem optimality [CompleteSpace E] {v : E} (hK : Convex ℝ K)
    (hx : x ∈ K) (hm : IsMinOn f K x) (hd : HasGradientAt f v x) (hy : y ∈ K) :
    0 ≤ inner ℝ v (y - x) :=
  first_order_optimality hK hx hm hd hy

/-- A Lipschitz derivative suffices for the one-sided upper model. -/
theorem upperModel_of_isSmooth [CompleteSpace E] {L : NNReal}
    (hs : Lemmata.FrankWolfe.IsSmooth f L) : UpperModel f (∇ f) (L : ℝ) := by
  intro a b
  have hid (v : E) : inner ℝ (∇ f a) v = fderiv ℝ f a v := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hid]
  exact hs.le_quadratic a b

/-- Lemma 2.3, parts (i) and (iv). No smoothness assumption. -/
theorem strong_comparisons (hc : LowerModel f g α) (ha : 0 < α)
    (hm : ∀ z, f u ≤ f z) (x : E) :
    α / 2 * ‖x - u‖ ^ 2 ≤ f x - f u ∧ f x - f u ≤ ‖g x‖ ^ 2 / (2 * α) :=
  ⟨hc.distance_le hm x, hc.gap_le_gradient ha x u⟩

/-- Lemma 2.3, parts (ii) and (iii). No convexity assumption. -/
theorem smooth_comparisons (hs : UpperModel f g β) (hb : 0 < β)
    (hm : ∀ z, f u ≤ f z) (x : E) :
    f x - f u ≤ β / 2 * ‖x - u‖ ^ 2 ∧ ‖g x‖ ^ 2 / (2 * β) ≤ f x - f u :=
  ⟨hs.gap_le_distance hb hm x, hs.gradient_le hb hm x⟩

/-- Algorithm 1. Once the value is optimal the trajectory stays put,
even if the chosen subgradient at that point is nonzero. -/
theorem step_at_optimum (he : f x = f u) :
    polyakStep f g (f u) x = x := by
  simp [polyakStep, he]

/-- Lemma 2.5. Setting α = 0 recovers the convex case. The factored
inequality is valid even when the subgradient vanishes. -/
theorem polyak_step (hc : LowerModel f g α) (ha : 0 ≤ α)
    (hm : ∀ z, f u ≤ f z) (x : E) :
    (f x - f u) * (f x - f u + α * ‖x - u‖ ^ 2) ≤
      ‖g x‖ ^ 2 * (‖x - u‖ ^ 2 - ‖polyakStep f g (f u) x - u‖ ^ 2) := by
  apply le_trans _ (hc.polyak_descent ha hm x)
  exact le_of_eq (by ring)

/-- Theorem 2.4. One index realizes the best value and satisfies every
applicable rate. No gradient bound is required in either smooth case. -/
theorem polyak_rates (hc : LowerModel f g 0) (hm : ∀ z, f u ≤ f z)
    (x₀ : E) (ht : 0 < T) :
    let p := polyak f g (f u) x₀
    ∃ i ≤ T, (∀ j ≤ T, f (p i) ≤ f (p j)) ∧
      (∀ G : ℝ, (∀ t < T, ‖g (p t)‖ ≤ G) →
        f (p i) - f u ≤ G * ‖x₀ - u‖ / Real.sqrt T) ∧
      (∀ β : ℝ, UpperModel f g β → 0 < β →
        f (p i) - f u ≤ 2 * β * ‖x₀ - u‖ ^ 2 / T) ∧
      (∀ α G : ℝ, LowerModel f g α → 0 < α → (∀ t < T, ‖g (p t)‖ ≤ G) →
        f (p i) - f u ≤ 3 * G ^ 2 / (α * T)) ∧
      (∀ α β : ℝ, LowerModel f g α → UpperModel f g β → 0 < α → α ≤ β →
        f (p i) - f u ≤ β * ‖x₀ - u‖ ^ 2 * (1 - α / β / 4) ^ T) := by
  intro p
  obtain ⟨i, hi, he⟩ := bestIterate_mem f p T
  refine ⟨i, hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [← he]
    exact bestIterate_le f p hj
  · intro G hg
    rw [← he]
    exact polyak_rate_general (x₀ := x₀) hc hm hg ht
  · intro β hs hb
    rw [← he]
    exact polyak_rate_smooth (x₀ := x₀) hc hm hs hb ht
  · intro α G hα ha hg
    rw [← he]
    exact polyak_rate_strong_reciprocal (x₀ := x₀) hα ha hm hg ht
  · intro α β hα hs ha hab
    have hb := ha.trans_le hab
    have hlast := polyak_last_le hα hs ha hab hm x₀ T
    have hn : 0 ≤ 1 - α / β / 4 := by
      have := (div_le_one hb).mpr hab
      linarith
    have hiT : f (p i) ≤ f (p T) := by
      rw [← he]
      exact bestIterate_le f p (le_refl T)
    exact (sub_le_sub hiT le_rfl).trans (hlast.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show β / 2 ≤ β by linarith) (sq_nonneg _)) (pow_nonneg hn _)))

end LeanOptML.Chapter02
