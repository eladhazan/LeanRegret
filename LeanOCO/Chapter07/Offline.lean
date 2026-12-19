module

public import LeanOptimization.FrankWolfe.ConditionalGradient
public import LeanOCO.Chapter07.OfflineRate
public import Lemmata.FrankWolfe.HilbertDefs
public import Lemmata.FrankWolfe.Proof.Calculus

/-!
# Algorithm 25 and Theorem 7.1

We use Lemmata's Hilbert-space iterates with the book's step sizes. Index
zero is the starting point. The estimate holds against any feasible point
after one or more updates. The first result needs the two first-order
inequalities only on the feasible region.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Lemmata.FrankWolfe.Hilbert
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : Set E} {oracle : E → E} {f : E → ℝ} {β D : ℝ} {x x₀ u : E}

/-- Algorithm 25, specialized to the schedule in Theorem 7.1. -/
noncomputable def conditionalGradient (oracle : E → E) (f : E → ℝ) (x₀ : E) : ℕ → E :=
  fwIterates oracle f (fun t _ => fwWeight t) x₀

theorem fwStep_mem (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hx : x ∈ K) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    fwStep oracle f x σ ∈ K :=
  LeanOptimization.FrankWolfe.step_mem hK hx (ho (∇ f x)).1 hσ

theorem conditionalGradient_mem (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hx : x₀ ∈ K) (t : ℕ) : conditionalGradient oracle f x₀ t ∈ K := by
  unfold conditionalGradient
  induction t with
  | zero => simpa only [fwIterates] using hx
  | succ t ih =>
    rw [fwIterates]
    exact fwStep_mem hK ho ih ⟨(fwWeight_pos t).le, fwWeight_le_one t⟩

/-- Equation (7.2), also allowing a zero step. -/
theorem fw_descent (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ a ∈ K, ∀ b ∈ K, f a + inner ℝ (∇ f a) (b - a) ≤ f b)
    (hs : ∀ a ∈ K, ∀ b ∈ K,
      f b ≤ f a + inner ℝ (∇ f a) (b - a) + β / 2 * ‖b - a‖ ^ 2)
    (hx : x ∈ K) (hu : u ∈ K) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    f (fwStep oracle f x σ) - f u ≤ (1 - σ) * (f x - f u) + β / 2 * D ^ 2 * σ ^ 2 :=
  LeanOptimization.FrankWolfe.descent_exact hσ.1 hβ
    (hd _ (ho (∇ f x)).1 _ hx) (hl x hx u hu)
    (hs x hx _ (fwStep_mem (f := f) hK ho hx hσ)) ((ho (∇ f x)).2 u hu)

/-- Theorem 7.1 with the two model inequalities restricted to K. -/
theorem conditionalGradient_rate_on (hK : Convex ℝ K)
    (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ a ∈ K, ∀ b ∈ K, f a + inner ℝ (∇ f a) (b - a) ≤ f b)
    (hs : ∀ a ∈ K, ∀ b ∈ K,
      f b ≤ f a + inner ℝ (∇ f a) (b - a) + β / 2 * ‖b - a‖ ^ 2)
    (hx : x₀ ∈ K) (hu : u ∈ K) {T : ℕ} (hT : 0 < T) :
    f (conditionalGradient oracle f x₀ T) - f u ≤ 2 * β * D ^ 2 / ((T : ℝ) + 1) := by
  have h := LeanOptimization.FrankWolfe.rate_on (grad := ∇ f) (H := 1)
    (x := conditionalGradient oracle f x₀) (oracle := oracle)
    hK ho hd hβ hl hs hx hu le_rfl hT (by
      intro t _
      rw [conditionalGradient, fwIterates, LeanOptimization.FrankWolfe.weight, mul_one]
      rfl)
  simpa only [mul_one] using h

/-- A calculus version using the convexity and smoothness lemmas of
Sebastian Pokutta's *Frank–Wolfe: the core*. -/
theorem conditionalGradient_rate (hK : Convex ℝ K) (ho : IsLinearMinimizationOracle K oracle)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hf : ConvexOn ℝ Set.univ f)
    {L : NNReal} (hs : Lemmata.FrankWolfe.IsSmooth f L)
    (hx : x₀ ∈ K) (hu : u ∈ K) {T : ℕ} (hT : 0 < T) :
    f (conditionalGradient oracle f x₀ T) - f u ≤ 2 * (L : ℝ) * D ^ 2 / ((T : ℝ) + 1) := by
  have hid (a b : E) : inner ℝ (∇ f a) b = fderiv ℝ f a b := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  refine conditionalGradient_rate_on hK ho hd L.coe_nonneg ?_ ?_ hx hu hT
  · intro a _ b _
    rw [hid]
    exact Lemmata.FrankWolfe.add_fderiv_le_of_convexOn hf hs.1 a b
  · intro a _ b _
    rw [hid]
    exact hs.le_quadratic a b

end LeanOCO.Chapter07
