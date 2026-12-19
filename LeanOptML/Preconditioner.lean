module

public import LeanOptimization.SecondOrder.Preconditioned
public import LeanOptML.Chapter10

/-!
# Chapter 10 · From Hessian comparison to the fixed-preconditioner rate

For a fixed matrix P, integrate the directional bounds P/2 ≤ Hess f ≤ 2P
along line segments in the domain. The resulting models apply directly
to the update in Algorithm 15.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Set LeanOptimization

/-- A lower bound on the second derivative along a unit time interval
gives the quadratic lower bound at its right endpoint. -/
theorem chord_lower {F G : ℝ → ℝ} {r : ℝ}
    (hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ Icc (0:ℝ) 1, ∃ c, HasDerivAt G c t ∧ r ≤ c) :
    F 0 + G 0 + r/2 ≤ F 1 := by
  exact Preconditioned.chord_lower hF hG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f : E → ℝ} {g solve : E → E} {P : E →ₗ[ℝ] E}
    {x u : E} {T : ℕ}

/-- The Hessian bounds are given in quadratic-form order, evaluated on
the directions of all lines through each point of the domain. -/
structure HessianComparison (K : Set E) (f : E → ℝ) (g : E → E)
    (P : E →ₗ[ℝ] E) : Prop where
  convex : Convex ℝ K
  grad : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    HasDerivAt (fun s : ℝ => f (x + s • w)) (inner ℝ (g (x + t • w)) w) t
  hess : ∀ x w : E, ∀ t : ℝ, x + t • w ∈ K →
    ∃ c, HasDerivAt (fun s : ℝ => inner ℝ (g (x + s • w)) w) c t ∧
      inner ℝ (P w) w / 2 ≤ c ∧ c ≤ 2 * inner ℝ (P w) w

theorem HessianComparison.models (h : HessianComparison K f g P)
    {y : E} (hx : x ∈ K) (hy : y ∈ K) :
    f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x) / 4 ≤ f y ∧
    f y ≤ f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x) := by
  obtain ⟨hl, hu⟩ := Preconditioned.models (grad := g) (P := P) (f := f)
    (μ := 1/2) (L := 2) h.convex hx hy (h.grad x (y-x)) (by
      intro t ht
      obtain ⟨c, hc, hc₁, hc₂⟩ := h.hess _ _ t ht
      exact ⟨c, hc, by linarith only [hc₁], hc₂⟩)
  constructor <;> linarith only [hl,hu]

/-- Lemma 10.7 starting from the Hessian inequalities themselves.
It suffices for the inverse solve to be exact on gradients in K. -/
theorem preconditioned_hessian_rate (h : HessianComparison K f g P)
    (hu : u ∈ K) (hmin : ∀ a ∈ K, f u ≤ f a)
    (hpos : ∀ a, 0 ≤ inner ℝ (P a) a)
    (hs : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b))
    (hi : ∀ a ∈ K, P (solve (g a)) = g a)
    (hm : ∀ t ≤ T, preconditioned solve g x t ∈ K) :
    f (preconditioned solve g x T) - f u ≤ (f x - f u) * Real.exp (-(T:ℝ)/8) := by
  have m : FixedModel K f g solve P u := ⟨hu, hmin, hpos, hs, hi,
    fun _ ha _ hb => (h.models ha hb).1, fun _ ha _ hb => (h.models ha hb).2⟩
  exact preconditioned_rate m hm

end LeanOptML.Chapter10
