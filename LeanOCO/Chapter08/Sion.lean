module

public import LeanOCO.Basic
public import Mathlib.Topology.Sion
public import Mathlib.Topology.Order.Compact

/-!
# Chapter 8, Exercise 2. Convex-concave minimax

Mathlib's Sion theorem gives an attained saddle point. The nested
optimization identity follows by bounding each side by its payoff.
-/

@[expose] public section

namespace LeanOCO.Chapter08

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}

/-- Exercise 2, with attainment. Only continuity on the feasible product
is needed. The ambient normed spaces can have different dimensions. -/
theorem convex_concave_saddle (nx : X.Nonempty) (ny : Y.Nonempty)
    (kx : IsCompact X) (ky : IsCompact Y) (cx : Convex ℝ X) (cy : Convex ℝ Y)
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hrow : ∀ y ∈ Y, ConvexOn ℝ X (fun x => f x y))
    (hcol : ∀ x ∈ X, ConcaveOn ℝ Y (fun y => f x y)) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b := by
  have hr (y) (hy : y ∈ Y) : ContinuousOn (fun x => f x y) X :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx,hy⟩)
  have hc (x) (hx : x ∈ X) : ContinuousOn (fun y => f x y) Y :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx,hy⟩)
  exact Sion.exists_isSaddlePointOn (f := f) nx cx kx
    (fun y hy => (hr y hy).lowerSemicontinuousOn)
    (fun y hy => (hrow y hy).quasiconvexOn) cy ny ky
    (fun x hx => (hc x hx).upperSemicontinuousOn)
    (fun x hx => (hcol x hx).quasiconcaveOn)

/-- Exercise 2 in the nested optimization form printed in the book. -/
theorem convex_concave_minimax (nx : X.Nonempty) (ny : Y.Nonempty)
    (kx : IsCompact X) (ky : IsCompact Y) (cx : Convex ℝ X) (cy : Convex ℝ Y)
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hrow : ∀ y ∈ Y, ConvexOn ℝ X (fun x => f x y))
    (hcol : ∀ x ∈ X, ConcaveOn ℝ Y (fun y => f x y)) :
    (⨅ x : X, ⨆ y : Y, f x y) = (⨆ y : Y, ⨅ x : X, f x y) := by
  obtain ⟨a,ha,b,hb,hs⟩ := convex_concave_saddle nx ny kx ky cx cy hf hrow hcol
  let A : X := ⟨a,ha⟩
  let B : Y := ⟨b,hb⟩
  let : Nonempty X := ⟨A⟩
  let : Nonempty Y := ⟨B⟩
  obtain ⟨u,hu⟩ := (kx.prod ky).bddAbove_image hf
  obtain ⟨l,hl⟩ := (kx.prod ky).bddBelow_image hf
  have upperBound (x : X) (y : Y) : f x y ≤ u :=
    hu ⟨(x.val,y.val), ⟨x.2,y.2⟩, rfl⟩
  have lowerBound (x : X) (y : Y) : l ≤ f x y :=
    hl ⟨(x.val,y.val), ⟨x.2,y.2⟩, rfl⟩
  have lower (x : X) : f a b ≤ ⨆ y : Y, f x y := by
    refine (hs x x.2 b hb).trans (le_ciSup (f := fun y : Y => f x y) ?_ B)
    exact ⟨u, Set.forall_mem_range.mpr (upperBound x)⟩
  have upper (y : Y) : (⨅ x : X, f x y) ≤ f a b := by
    refine le_trans (ciInf_le (f := fun x : X => f x y) ?_ A) (hs a ha y y.2)
    exact ⟨l, Set.forall_mem_range.mpr fun x => lowerBound x y⟩
  calc
    _ = f a b := le_antisymm
      ((ciInf_le ⟨f a b, Set.forall_mem_range.mpr lower⟩ A).trans
        (ciSup_le fun y => hs a ha y y.2))
      (le_ciInf lower)
    _ = _ := le_antisymm
      ((le_ciInf fun x : X => hs x x.2 b hb).trans
        (le_ciSup ⟨f a b, Set.forall_mem_range.mpr upper⟩ B))
      (ciSup_le upper)

end LeanOCO.Chapter08
