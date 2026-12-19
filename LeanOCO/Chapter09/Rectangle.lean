module

public import LeanOCO.Chapter09.Compression
public import Mathlib.Data.Finset.Card

/-!
# Compression of axis-aligned rectangles

The four extreme positive examples suffice. We may pad their indices
with arbitrary distinct positions, since the decoder ignores negatives.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset
open scoped Classical

/-- A reversed interval represents the empty rectangle. -/
structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ

def Rectangle.contains (r : Rectangle) (x : ℝ × ℝ) : Prop :=
  r.left ≤ x.1 ∧ x.1 ≤ r.right ∧ r.bottom ≤ x.2 ∧ x.2 ≤ r.top

abbrev RectExample := (ℝ × ℝ) × Prop

/-- The box spanned by the positive examples, expressed as the
intersection of all closed rectangles covering them. -/
def rectangleHull (z : Set RectExample) (x : ℝ × ℝ) : Prop :=
  ∀ r : Rectangle, (∀ v ∈ z, v.2 → r.contains v.1) → r.contains x

variable {m : ℕ}

private theorem rectangle_support (s : Fin m → RectExample) :
    ∃ I : Finset (Fin m), I.card ≤ 4 ∧ ∃ r : Rectangle,
      (∀ i, (s i).2 → r.contains (s i).1) ∧
      ∀ q : Rectangle, (∀ i ∈ I, (s i).2 → q.contains (s i).1) →
        ∀ x, r.contains x → q.contains x := by
  let P := univ.filter (fun i => (s i).2)
  have mem (i : Fin m) : i ∈ P ↔ (s i).2 := by simp [P]
  by_cases hp : P.Nonempty
  · obtain ⟨a,ha,hl⟩ := exists_min_image P (fun i => (s i).1.1) hp
    obtain ⟨b,hb,hr⟩ := exists_max_image P (fun i => (s i).1.1) hp
    obtain ⟨c,hc,hd⟩ := exists_min_image P (fun i => (s i).1.2) hp
    obtain ⟨d,hd',hu⟩ := exists_max_image P (fun i => (s i).1.2) hp
    refine ⟨{a,b,c,d}, ?_, ⟨(s a).1.1, (s b).1.1, (s c).1.2, (s d).1.2⟩, ?_, ?_⟩
    · have h₁ := card_insert_le a ({b,c,d} : Finset (Fin m))
      have h₂ := card_insert_le b ({c,d} : Finset (Fin m))
      have h₃ := card_insert_le c ({d} : Finset (Fin m))
      have h₄ := card_singleton d
      omega
    · intro i hi
      have h := (mem i).mpr hi
      exact ⟨hl i h, hr i h, hd i h, hu i h⟩
    · intro q hq x hx
      have h₁ := hq a (by simp) ((mem a).mp ha)
      have h₂ := hq b (by simp) ((mem b).mp hb)
      have h₃ := hq c (by simp) ((mem c).mp hc)
      have h₄ := hq d (by simp) ((mem d).mp hd')
      exact ⟨h₁.1.trans hx.1, hx.2.1.trans h₂.2.1,
        h₃.2.2.1.trans hx.2.2.1, hx.2.2.2.trans h₄.2.2.2⟩
  · refine ⟨∅, by simp, ⟨1,0,0,0⟩, ?_, ?_⟩
    · exact fun i hi => (hp ⟨i, (mem i).mpr hi⟩).elim
    · intro q _ x hx
      exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1) (hx.1.trans hx.2.1)).elim

/-- Exercise 6. Four distinct positions suffice for every realizable
sample. The decoder sees only their labeled examples and yields the
same rectangle as the full sample, even when there are no positives. -/
theorem rectangle_compression (hm : 4 ≤ m) (s : Fin m → RectExample)
    (target : Rectangle) (ht : ∀ i, (s i).2 ↔ target.contains (s i).1) :
    ∃ I : Finset (Fin m), I.card = 4 ∧
      (∃ r : Rectangle, rectangleHull (s '' (I : Set (Fin m))) = r.contains) ∧
      ∀ i, rectangleHull (s '' (I : Set (Fin m))) (s i).1 ↔ (s i).2 := by
  obtain ⟨J,hJ,r,hr,hmin⟩ := rectangle_support s
  obtain ⟨I,hJI,_,hI⟩ := exists_subsuperset_card_eq (subset_univ J) hJ
    (by simpa using hm : 4 ≤ (univ : Finset (Fin m)).card)
  have he : rectangleHull (s '' (I : Set (Fin m))) = r.contains := by
    funext x
    apply propext
    constructor
    · intro hx
      apply hx r
      rintro _ ⟨i, _, rfl⟩
      exact hr i
    · intro hx q hq
      exact hmin q (fun i hi => hq (s i) ⟨i, hJI hi, rfl⟩) x hx
  refine ⟨I,hI,⟨r,he⟩,?_⟩
  rw [he]
  intro i
  exact ⟨fun h => (ht i).mpr
    (hmin target (fun j _ => (ht j).mp) _ h), hr i⟩

end LeanOCO.Chapter09
