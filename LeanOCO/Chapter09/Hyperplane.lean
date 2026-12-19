module

public import LeanOCO.Chapter02.Projection
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Finset.Option

/-!
# Compressing homogeneous classifiers

Chapter 9, Exercise 7. A sign tie counts as positive. We allow an improper
decoder as in Definition 9.8. In particular the zero vector predicts positive
everywhere. Helly's theorem selects at most d labeled examples that determine
the minimum-norm separator. Further sample points can pad the subset to d.
-/

@[expose] public section

namespace LeanOCO.Chapter09.Hyperplane

open LeanOCO.Chapter02 Finset Module

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At most d constraints certify the distance to a nonempty intersection.
The additional convex set in Helly's theorem is the open ball around zero. -/
theorem projection_support [FiniteDimensional ℝ E]
    {A : Z → Set E} (hc : ∀ z, Convex ℝ (A z)) {s : Finset Z} {u : E}
    (hu : IsProjection (⋂ z ∈ s, A z) 0 u) :
    ∃ t ⊆ s, t.card = min s.card (finrank ℝ E) ∧ IsProjection (⋂ z ∈ t, A z) 0 u := by
  classical
  let F : Option Z → Set E
    | none => Metric.ball 0 ‖u‖
    | some z => A z
  have hmu := hu.mem
  simp only [Set.mem_iInter] at hmu
  have hex : ∃ I : Finset (Option Z), I ⊆ s.insertNone ∧
      I.card ≤ finrank ℝ E + 1 ∧ ¬ (⋂ i ∈ I, F i).Nonempty := by
    by_contra hn
    have hne : (⋂ i ∈ s.insertNone, F i).Nonempty := by
      apply Convex.helly_theorem' (𝕜 := ℝ) (s := s.insertNone) (F := F)
      · intro i _
        cases i with
        | none => exact convex_ball _ _
        | some z => exact hc z
      · intro I hI hcard
        exact Classical.byContradiction fun h => hn ⟨I, hI, hcard, h⟩
    obtain ⟨v,hv⟩ := hne
    simp only [Set.mem_iInter] at hv
    have hvn : ‖v‖ < ‖u‖ := by
      simpa [F, Metric.mem_ball] using hv none none_mem_insertNone
    have hvA : v ∈ ⋂ z ∈ s, A z := by
      simp only [Set.mem_iInter]
      exact fun z hz => hv (some z) (some_mem_insertNone.mpr hz)
    exact hvn.not_ge (by simpa using hu.minimizes v hvA)
  obtain ⟨I, hI, hcard, hdisj⟩ := hex
  have hn : none ∈ I := by
    by_contra habs
    apply hdisj
    refine ⟨u, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    cases i with
    | none => exact False.elim (habs hi)
    | some z => exact hmu z (some_mem_insertNone.mp (hI hi))
  have hs : I.eraseNone ⊆ s := fun _ hz =>
    some_mem_insertNone.mp (hI (mem_eraseNone.mp hz))
  have hd : I.eraseNone.card ≤ finrank ℝ E := by
    rw [card_eraseNone_of_mem hn]
    omega
  obtain ⟨t, hit, hts, ht⟩ := exists_subsuperset_card_eq hs
    (le_min (card_le_card hs) hd) (min_le_left _ _)
  refine ⟨t, hts, ht, ?_, ?_⟩
  · simp only [Set.mem_iInter]
    exact fun z hz => hmu z (hts hz)
  · intro v hv
    simp only [Set.mem_iInter] at hv
    simp only [zero_sub, norm_neg]
    apply le_of_not_gt
    intro hlt
    apply hdisj
    refine ⟨v, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    cases i with
    | none => simpa [F, Metric.mem_ball] using hlt
    | some z => exact hv z (hit (mem_eraseNone.mpr hi))

variable (x : Z → E) (y : Z → Bool)

/-- Positives have a weak constraint. Negatives require margin one. -/
def constraint (z : Z) : Set E :=
  {w | (if y z = true then (0 : ℝ) else 1) ≤
    inner ℝ w (if y z = true then x z else -x z)}

theorem constraint_convex (z : Z) : Convex ℝ (constraint x y z) := by
  let c : ℝ := if y z = true then 0 else 1
  let v := if y z = true then x z else -x z
  intro u hu w hw a b ha hb hab
  change c ≤ inner ℝ u v at hu
  change c ≤ inner ℝ w v at hw
  change c ≤ inner ℝ (a • u + b • w) v
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact le_trans (by rw [← add_mul, hab, one_mul] : c ≤ a * c + b * c)
    (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hw hb))

theorem constraint_closed (z : Z) : IsClosed (constraint x y z) := by
  unfold constraint
  exact isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- Scale one realizing vector by a single factor for all negative examples. -/
theorem feasible {s : Finset Z} {w : E}
    (hw : ∀ z ∈ s, y z = true ↔ 0 ≤ inner ℝ w (x z)) :
    (⋂ z ∈ s, constraint x y z).Nonempty := by
  classical
  by_cases hs : s.Nonempty
  · let g (z : Z) : ℝ := if y z = true then 1 else -inner ℝ w (x z)
    have hg (z : Z) (hz : z ∈ s) : 0 < g z := by
      by_cases hy : y z = true
      · simp [g, hy]
      · simpa [g, hy] using lt_of_not_ge (mt (hw z hz).mpr hy)
    obtain ⟨i, hi, hm⟩ := s.exists_min_image g hs
    have hp := hg i hi
    refine ⟨(g i)⁻¹ • w, ?_⟩
    simp only [Set.mem_iInter]
    intro z hz
    by_cases hy : y z = true
    · simp only [constraint, Set.mem_ofPred_eq, hy, ↓reduceIte, real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr hp.le) ((hw z hz).mp hy)
    · have h := mul_le_mul_of_nonneg_left (hm z hz) (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at h
      simp [constraint, hy, real_inner_smul_left, inner_neg_right]
      simpa [g, hy] using h
  · refine ⟨0, ?_⟩
    simp only [Set.mem_iInter]
    exact fun z hz => False.elim (hs ⟨z,hz⟩)

variable [CompleteSpace E]

/-- The decoder uses only the labeled examples in its argument. -/
noncomputable def decode (t : Finset Z) : E := by
  classical
  exact if h : (⋂ z ∈ t, constraint x y z).Nonempty then
    projection h (isClosed_iInter fun z => isClosed_iInter fun _ => constraint_closed x y z)
      (convex_iInter fun z => convex_iInter fun _ => constraint_convex x y z) 0
    else 0

/-- Exercise 7. Take Z to be labeled examples with feature and label maps x
and y, or sample indices for a training tuple. A realizable sample admits
a subset of size min(T,d) whose decoding is correct on the whole sample. -/
theorem hyperplane_compression [FiniteDimensional ℝ E] {s : Finset Z} {w : E}
    (hw : ∀ z ∈ s, y z = true ↔ 0 ≤ inner ℝ w (x z)) :
    ∃ t ⊆ s, t.card = min s.card (finrank ℝ E) ∧
      ∀ z ∈ s, y z = true ↔ 0 ≤ inner ℝ (decode x y t) (x z) := by
  classical
  obtain ⟨u,hu⟩ := exists_projection (feasible x y hw)
    (isClosed_iInter fun z => isClosed_iInter fun _ => constraint_closed x y z)
    (convex_iInter fun z => convex_iInter fun _ => constraint_convex x y z) 0
  obtain ⟨t,ht,hn,hu'⟩ := projection_support (constraint_convex x y) hu
  have htne : (⋂ z ∈ t, constraint x y z).Nonempty := ⟨u,hu'.mem⟩
  have he : decode x y t = u := by
    unfold decode
    rw [dite_eq_left htne]
    exact (projection_spec _ _ _ _).unique hu'
      (convex_iInter fun z => convex_iInter fun _ => constraint_convex x y z)
  refine ⟨t, ht, hn, ?_⟩
  rw [he]
  have h := hu.mem
  simp only [Set.mem_iInter] at h
  intro z hz
  have hc := h z hz
  by_cases hy : y z = true
  · simpa [constraint, hy] using hc
  · simp [constraint, hy, inner_neg_right] at hc
    exact iff_of_false hy (by linarith)

end LeanOCO.Chapter09.Hyperplane
