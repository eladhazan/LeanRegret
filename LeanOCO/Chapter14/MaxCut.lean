module

public import LeanOCO.Basic

/-!
# From MAX-CUT to nonnegative quadratic maximization

Lemma 14.1 of Hazan, *Introduction to Online Convex Optimization*.
Store an undirected edge once, in either order. The reduction even works
if both orders occur and are counted as two parallel edges. Håstad's
complexity-theoretic hardness of MAX-CUT is an external input.
-/

@[expose] public section

namespace LeanOCO.Chapter14.MaxCut

open Finset

variable {V : Type*} (E : Finset (V × V))

/-- Each vertex is assigned one of the two sides of the cut. -/
def cutSize (s : V → Bool) : ℕ := (E.filter fun e => s e.1 ≠ s e.2).card

def InBox (x : V → ℝ) : Prop := ∀ i, |x i| ≤ 1

noncomputable def vertex (s : V → Bool) (i : V) : ℝ := if s i then 1 else -1

theorem vertex_mem (s : V → Bool) : InBox (vertex s) := by
  intro i
  cases h : s i <;> simp [vertex, h]

/-- The edge expansion of (14.1). -/
noncomputable def objective (x : V → ℝ) : ℝ :=
  ∑ e ∈ E, (1 - x e.1 * x e.2) / 2

theorem objective_nonneg {x : V → ℝ} (hx : InBox x) : 0 ≤ objective E x := by
  apply sum_nonneg
  intro e _
  have h : x e.1 * x e.2 ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (hx _) (hx _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact div_nonneg (sub_nonneg.mpr h) (by norm_num)

/-- At a vertex the quadratic counts exactly the crossing edges. -/
theorem objective_vertex (s : V → Bool) :
    objective E (vertex s) = (cutSize E s : ℝ) := by
  calc
    _ = ∑ e ∈ E, if s e.1 ≠ s e.2 then (1 : ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro e _
      cases hi : s e.1 <;> cases hj : s e.2 <;> norm_num [vertex, hi, hj]
    _ = _ := by rw [← sum_filter]; simp [cutSize]

variable [DecidableEq V]

/-- The two orientations together give the negative adjacency matrix. -/
noncomputable def oriented (i j : V) : ℝ := if (i,j) ∈ E then -1 else 0

noncomputable def adjacency (i j : V) : ℝ := oriented E i j + oriented E j i

section Matrix
variable [Fintype V]

/-- A quadratic specified by its constant and coefficient matrix, scaled as in (14.1). -/
noncomputable def quadratic (c : ℝ) (A : V → V → ℝ) (x : V → ℝ) : ℝ :=
  (c + ∑ i, ∑ j, x i * A i j * x j) / 4

private theorem oriented_sum (x : V → ℝ) :
    (∑ i, ∑ j, x i * oriented E i j * x j) = -∑ e ∈ E, x e.1 * x e.2 := by
  have hf : univ.filter (fun e => e ∈ E) = E := by ext; simp
  calc
    _ = ∑ e : V × V, if e ∈ E then -(x e.1 * x e.2) else 0 := by
      rw [Fintype.sum_prod_type]
      simp [oriented, mul_ite, ite_mul]
    _ = _ := by rw [← sum_filter, hf, sum_neg_distrib]

/-- Identity (14.1) on the entire box, with both occurrences of each edge included. -/
theorem quadratic_eq (x : V → ℝ) :
    quadratic (2 * E.card) (adjacency E) x = objective E x := by
  have ht : (∑ i, ∑ j, x i * oriented E j i * x j) = -∑ e ∈ E, x e.1 * x e.2 := by
    rw [sum_comm, ← oriented_sum E x]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  simp only [quadratic, adjacency, mul_add, add_mul, sum_add_distrib]
  rw [oriented_sum, ht, objective, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

end Matrix

/-- Round one coordinate by comparing the two endpoint values. -/
noncomputable def step (i : V) (x : V → ℝ) : V → ℝ :=
  if objective E (Function.update x i (-1)) ≤ objective E (Function.update x i 1)
  then Function.update x i 1 else Function.update x i (-1)

private theorem step_le (hl : ∀ e ∈ E, e.1 ≠ e.2) (i : V) {x : V → ℝ}
    (hx : InBox x) : objective E x ≤ objective E (step E i x) := by
  have ha : objective E x =
      (1 + x i) / 2 * objective E (Function.update x i 1) +
      (1 - x i) / 2 * objective E (Function.update x i (-1)) := by
    unfold objective
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro e he
    by_cases hj : e.1 = i
    · have hk : e.2 ≠ i := fun h => hl e he (hj.trans h.symm)
      simp [hj, hk]
      ring
    · by_cases hk : e.2 = i <;> simp [hj, hk] <;> ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hx i)
  rw [ha]
  unfold step
  split
  · rename_i h
    linarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h)]
  · rename_i h
    linarith only [mul_nonneg (show 0 ≤ 1 + x i by linarith)
      (sub_nonneg.mpr (le_of_not_ge h))]

/-- Each entry of the list costs one endpoint comparison. -/
noncomputable def sweep : List V → (V → ℝ) → (V → ℝ)
  | [] => id
  | i :: l => fun x => step E i (sweep l x)

theorem sweep_spec (hl : ∀ e ∈ E, e.1 ≠ e.2) (l : List V) {x : V → ℝ} (hx : InBox x) :
    InBox (sweep E l x) ∧ objective E x ≤ objective E (sweep E l x) ∧
      ∀ j ∈ l, sweep E l x j = 1 ∨ sweep E l x j = -1 := by
  induction l with
  | nil => exact ⟨hx, le_rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨hbox, hval, hsign⟩ := ih
    simp only [sweep]
    refine ⟨?_, hval.trans (step_le E hl i hbox), ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        unfold step
        split <;> simp
      · unfold step
        split <;> simpa [h] using hbox j
    · intro j hj
      by_cases h : j = i
      · subst j
        unfold step
        split <;> simp
      · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left h
        unfold step
        split <;> simpa [h] using hsign j hj'

/-- A trace counting comparisons of the two endpoint objectives. -/
inductive EndpointSteps (x : V → ℝ) : ℕ → (V → ℝ) → Prop
  | start : EndpointSteps x 0 x
  | next {n : ℕ} {y : V → ℝ} (i : V) :
      EndpointSteps x n y → EndpointSteps x (n+1) (step E i y)

variable [Fintype V]

/-- Visit each coordinate exactly once and take the side indicated by its sign. -/
noncomputable def roundedCut (x : V → ℝ) (i : V) : Bool :=
  decide (sweep E univ.toList x i = 1)

/-- The returned vertex is reached in exactly one comparison per coordinate. -/
theorem round_spec (hl : ∀ e ∈ E, e.1 ≠ e.2) {x : V → ℝ} (hx : InBox x) :
    EndpointSteps E x (Fintype.card V) (vertex (roundedCut E x)) ∧
      objective E x ≤ (cutSize E (roundedCut E x) : ℝ) := by
  obtain ⟨_, hval, hsign⟩ := sweep_spec E hl univ.toList hx
  have hv : vertex (roundedCut E x) = sweep E univ.toList x := by
    funext i
    rcases hsign i (by simp) with hi | hi <;> norm_num [vertex, roundedCut, hi]
  have count (l : List V) : EndpointSteps E x l.length (sweep E l x) := by
    induction l with
    | nil => exact .start
    | cons i l ih => exact .next i ih
  rw [← objective_vertex, hv]
  exact ⟨by simpa using count univ.toList, hval⟩

theorem round_bound (hl : ∀ e ∈ E, e.1 ≠ e.2) {x : V → ℝ} (hx : InBox x) :
    objective E x ≤ (cutSize E (roundedCut E x) : ℝ) :=
  (round_spec E hl hx).2

/-- The continuous and discrete maxima are attained and equal. -/
theorem equal_optima (hl : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ m : ℝ, IsGreatest (Set.range fun s => (cutSize E s : ℝ)) m ∧
      IsGreatest (objective E '' {x | InBox x}) m := by
  obtain ⟨s, _, hs⟩ := exists_max_image univ (fun s => (cutSize E s : ℝ)) univ_nonempty
  refine ⟨_, ⟨⟨s, rfl⟩, ?_⟩, ⟨⟨vertex s, vertex_mem s, objective_vertex E s⟩, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩
    exact hs t (mem_univ _)
  · rintro _ ⟨x, hx, rfl⟩
    exact (round_bound E hl hx).trans (hs _ (mem_univ _))

/-- Pointwise transfer. Only the approximation at this particular graph is needed. -/
theorem approximate_cut (hl : ∀ e ∈ E, e.1 ≠ e.2) (ρ : ℝ) {x : V → ℝ} (hx : InBox x)
    (happ : ∀ y, InBox y → ρ * quadratic (2 * E.card) (adjacency E) y ≤
      quadratic (2 * E.card) (adjacency E) x) :
    ∀ s, ρ * (cutSize E s : ℝ) ≤ (cutSize E (roundedCut E x) : ℝ) := by
  intro s
  have h := happ (vertex s) (vertex_mem s)
  rw [quadratic_eq, quadratic_eq, objective_vertex] at h
  exact h.trans (round_bound E hl hx)

/-- Lemma 14.1, approximation-preserving reduction. Apply with ρ = 16/17 + ε.
One call to a solver for nonnegative quadratics and a sweep of |V| coordinates
produce a cut with the same approximation factor against every cut. -/
theorem reduction (hl : ∀ e ∈ E, e.1 ≠ e.2) (ρ : ℝ)
    (solve : ℝ → (V → V → ℝ) → (V → ℝ))
    (hs : ∀ c A, (∀ x, InBox x → 0 ≤ quadratic c A x) →
      InBox (solve c A) ∧ ∀ y, InBox y → ρ * quadratic c A y ≤ quadratic c A (solve c A)) :
    ∀ s, ρ * (cutSize E s : ℝ) ≤
      (cutSize E (roundedCut E (solve (2 * E.card) (adjacency E))) : ℝ) := by
  obtain ⟨hx, happ⟩ := hs (2 * E.card) (adjacency E)
    (fun _ h => by rw [quadratic_eq]; exact objective_nonneg E h)
  exact approximate_cut E hl ρ hx happ

/-- Algorithms for instances of arbitrary finite dimension. -/
abbrev BoxAlgorithm := (d : ℕ) → ℝ → (Fin d → Fin d → ℝ) → Fin d → ℝ
abbrev CutAlgorithm := (d : ℕ) → Finset (Fin d × Fin d) → Fin d → Bool

noncomputable def toCut (q : BoxAlgorithm) : CutAlgorithm :=
  fun d F => roundedCut F (q d (2 * F.card) (adjacency F))

/-- Only the graph instances (14.1) are tested, all with integer data.
Nonnegativity follows from `quadratic_eq` and `objective_nonneg`. -/
def BoxGuarantee (ρ : ℝ) (q : BoxAlgorithm) : Prop :=
  ∀ d (F : Finset (Fin d × Fin d)), (∀ e ∈ F, e.1 < e.2) →
    let x := q d (2 * F.card) (adjacency F)
    let f := quadratic (2 * F.card) (adjacency F)
    InBox x ∧ ∀ y, InBox y → ρ * f y ≤ f x

/-- Simple graphs are encoded with the smaller endpoint first. -/
def CutGuarantee (ρ : ℝ) (a : CutAlgorithm) : Prop :=
  ∀ d (F : Finset (Fin d × Fin d)), (∀ e ∈ F, e.1 < e.2) →
    ∀ s, ρ * (cutSize F s : ℝ) ≤ (cutSize F (a d F) : ℝ)

/-- Contrapositive at the threshold of Lemma 14.1. The algorithm classes and
their closure under the explicit transformation keep the cost model external.
For polynomial-time classes, the impossibility premise uses the MAX-CUT
hardness theorem and P ≠ NP. -/
theorem hardness_transfer (boxes : Set BoxAlgorithm) (cuts : Set CutAlgorithm)
    (closed : ∀ q ∈ boxes, toCut q ∈ cuts)
    (hard : ∀ ε : ℝ, 0 < ε → ε < 1/17 →
      ¬ ∃ a ∈ cuts, CutGuarantee (16/17 + ε) a) (ε : ℝ) (hε : 0 < ε) (hu : ε < 1/17) :
    ¬ ∃ q ∈ boxes, BoxGuarantee (16/17 + ε) q := by
  rintro ⟨q, hq, hsolve⟩
  refine hard ε hε hu ⟨toCut q, closed q hq, ?_⟩
  intro d F hF
  obtain ⟨hx, ha⟩ := hsolve d F hF
  exact approximate_cut F (fun e he => (hF e he).ne) _ hx ha

end LeanOCO.Chapter14.MaxCut
