module

public import LeanOCO.Chapter09.Law

/-!
# No free lunch

Hazan, *Introduction to Online Convex Optimization*, Theorem 9.1.
Pair each target with the one that flips every label outside the sample.
The two inputs to the learner are identical. Its two test errors add
to at least the fraction of unobserved points.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [Nonempty X] {m : ℕ}

/-- The uniform data law on a nonempty finite domain. -/
noncomputable def uniform (X : Type*) [Fintype X] [Nonempty X] : Law X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- True classification error under a deterministic labeling of a uniform input. -/
noncomputable def error (C h : X → Bool) : ℝ := (uniform X).prob (fun x => h x ≠ C x)

/-- A predictor trained on exactly m labeled points, possibly with repetitions. -/
def train (A : (Fin m → X × Bool) → X → Bool) (C : X → Bool) (s : Fin m → X) : X → Bool :=
  A (fun i => (s i, C (s i)))

private noncomputable def toggle (s : Fin m → X) (C : X → Bool) (x : X) : Bool :=
  if x ∈ Set.range s then C x else !(C x)

omit [Fintype X] [Nonempty X] in
private theorem train_toggle (A : (Fin m → X × Bool) → X → Bool)
    (s : Fin m → X) (C : X → Bool) : train A (toggle s C) s = train A C s := by
  unfold train
  congr 1
  funext i
  simp [toggle]

private theorem toggle_gap (A : (Fin m → X × Bool) → X → Bool)
    (s : Fin m → X) (C : X → Bool) :
    1 - (m : ℝ) / Fintype.card X ≤
      error C (train A C s) + error (toggle s C) (train A (toggle s C) s) := by
  have hcard : ((uniform X).prob (fun x => x ∈ Set.range s)) ≤ (m : ℝ) / Fintype.card X := by
    have hc : #(univ.image s) ≤ m := card_image_le.trans_eq (by simp)
    let I := univ.image s
    have he (x : X) : x ∈ Set.range s ↔ x ∈ I := by simp [I, Set.mem_range]
    unfold Law.prob Law.avg
    simp only [uniform, ind, he, mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [show univ.filter (fun x => x ∈ I) = I by ext; simp, sum_const,
      nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have he := sub_le_sub_left hcard 1
  rw [← Law.prob_not] at he
  refine he.trans ?_
  rw [train_toggle]
  simp only [error, Law.prob, ← Law.avg_add]
  apply Law.avg_mono
  intro x
  by_cases hx : x ∈ Set.range s
  · by_cases h : train A C s x = C x <;> simp [ind, toggle, hx, h]
  · cases hh : train A C s x <;> cases hc : C x <;> simp [ind, toggle, hx, hc]

/-- Every m-sample learner fails in expectation for some labeling.
The lower bound approaches one half for a fixed sample size on larger domains. -/
theorem hard_concept (A : (Fin m → X × Bool) → X → Bool) :
    ∃ C : X → Bool, error C C = 0 ∧
      (1 - (m : ℝ) / Fintype.card X) / 2 ≤
        (iid (uniform X) m).avg (fun s => error C (train A C s)) := by
  let P := iid (uniform X) m
  let Q := uniform (X → Bool)
  let f := fun C s => error C (train A C s)
  let b := 1 - (m : ℝ) / Fintype.card X
  have hs (s : Fin m → X) : b / 2 ≤ Q.avg (fun C => f C s) := by
    have hi : Function.Involutive (toggle s) := by
      intro C
      funext x
      by_cases hx : x ∈ Set.range s <;> simp [toggle,hx]
    have he : Q.avg (fun C => f (toggle s C) s) = Q.avg (fun C => f C s) := by
      exact Equiv.sum_comp hi.toPerm (fun C => Q.mass C * f C s)
    have h := Q.avg_mono (f := fun _ => b) (g := fun C => f C s + f (toggle s C) s)
      (toggle_gap A s)
    rw [Law.avg_const, Law.avg_add, he] at h
    linarith
  have h := P.avg_mono hs
  rw [Law.avg_const, Law.avg_comm P Q (fun s C => f C s)] at h
  obtain ⟨C, _, hC⟩ := exists_max_image univ (fun C => P.avg (f C)) univ_nonempty
  refine ⟨C, by simp [error, Law.prob, ind], h.trans ?_⟩
  exact (Q.avg_mono (fun c => hC c (mem_univ c))).trans_eq (Q.avg_const _)

/-- Theorem 9.1, with failure probability strengthened from 1/10 to 1/6. -/
theorem no_free_lunch (A : (Fin m → X × Bool) → X → Bool)
    (hsize : 2 * m ≤ Fintype.card X) :
    ∃ C : X → Bool, error C C = 0 ∧ 1 / 6 ≤
      (iid (uniform X) m).prob (fun s => 1/10 ≤ error C (train A C s)) := by
  obtain ⟨C, hc, he⟩ := hard_concept A
  refine ⟨C,hc,?_⟩
  have hh : (m : ℝ) / Fintype.card X ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [show (2 : ℝ) * m ≤ Fintype.card X by exact_mod_cast hsize]
  let f := fun s => error C (train A C s)
  have h (s : Fin m → X) : f s ≤ 1/10 + 9/10 * ind (1/10 ≤ f s) := by
    unfold ind
    split
    · have h' : f s ≤ 1 := (uniform X).prob_le_one _
      linarith
    · linarith
  have hp := (iid (uniform X) m).avg_mono h
  rw [Law.avg_add, Law.avg_const, Law.avg_mul] at hp
  unfold Law.prob
  unfold f at hp
  linarith only [hh, he, hp]

end LeanOCO.Chapter09
