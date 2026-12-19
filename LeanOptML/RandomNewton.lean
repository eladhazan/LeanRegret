module

public import LeanOptML.Chapter10
public import LeanOptML.Azuma

/-!
# Chapter 10 · Independent estimates along the Newton trajectory

A letter is an entire batch of random choices used at one step.
The Newton point at that step depends only on the preceding letters.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Finset
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Type} [Nonempty W] {K : Set E} {f l : E → ℝ} {g : E → E}
    {H : E → E → ℝ} {x u : E} {v : ℕ → E → W → E} {T : ℕ} {ε δ : ℝ}

/-- The extra default is never inspected up to iteration T. -/
noncomputable def draws (w : Fin T → W) (t : ℕ) : W :=
  if ht : t < T then w ⟨t, ht⟩ else Classical.arbitrary W

noncomputable def randomNewton (g : E → E) (v : ℕ → E → W → E) (x : E)
    (w : Fin T → W) : ℕ → E :=
  robustNewton g (fun t a => v t a (draws w t)) x

theorem randomNewton_adapted (g : E → E) (v : ℕ → E → W → E) (x : E)
    {w z : Fin T → W} {t : ℕ} (ht : t ≤ T)
    (hw : ∀ j : Fin T, j.val < t → w j = z j) :
    randomNewton g v x w t = randomNewton g v x z t := by
  unfold randomNewton
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : t < T := ht
    have he := ih h.le fun j hj => hw j (by omega)
    have hd : draws w t = draws z t := by
      simp only [draws, dite_eq_left h]
      exact hw ⟨t,h⟩ (Nat.lt_succ_self _)
    simp only [robustNewton, he, hd]

variable [Fintype W]

/-- With conditional failure probability at most δ/T per direction,
the final iterate misses its target on at most a fraction δ of words. -/
theorem randomNewton_rate (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, ∀ a ∈ K,
      ((univ.filter (fun i : W => ¬ GoodDirection g H l a (v t a i))).card : ℝ) ≤
        δ / T * Fintype.card W)
    (hδ : 0 < δ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : 1024 * (f x - f u) + 64 * Real.log (1/ε) ≤ (T:ℝ)) :
    ((univ.filter (fun w : Fin T → W => ε < f (randomNewton g v x w T) - f u)).card : ℝ) ≤
      δ * Fintype.card (Fin T → W) := by
  rcases Nat.eq_zero_or_pos T with hz | hp
  · subst T
    rw [Nat.cast_zero] at hT
    have hl := Real.log_nonneg ((one_le_div hε).mpr h1)
    have he : ¬ ε < f x - f u := by linarith only [hT, hl, hε]
    simpa [randomNewton, robustNewton, he] using
      (show (0 : ℝ) ≤ δ * Fintype.card (Fin 0 → W) by positivity)
  have ht0 : 0 < (T : ℝ) := by exact_mod_cast hp
  let a := fun t (w : Fin T → W) => randomNewton g v x w t
  let good := fun n (w : Fin T → W) =>
    ∀ t < n, a t w ∈ K → GoodDirection g H l (a t w) (v t (a t w) (draws w t))
  have hi (w) : good 0 w := by intro t ht; omega
  have had : ∀ n < T, ∀ w z : Fin T → W, (∀ j : Fin T, j.val < n → w j = z j) →
      good n w → good n z := by
    intro n hn w z hw hg t ht
    have htt := ht.trans hn
    have he : a t w = a t z :=
      randomNewton_adapted g v x htt.le fun j hj => hw j (hj.trans ht)
    have hd : draws w t = draws z t := by
      simp only [draws, dite_eq_left htt]
      exact hw ⟨t,htt⟩ ht
    rw [← he, ← hd]
    exact hg t ht
  have feasible (w : Fin T → W) (n : ℕ) (hw : good n w) : a n w ∈ K := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      have hk := ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      exact (newton_step m hk (hw n (Nat.lt_succ_self n) hk)).1
  have hs (t : Fin T) (w : Fin T → W) (hw : good t.val w) :
      ((univ.filter (fun i : W => ¬ good (t.val+1) (Function.update w t i))).card : ℝ) ≤
        δ / T * Fintype.card W := by
    have hk := feasible w t.val hw
    refine le_trans ?_ (hv t.val t.isLt _ hk)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hbad
    have hp (j : Fin T) (hj : j.val < t.val) : Function.update w t i j = w j :=
      Function.update_of_ne (show j ≠ t by
        intro h
        subst j
        exact (lt_irrefl _ hj)) _ _
    have hgood := had t.val t.isLt w (Function.update w t i) (fun j hj => (hp j hj).symm) hw
    have he : a t.val (Function.update w t i) = a t.val w :=
      randomNewton_adapted g v x t.isLt.le hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro hd
    apply (mem_filter.mp hbad).2
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with heq | hlt
    · subst j
      rw [he]
      simp only [draws, dite_eq_left t.isLt, Fin.eta, Function.update_self]
      exact fun _ => hd
    · exact hgood j hlt
  have hb := LeanOptML.Chapter07.epoch_union good (div_pos hδ ht0).le hi had hs
  rw [mul_div_cancel₀ _ ht0.ne'] at hb
  refine le_trans ?_ hb
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hg
  have hr := robustNewton_rate (v := fun t b => v t b (draws w t)) m hx hg hε h1 hT
  exact (not_lt.mpr hr) (mem_filter.mp hw).2

end LeanOptML.Chapter10
