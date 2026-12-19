module

public import LeanOCO.Chapter09.Generalization

/-!
# Proper learning by empirical risk minimization

Hazan, *Introduction to Online Convex Optimization*, Definitions 9.2
and 9.3, Theorem 9.4. The example space is finite and the guarantees
are uniform over its probability laws. A hypothesis may be an arbitrary
object that can be scored on a labeled example.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset Real
open scoped Classical

variable {Z H : Type*} [Fintype Z] {T : ℕ}

/-- A proper learner returns a member of H for each sample size. -/
abbrev Learner (Z H : Type*) := ∀ T : ℕ, (Fin T → Z) → H

/-- Definition 9.2, with realizability imposed on the data law. -/
def PAC (loss : H → Z → ℝ) : Prop :=
  ∃ A : Learner Z H, ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ m : ℕ, ∀ T ≥ m,
    ∀ p : Law Z, (∃ h, risk p loss h = 0) →
      (iid p T).prob (fun s => ε < risk p loss (A T s)) ≤ δ

/-- Definition 9.3. A single high probability event compares the
returned hypothesis with every member of the class. -/
def AgnosticPAC (loss : H → Z → ℝ) : Prop :=
  ∃ A : Learner Z H, ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ m : ℕ, ∀ T ≥ m,
    ∀ p : Law Z, (iid p T).prob (fun s =>
      ∃ h, risk p loss h + ε < risk p loss (A T s)) ≤ δ

theorem AgnosticPAC.pac {loss : H → Z → ℝ} (h : AgnosticPAC loss) : PAC loss := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A, fun ε he δ hd => ?_⟩
  obtain ⟨m,hm⟩ := hA ε he δ hd
  refine ⟨m, fun t ht p hp => ?_⟩
  obtain ⟨u,hu⟩ := hp
  exact (Law.prob_mono _ (fun s hs => ⟨u, by simpa [hu] using hs⟩)).trans (hm t ht p)

variable [Fintype H] [Nonempty H]

/-- Minimize total sample loss, with an arbitrary fixed choice at ties. -/
noncomputable def erm (loss : H → Z → ℝ) : Learner Z H :=
  fun _ s => (exists_min_image univ (fun h => ∑ i, loss h (s i)) univ_nonempty).choose

omit [Fintype Z] in
theorem erm_le (loss : H → Z → ℝ) (s : Fin T → Z) (u : H) :
    ∑ i, loss (erm loss T s) (s i) ≤ ∑ i, loss u (s i) :=
  (exists_min_image univ (fun h => ∑ i, loss h (s i)) univ_nonempty).choose_spec.2 u (mem_univ _)

/-- Finite-class uniform bound, obtained by applying the excess-loss
inequality to every fixed hypothesis against the same population minimizer. -/
theorem erm_tail (p : Law Z) (loss : H → Z → ℝ)
    (hb : ∀ h z, loss h z ∈ Set.Icc (0 : ℝ) 1) (hT : 0 < T)
    {ε : ℝ} (he : 0 ≤ ε) :
    (iid p T).prob (fun s => ∃ h, risk p loss h + ε < risk p loss (erm loss T s)) ≤
      Fintype.card H * exp (-(T * ε^2 / 8)) := by
  obtain ⟨u,_,hu⟩ := exists_min_image univ (risk p loss) univ_nonempty
  let P := fun (h : H) (s : Fin T → Z) =>
    (∑ t, (loss h (s t) - loss u (s t))) + T * ε <
      ∑ _ : Fin T, (risk p loss h - risk p loss u)
  have ht (h : H) : (iid p T).prob (P h) ≤ exp (-(T * ε^2 / 8)) :=
    excess_tail p loss (x := fun _ _ => h) (fun _ _ _ _ => rfl) u
      (fun _ _ => hb h) (hb u) hT he
  refine le_trans (Law.prob_mono _ ?_) (((iid p T).union_bound P).trans ?_)
  · rintro s ⟨h,hh⟩
    refine ⟨erm loss T s, ?_⟩
    unfold P
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hgap := lt_of_le_of_lt (add_le_add (hu h (mem_univ _)) le_rfl) hh
    linarith only [mul_lt_mul_of_pos_left hgap (by positivity : 0 < (T : ℝ)), erm_le loss s u]
  · refine (sum_le_sum (fun h _ => ht h)).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]

/-- Explicit sample complexity in the accuracy and confidence parameters. -/
theorem erm_confidence (p : Law Z) (loss : H → Z → ℝ)
    (hb : ∀ h z, loss h z ∈ Set.Icc (0 : ℝ) 1) (hT : 0 < T)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hs : 8 * log (Fintype.card H / δ) / ε^2 ≤ T) :
    (iid p T).prob (fun s => ∃ h, risk p loss h + ε < risk p loss (erm loss T s)) ≤ δ := by
  have hc : 0 < (Fintype.card H : ℝ) := by positivity
  refine (erm_tail p loss hb hT he.le).trans ?_
  rw [← exp_log hc, ← exp_add, ← exp_log hd, exp_le_exp]
  rw [div_le_iff₀ (by positivity), log_div hc.ne' hd.ne'] at hs
  linarith

/-- Theorem 9.4. -/
theorem finite_agnostic_pac (loss : H → Z → ℝ)
    (hb : ∀ h z, loss h z ∈ Set.Icc (0 : ℝ) 1) : AgnosticPAC loss := by
  refine ⟨erm loss, fun ε he δ hd => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (8 * log (Fintype.card H / δ) / ε^2)
  refine ⟨m+1, fun t ht p => erm_confidence p loss hb (by omega) he hd ?_⟩
  exact hm.le.trans (by exact_mod_cast (show m ≤ t by omega))

end LeanOCO.Chapter09
