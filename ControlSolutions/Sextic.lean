module

public import LeanControl.QuarticReduction

/-! Exercise 2.1. Strengthen the inherited rounding gap for degree six. -/
@[expose] public section

namespace ControlSolutions.Sextic
open LeanOptimization.OnlineControl.Hardness MvPolynomial Finset

variable {m n : ℕ}

theorem gap {f : Fin m → Clause n} (h : ¬ Satisfiable f) (u : Control n 0) :
    1/64 ≤ eval₂ (Int.castRingHom ℝ) u (sextic f) := by
  have bad : ∃ j, ¬ Holds (rounded u) (f j) := not_forall.mp (fun a => h ⟨_,a⟩)
  obtain ⟨j,hj⟩ := bad
  have half (l : Literal n) (hl : rounded u l.1 ≠ l.2) : 1/2 ≤ residue l u := by
    rcases l with ⟨i,b⟩
    cases b <;> simp [rounded, residue] at hl ⊢ <;> linarith
  unfold Holds at hj
  push Not at hj
  have ha := half _ hj.1
  have hb := half _ hj.2.1
  have hc := half _ hj.2.2
  have hh := mul_le_mul (mul_le_mul ha hb (by norm_num) (by linarith)) hc
    (by norm_num) (by apply mul_nonneg <;> linarith)
  have ev (l : Literal n) :
      eval₂ (Int.castRingHom ℝ) u (linear 0 l) = residue l u := by
    unfold linear residue
    split <;> simp [eval₂_sub]
  simp only [sextic, eval₂_sum, eval₂_pow, eval₂_mul, ev]
  apply le_trans _ (single_le_sum (f := fun i =>
    (residue (f i).a u * residue (f i).b u * residue (f i).c u)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j))
  convert pow_le_pow_left₀ (by norm_num) hh 2 using 1
  norm_num
end ControlSolutions.Sextic
