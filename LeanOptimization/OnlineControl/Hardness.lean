module

public import LeanOptimization.FirstOrder.Projected
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Satisfiability and stabilization in one step

Hazan and Singh, *Introduction to Online Control*, Theorem 2.5.
The scalar system has degree at most four and integer coefficients. Rounding
at 1/2 gives a uniform gap of 1/256 for unsatisfiable instances.
`QuarticReduction` proves the linear bound on sparse terms and solves
Exercise 2.1 by eliminating the clause controls at degree six. The standard
NP-hardness of 3SAT and machine-level running times are external.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Hardness

open Filter Topology Finset MvPolynomial

noncomputable section

/-- The Boolean component is the value that makes the literal true. -/
abbrev Literal (n : ℕ) := Fin n × Bool

structure Clause (n : ℕ) where
  a : Literal n
  b : Literal n
  c : Literal n

variable {n m : ℕ}

def Holds (a : Fin n → Bool) (c : Clause n) : Prop :=
  a c.a.1 = c.a.2 ∨ a c.b.1 = c.b.2 ∨ a c.c.1 = c.c.2

def Satisfiable (f : Fin m → Clause n) : Prop :=
  ∃ a, ∀ j, Holds a (f j)

abbrev Control (n m : ℕ) := (Fin n ⊕ Fin m) → ℝ
abbrev Poly (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) ℤ

/-- The residue of a true Boolean literal vanishes. -/
def residue (ℓ : Literal n) (u : Control n m) : ℝ :=
  if ℓ.2 then 1 - u (.inl ℓ.1) else u (.inl ℓ.1)

def term (c : Clause n) (j : Fin m) (u : Control n m) : ℝ :=
  (u (.inr j) - residue c.a u * residue c.b u) ^ 2 +
  (u (.inr j) * residue c.c u) ^ 2

def penalty (f : Fin m → Clause n) (u : Control n m) : ℝ :=
  ∑ j, term (f j) j u

def linear (m : ℕ) (ℓ : Literal n) : Poly n m :=
  if ℓ.2 then 1 - X (.inl ℓ.1) else X (.inl ℓ.1)

/-- For clause c at index j, the control u_c is indexed by `.inr j`.
It represents the product of the first two residues, keeping the degree at most four. -/
def quartic (f : Fin m → Clause n) : Poly n m :=
  ∑ j, ((X (.inr j) - linear m (f j).a * linear m (f j).b) ^ 2 +
    (X (.inr j) * linear m (f j).c) ^ 2)

private theorem linear_degree (m : ℕ) (ℓ : Literal n) :
    (linear m ℓ).totalDegree ≤ 1 := by
  unfold linear
  split
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

theorem degree_le_four (f : Fin m → Clause n) : (quartic f).totalDegree ≤ 4 := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 2 from ?_))
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (linear_degree _ _) (linear_degree _ _))
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 2 from ?_))
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (show _ ≤ 1 by simp) (linear_degree _ _))

private theorem linear_eval (u : Control n m) (ℓ : Literal n) :
    eval₂ (Int.castRingHom ℝ) u (linear m ℓ) = residue ℓ u := by
  unfold linear residue
  split <;> simp [eval₂_sub]

theorem eval_quartic (f : Fin m → Clause n) (u : Control n m) :
    eval₂ (Int.castRingHom ℝ) u (quartic f) = penalty f u := by
  simp only [quartic, eval₂_sum, eval₂_add, eval₂_pow, eval₂_sub, eval₂_X, eval₂_mul,
    linear_eval, penalty, term]

/-- A satisfying assignment and the corresponding products supply an
exact zero, hence a constant control that stabilizes from every state. -/
theorem zero_of_sat {f : Fin m → Clause n} (hf : Satisfiable f) :
    ∃ u, penalty f u = 0 := by
  obtain ⟨a, ha⟩ := hf
  let r := fun ℓ : Literal n => if a ℓ.1 = ℓ.2 then (0 : ℝ) else 1
  let u : Control n m := Sum.elim (fun i => if a i then 1 else 0)
    (fun j => r (f j).a * r (f j).b)
  have eq (ℓ : Literal n) : residue ℓ u = r ℓ := by
    rcases ℓ with ⟨i,b⟩
    cases b <;> cases h : a i <;> simp [r, u, residue, h]
  refine ⟨u, sum_eq_zero ?_⟩
  intro j _
  have prod : r (f j).a * r (f j).b * r (f j).c = 0 := by
    rcases ha j with h | h | h <;> simp [r, h]
  simp only [term, eq, u, Sum.elim_inr, sub_self, prod]
  norm_num

def rounded (u : Control n m) (i : Fin n) : Bool :=
  decide (1/2 ≤ u (.inl i))

private theorem half_le {u : Control n m} {ℓ : Literal n}
    (h : rounded u ℓ.1 ≠ ℓ.2) : 1/2 ≤ residue ℓ u := by
  rcases ℓ with ⟨i,b⟩
  cases b <;> simp [rounded, residue] at h ⊢ <;> linarith

private theorem penalty_gap {x y z t : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hz : 1/2 ≤ z) :
    1/256 ≤ (t - x * y) ^ 2 + (t * z) ^ 2 := by
  rcases le_total t (1/8) with h | h
  · have hxy : 1/4 ≤ x*y := by
      have a := mul_le_mul hx hy (by norm_num) (by linarith)
      linarith only [a]
    have d : 1/8 ≤ x*y - t := by linarith only [hxy, h]
    have e := pow_le_pow_left₀ (by norm_num) d 2
    rw [sub_sq_comm t]
    linarith only [e, sq_nonneg (t*z)]
  · have htz : 1/16 ≤ t*z := by
      have a := mul_le_mul h hz (by norm_num) (by linarith)
      linarith only [a]
    linarith only [pow_le_pow_left₀ (by norm_num) htz 2, sq_nonneg (t - x*y)]

/-- A false rounded clause contributes at least 1/256 by itself. -/
theorem gap_of_unsat {f : Fin m → Clause n} (hf : ¬Satisfiable f) (u : Control n m) :
    1/256 ≤ penalty f u := by
  obtain ⟨j,hj⟩ : ∃ j, ¬Holds (rounded u) (f j) :=
    not_forall.mp (fun h => hf ⟨rounded u, h⟩)
  simp only [Holds, not_or] at hj
  have h : 1/256 ≤ term (f j) j u := penalty_gap
    (half_le (ℓ := (f j).a) hj.1) (half_le (ℓ := (f j).b) hj.2.1)
    (half_le (ℓ := (f j).c) hj.2.2)
  refine h.trans (single_le_sum (f := fun i => term (f i) i u) ?_ (mem_univ j))
  intro i _
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The state can be arbitrary at time zero. The subsequent state is
the value of the input polynomial at the current control. -/
def state (p : Poly n m) (π : ℕ → ℝ → Control n m) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t+1 => eval₂ (Int.castRingHom ℝ) (π t (state p π x₀ t)) p

def Stabilizable (p : Poly n m) : Prop :=
  ∃ π, ∀ x₀, Tendsto (state p π x₀) atTop (𝓝 0)

/-- Theorem 2.5. A satisfying assignment stabilizes the quartic system in
one step. For an unsatisfiable formula every successor state is at least
1/256, regardless of the chosen controls. -/
theorem stabilizable_iff (f : Fin m → Clause n) :
    Stabilizable (quartic f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨π,hπ⟩
    by_contra hf
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp (hπ 0)).2 (1/256) (by norm_num))
    have h := hN (N+1) (Nat.le_succ N)
    rw [state, eval_quartic] at h
    exact (not_lt_of_ge (gap_of_unsat hf _)) h
  · intro hf
    obtain ⟨u,hu⟩ := zero_of_sat hf
    refine ⟨fun _ _ => u, fun x₀ => tendsto_const_nhds.congr' ?_⟩
    apply eventually_atTop.mpr
    refine ⟨1, ?_⟩
    rintro (_ | t) h
    · omega
    · simp only [state, eval_quartic, hu]

end
end LeanOptimization.OnlineControl.Hardness
