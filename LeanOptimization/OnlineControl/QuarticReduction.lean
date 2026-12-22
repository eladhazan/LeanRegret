module

public import LeanOptimization.OnlineControl.Hardness

/-!
# The sparse reduction for Theorem 2.5

Each clause expands independently into at most 29 signed monomials of
degree at most four. Each entry in the table is obtained directly from one
clause and its index. This proves the reduction and explicit encoding bounds.
The standard NP-hardness of 3SAT is external to this file.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Hardness

open Filter Topology Finset MvPolynomial

variable {n m : ℕ}

/-- An atom is zero, a signed unit, or a signed variable.
There are only n + m possible indices. -/
abbrev Atom (n m : ℕ) := Option (Bool × Option (Fin n ⊕ Fin m))

def flip (a : Atom n m) : Atom n m := a.map fun z => (!z.1, z.2)

/-- The two atoms representing a literal residue. -/
def pair (m : ℕ) (ℓ : Literal n) : Bool → Atom n m
  | true => if ℓ.2 then some (true, none) else none
  | false => some (!ℓ.2, some (.inl ℓ.1))

def aux (n : ℕ) (j : Fin m) : Atom n m := some (true, some (.inr j))

abbrev Five := Option (Bool × Bool)

/-- Five terms for the first square's argument. -/
def first (c : Clause n) (j : Fin m) : Five → Atom n m × Atom n m
  | none => (aux n j, some (true, none))
  | some (i,k) => (flip (pair m c.a i), pair m c.b k)

/-- Two terms for the second square's argument. -/
def second (c : Clause n) (j : Fin m) (i : Bool) : Atom n m × Atom n m :=
  (aux n j, pair m c.c i)

abbrev Slot := (Five × Five) ⊕ (Bool × Bool)
abbrev Entry (n m : ℕ) := (Atom n m × Atom n m) × (Atom n m × Atom n m)

/-- An executable sparse representation. Duplicates and zeros are allowed.
Each entry needs one input clause and a constant number of operations. -/
def sparse (f : Fin m → Clause n) (k : Fin m × Slot) : Entry n m :=
  match k.2 with
  | .inl (i,l) => (first (f k.1) k.1 i, first (f k.1) k.1 l)
  | .inr (i,l) => (second (f k.1) k.1 i, second (f k.1) k.1 l)

noncomputable section

def atomPoly : Atom n m → Poly n m
  | none => 0
  | some (true, none) => 1
  | some (false, none) => -1
  | some (true, some i) => X i
  | some (false, some i) => -X i

def quadPoly (q : Atom n m × Atom n m) := atomPoly q.1 * atomPoly q.2

def entryPoly (e : Entry n m) := quadPoly e.1 * quadPoly e.2

private theorem atom_flip (a : Atom n m) : atomPoly (flip a) = - atomPoly a := by
  rcases a with _ | ⟨b, _ | i⟩
  · simp [flip, atomPoly]
  · cases b <;> simp [flip, atomPoly]
  · cases b <;> simp [flip, atomPoly]

private theorem sum_pair (m : ℕ) (ℓ : Literal n) :
    ∑ i, atomPoly (pair m ℓ i) = linear m ℓ := by
  rcases ℓ with ⟨k,b⟩
  cases b <;> simp [atomPoly, pair, linear, sub_eq_add_neg]

private theorem sum_first (c : Clause n) (j : Fin m) :
    ∑ i, quadPoly (first c j i) = X (.inr j) - linear m c.a * linear m c.b := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [quadPoly, first, atom_flip, neg_mul, sum_neg_distrib, ← mul_sum, ← sum_mul,
    sum_pair, sub_eq_add_neg]
  simp [aux, atomPoly]

private theorem sum_second (c : Clause n) (j : Fin m) :
    ∑ i, quadPoly (second c j i) = X (.inr j) * linear m c.c := by
  simp only [quadPoly, second, ← mul_sum, sum_pair]
  rfl

theorem sparse_eq_quartic (f : Fin m → Clause n) :
    ∑ k, entryPoly (sparse f k) = quartic f := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [entryPoly, sparse, ← mul_sum, ← sum_mul, sum_first, sum_second, sq]

private def Small (p : Poly n m) : Prop :=
  ∃ s a, p = monomial s a ∧ |a| ≤ (1 : ℤ)

private theorem Small.mul {p q : Poly n m} (hp : Small p) (hq : Small q) :
    Small (p*q) := by
  obtain ⟨s,a,rfl,ha⟩ := hp
  obtain ⟨t,b,rfl,hb⟩ := hq
  refine ⟨s+t, a*b, monomial_mul_monomial, ?_⟩
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg _) zero_le_one

private theorem atom_small (a : Atom n m) : Small (atomPoly a) := by
  rcases a with _ | ⟨b, _ | i⟩
  · exact ⟨0,0,by simp [atomPoly],by norm_num⟩
  · cases b
    · exact ⟨0,-1, by simp [atomPoly], by norm_num⟩
    · exact ⟨0,1, one_def, by norm_num⟩
  · cases b
    · exact ⟨Finsupp.single i 1,-1, by simp [atomPoly, X], by norm_num⟩
    · exact ⟨Finsupp.single i 1,1,rfl, by norm_num⟩

private theorem entry_coeff (e : Entry n m) (s : (Fin n ⊕ Fin m) →₀ ℕ) :
    |(entryPoly e).coeff s| ≤ 1 := by
  have small : Small (entryPoly e) :=
    ((atom_small e.1.1).mul (atom_small e.1.2)).mul
      ((atom_small e.2.1).mul (atom_small e.2.2))
  obtain ⟨t,a,h,ha⟩ := small
  rw [h, coeff_monomial]
  split
  · exact ha
  · simp

theorem slots (m : ℕ) : Fintype.card (Fin m × Slot) = 29 * m := by
  simp [Slot, Five]
  ring

theorem coefficient_bound (f : Fin m → Clause n) (s : (Fin n ⊕ Fin m) →₀ ℕ) :
    |(quartic f).coeff s| ≤ 29 * (m : ℤ) := by
  rw [← sparse_eq_quartic, coeff_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => entry_coeff (sparse f i) s)).trans_eq ?_
  simp [mul_comm]

/-- Theorem 2.5. A linear table of bounded signed terms represents the
actual integer polynomial. The polynomial has degree at most four and the
resulting scalar dynamics stabilize exactly for satisfiable instances. -/
theorem quartic_reduction (f : Fin m → Clause n) :
    Fintype.card (Fin m × Slot) = 29*m ∧
    Fintype.card (Atom n m) = 2*(n+m)+3 ∧
    (∑ k, entryPoly (sparse f k)) = quartic f ∧
    (∀ s, |(quartic f).coeff s| ≤ 29*(m : ℤ)) ∧
    (quartic f).totalDegree ≤ 4 ∧
    (Stabilizable (quartic f) ↔ Satisfiable f) := by
  refine ⟨slots m, ?_, sparse_eq_quartic f, coefficient_bound f, degree_le_four f,
    stabilizable_iff f⟩
  simp [Atom]
  ring

/-- Exercise 2.1. There are n controls and no clause controls, so every
input is indexed by the left summand of Fin n ⊕ Fin 0. -/
def sextic (f : Fin m → Clause n) : Poly n 0 :=
  ∑ j, (linear 0 (f j).a * linear 0 (f j).b * linear 0 (f j).c)^2

private theorem deg_residue (ℓ : Literal n) : (linear 0 ℓ).totalDegree ≤ 1 := by
  unfold linear
  split
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

theorem degree_le_six (f : Fin m → Clause n) : (sextic f).totalDegree ≤ 6 := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 3 from ?_))
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (show _ ≤ 2 from ?_) (deg_residue _))
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (deg_residue _) (deg_residue _))

private theorem sextic_value (f : Fin m → Clause n) (u : Control n 0) :
    eval₂ (Int.castRingHom ℝ) u (sextic f) =
      ∑ j, (residue (f j).a u * residue (f j).b u * residue (f j).c u)^2 := by
  have ev (ℓ : Literal n) : eval₂ (Int.castRingHom ℝ) u (linear 0 ℓ) = residue ℓ u := by
    unfold linear residue
    split <;> simp [eval₂_sub]
  simp only [sextic, eval₂_sum, eval₂_pow, eval₂_mul, ev]

/-- Substitution of the product of the first two residues for each clause
control recovers exactly the degree-six polynomial. -/
theorem substitute_clause_controls (f : Fin m → Clause n) (u : Control n 0) :
    eval₂ (Int.castRingHom ℝ) u (sextic f) =
      penalty f (Sum.elim (fun i => u (.inl i))
        (fun j => residue (f j).a u * residue (f j).b u)) := by
  rw [sextic_value]
  simp [penalty, term, residue]

/-- Exercise 2.1. The same rounding gap holds after the substitution. -/
theorem sextic_reduction (f : Fin m → Clause n) :
    (sextic f).totalDegree ≤ 6 ∧ (Stabilizable (sextic f) ↔ Satisfiable f) := by
  refine ⟨degree_le_six f, ?_, ?_⟩
  · rintro ⟨π,hπ⟩
    by_contra hf
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp (hπ 0)).2 (1/256) (by norm_num))
    have h := hN (N+1) (Nat.le_succ N)
    rw [state, substitute_clause_controls] at h
    exact (not_lt_of_ge (gap_of_unsat hf _)) h
  · rintro ⟨a,ha⟩
    let u : Control n 0 := Sum.elim (fun i => if a i then 1 else 0) Fin.elim0
    have ev : eval₂ (Int.castRingHom ℝ) u (sextic f) = 0 := by
      rw [sextic_value]
      apply sum_eq_zero
      intro j _
      have z (ℓ : Literal n) (h : a ℓ.1 = ℓ.2) : residue ℓ u = 0 := by
        rw [residue]
        by_cases b : ℓ.2 = true <;> simp [u, h, b]
      rcases ha j with h | h | h
      · simp [z (f j).a h]
      · simp [z (f j).b h]
      · simp [z (f j).c h]
    refine ⟨fun _ _ => u, fun x₀ => tendsto_const_nhds.congr' ?_⟩
    apply eventually_atTop.mpr
    refine ⟨1, ?_⟩
    rintro (_ | t) h
    · omega
    · simp only [state, ev]

end
end LeanOptimization.OnlineControl.Hardness
