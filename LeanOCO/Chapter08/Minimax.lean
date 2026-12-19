module

public import LeanOCO.Chapter08.Game
public import Mathlib.Topology.Order.Lattice

/-!
# Von Neumann's theorem by regret minimization

We optimize the two security levels separately by compactness, then
exclude a positive gap using the finite-time certificate of Algorithm 28.
No minimax theorem or LP duality result is used in this argument.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset LeanOCO.Chapter05

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Primal and dual feasible values in the two linear programs on p. 144. -/
def rowValues (A : I → J → ℝ) : Set ℝ :=
  {v | ∃ x, InSimplex x ∧ ∀ j, colCost A x j ≤ v}

def colValues (A : I → J → ℝ) : Set ℝ :=
  {v | ∃ y, InSimplex y ∧ ∀ i, v ≤ rowCost A y i}

/-- The two inequalities quantify over all mixed deviations. -/
def Saddle (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (v : ℝ) : Prop :=
  InSimplex x ∧ InSimplex y ∧
  (∀ q, InSimplex q → payoff A x q ≤ v) ∧ (∀ p, InSimplex p → v ≤ payoff A p y)

variable {A : I → J → ℝ} {x : I → ℝ} {y : J → ℝ} {v : ℝ}

theorem Saddle.payoff_eq (h : Saddle A x y v) : payoff A x y = v :=
  le_antisymm (h.2.2.1 y h.2.1) (h.2.2.2 x h.1)

theorem game_weak_duality {a b : ℝ} (ha : a ∈ rowValues A) (hb : b ∈ colValues A) : b ≤ a := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  exact (against_rows.mp hb p hp).trans (against_columns.mp ha q hq)

/-- The LP characterizations include attainment. -/
theorem saddle_iff_values :
    (∃ x y, Saddle A x y v) ↔ IsLeast (rowValues A) v ∧ IsGreatest (colValues A) v := by
  constructor
  · rintro ⟨p,q,hp,hq,h1,h2⟩
    have hr : v ∈ rowValues A := ⟨p,hp,against_columns.mpr h1⟩
    have hc : v ∈ colValues A := ⟨q,hq,against_rows.mpr h2⟩
    exact ⟨⟨hr,fun _ h => game_weak_duality h hc⟩,⟨hc,fun _ h => game_weak_duality hr h⟩⟩
  · rintro ⟨⟨⟨p,hp,h1⟩,_⟩,⟨⟨q,hq,h2⟩,_⟩⟩
    exact ⟨p,q,hp,hq,against_columns.mp h1,against_rows.mp h2⟩

private theorem compact_simplex (I : Type*) [Fintype I] :
    IsCompact {p : I → ℝ | InSimplex p} := by
  have he : {p : I → ℝ | InSimplex p} =
      (⋂ i, {p : I → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
    ext p
    simp [InSimplex]
  have hc : IsClosed {p : I → ℝ | InSimplex p} := by
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : I → ℝ)) (b := (1 : I → ℝ))) hc
  intro p hp
  change InSimplex p at hp
  exact ⟨hp.1,fun i => (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2⟩

variable [Nonempty I] [Nonempty J]

/-- A strictly positive claimed equilibrium gap can be beaten at a finite horizon. -/
theorem exists_horizon (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ T : ℕ, 0 < T ∧ rate n T < e := by
  obtain ⟨T,ht⟩ := exists_nat_gt (max 0 (2 * Real.log n / e^2))
  have h0 := lt_of_le_of_lt (le_max_left _ _) ht
  have hg := lt_of_le_of_lt (le_max_right _ _) ht
  refine ⟨T, by exact_mod_cast h0, ?_⟩
  apply (Real.sqrt_lt' he).mpr
  rw [div_lt_iff₀ h0, mul_comm (e^2)]
  exact (div_lt_iff₀ (sq_pos_of_pos he)).mp hg

private theorem unit_saddle (hA : ∀ i j, |A i j| ≤ 1) : ∃ v x y, Saddle A x y v := by
  let R := fun p => univ.sup' univ_nonempty (colCost A p)
  let C := fun q => univ.inf' univ_nonempty (rowCost A q)
  have hr : Continuous R := by
    unfold R colCost
    fun_prop
  have hc : Continuous C := by
    unfold C rowCost
    fun_prop
  let i := Classical.choice ‹Nonempty I›
  let j := Classical.choice ‹Nonempty J›
  obtain ⟨p,hp,hmin⟩ := (compact_simplex I).exists_isMinOn
    ⟨_, pure_mem i⟩ hr.continuousOn
  obtain ⟨q,hq,hmax⟩ := (compact_simplex J).exists_isMaxOn
    ⟨_, pure_mem j⟩ hc.continuousOn
  have hle : R p ≤ C q := by
    by_contra! h
    obtain ⟨T, ht, hg⟩ := exists_horizon (Fintype.card I) (sub_pos.mpr h)
    have hgap : R (simpleLP A T) ≤ C (simpleDual A T) + rate (Fintype.card I) T := by
      refine (sup'_le_iff _ _).mpr fun k _ => ?_
      rw [← sub_le_iff_le_add]
      exact (le_inf'_iff _ _).mpr fun l _ =>
        sub_le_iff_le_add.mpr (simpleLP_gap hA ht k l)
    have h1 : R p ≤ R (simpleLP A T) := hmin (simpleLP_mem A ht)
    have h2 : C (simpleDual A T) ≤ C q := hmax (simpleDual_mem A ht)
    linarith only [h1,h2,hg,hgap]
  exact ⟨R p,p,q,hp,hq,against_columns.mp (fun k => le_sup' _ (mem_univ k)),
    against_rows.mp (fun l => hle.trans (inf'_le _ (mem_univ l)))⟩

/-- Theorem 8.3, strengthened to arbitrary finite real payoff tables.
Scaling is only needed to invoke the unit-width regret bound. -/
theorem minimax (A : I → J → ℝ) : ∃ v x y, Saddle A x y v := by
  let B := 1 + ∑ i, ∑ j, |A i j|
  have hB : 0 < B := by unfold B; positivity
  let M := fun i j => A i j / B
  have hm (i : I) (j : J) : |M i j| ≤ 1 := by
    rw [show M i j = A i j / B from rfl, abs_div, abs_of_pos hB, div_le_iff₀ hB, one_mul]
    have h1 : |A i j| ≤ ∑ k, |A i k| := single_le_sum (fun k _ => abs_nonneg (A i k)) (mem_univ j)
    exact h1.trans ((single_le_sum (fun k _ => sum_nonneg (s := univ) (fun l _ => abs_nonneg (A k l)))
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨v,p,q,hp,hq,h1,h2⟩ := unit_saddle hm
  have he (r : I → ℝ) (s : J → ℝ) : payoff M r s = payoff A r s / B := by
    simp only [payoff,rowCost,M,← mul_div_assoc,← sum_div]
  refine ⟨v * B,p,q,hp,hq,fun s hs => ?_,fun r hr => ?_⟩
  · exact (div_le_iff₀ hB).mp ((he _ _).symm.trans_le (h1 s hs))
  · exact (le_div_iff₀ hB).mp ((h2 r hr).trans_eq (he _ _))

/-- Mixed strategies over a finite action type. -/
abbrev Strategy (K : Type*) [Fintype K] := {p : K → ℝ // InSimplex p}

/-- Theorem 8.3 in its nested optimization form on p. 143. -/
theorem minimax_eq (A : I → J → ℝ) :
    (⨅ p : Strategy I, ⨆ q : Strategy J, payoff A p q) =
      (⨆ q : Strategy J, ⨅ p : Strategy I, payoff A p q) := by
  obtain ⟨w,x,y,hx,hy,hr,hc⟩ := minimax A
  let X : Strategy I := ⟨x,hx⟩
  let Y : Strategy J := ⟨y,hy⟩
  let : Nonempty (Strategy I) := ⟨X⟩
  let : Nonempty (Strategy J) := ⟨Y⟩
  have lower (p : Strategy I) : w ≤ ⨆ q : Strategy J, payoff A p q := by
    refine (hc p p.2).trans (le_ciSup (f := fun q : Strategy J => payoff A p q) ?_ Y)
    exact ⟨_, Set.forall_mem_range.mpr fun q => best_response A p q.2⟩
  have upper (q : Strategy J) : (⨅ p : Strategy I, payoff A p q) ≤ w := by
    refine le_trans (ciInf_le (f := fun p : Strategy I => payoff A p q) ?_ X) (hr q q.2)
    obtain ⟨i,_,hi⟩ := exists_min_image univ (rowCost A q) univ_nonempty
    exact ⟨rowCost A q i, Set.forall_mem_range.mpr fun p =>
      against_rows.mp (fun k => hi k (mem_univ k)) p p.2⟩
  calc
    _ = w := le_antisymm
      ((ciInf_le ⟨w, Set.forall_mem_range.mpr lower⟩ X).trans
        (ciSup_le fun q => hr q q.2))
      (le_ciInf lower)
    _ = _ := le_antisymm
      ((le_ciInf fun p : Strategy I => hc p p.2).trans
        (le_ciSup ⟨w, Set.forall_mem_range.mpr upper⟩ Y))
      (ciSup_le upper)

/-- The primal LP minimum and dual LP maximum coincide. -/
theorem value_eq (A : I → J → ℝ) : sInf (rowValues A) = sSup (colValues A) := by
  obtain ⟨w,p,q,h⟩ := minimax A
  obtain ⟨h1,h2⟩ := saddle_iff_values.mp ⟨p,q,h⟩
  exact h1.csInf_eq.trans h2.csSup_eq.symm

/-- Lemma 8.4 in the book's primal formulation. -/
theorem simpleLP_value (hA : ∀ i j, |A i j| ≤ 1) {T : ℕ} (ht : 0 < T) (j : J) :
    colCost A (simpleLP A T) j ≤ sInf (rowValues A) + rate (Fintype.card I) T := by
  obtain ⟨w,p,q,h⟩ := minimax A
  rw [(saddle_iff_values.mp ⟨p,q,h⟩).1.csInf_eq, ← sub_le_iff_le_add]
  refine le_trans (b := payoff A p (simpleDual A T)) ?_ (h.2.2.1 _ (simpleDual_mem A ht))
  refine against_rows.mp (fun i => ?_) p h.1
  exact sub_le_iff_le_add.mpr (simpleLP_gap hA ht j i)

/-- The iteration count on p. 147. Every mixed column is allowed. -/
theorem simpleLP_approx (hA : ∀ i j, |A i j| ≤ 1) {T : ℕ} (ht : 0 < T)
    {ε : ℝ} (he : 0 < ε) (hT : 2 * Real.log (Fintype.card I) / ε^2 ≤ T) :
    InSimplex (simpleLP A T) ∧ ∀ y, InSimplex y →
      payoff A (simpleLP A T) y ≤ sInf (rowValues A) + ε := by
  refine ⟨simpleLP_mem A ht, against_columns.mp fun j =>
    (simpleLP_value hA ht j).trans (add_le_add le_rfl ?_)⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨he.le, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (T : ℝ)), mul_comm (ε^2)]
  exact (div_le_iff₀ (sq_pos_of_pos he)).mp hT

end LeanOCO.Chapter08
