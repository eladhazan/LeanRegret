module

public import LeanOCO.Chapter08.Hoeffding

/-!
# Simple LP and its primal-dual gap

Hazan, *Introduction to Online Convex Optimization*, §§8.2–8.4.
A is the row player's loss. The column player observes the current
row distribution before choosing a best response. A pure column suffices.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset LeanOCO.Chapter05

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Definition 8.2, expected loss against pure column j. -/
noncomputable def colCost (A : I → J → ℝ) (x : I → ℝ) (j : J) : ℝ :=
  ∑ i, x i * A i j

/-- Expected loss when the row player chooses pure row i. -/
noncomputable def rowCost (A : I → J → ℝ) (y : J → ℝ) (i : I) : ℝ :=
  ∑ j, y j * A i j

/-- Expected row loss under independent mixed strategies. -/
noncomputable def payoff (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, x i * rowCost A y i

theorem payoff_columns (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    payoff A x y = ∑ j, y j * colCost A x j := by
  simp only [payoff, rowCost, colCost, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def purePlay (i : I) : I → ℝ := by
  classical
  exact fun k => if i = k then 1 else 0

theorem pure_mem (i : I) : InSimplex (purePlay i) := by
  classical
  refine ⟨fun k => ?_, by simp [purePlay]⟩
  unfold purePlay
  split <;> norm_num

theorem payoff_pure (A : I → J → ℝ) (x : I → ℝ) (j : J) :
    payoff A x (purePlay j) = colCost A x j := by
  classical
  simp [payoff_columns, purePlay]

theorem pure_payoff (A : I → J → ℝ) (y : J → ℝ) (i : I) :
    payoff A (purePlay i) y = rowCost A y i := by
  classical
  simp [payoff, purePlay]

/-- Primal LP inequality, in both coordinate and mixed-strategy form. -/
theorem against_columns {A : I → J → ℝ} {x : I → ℝ} {v : ℝ} :
    (∀ j, colCost A x j ≤ v) ↔ ∀ y, InSimplex y → payoff A x y ≤ v := by
  constructor
  · intro h y hy
    rw [payoff_columns]
    exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hy.1 j)).trans_eq
      (by rw [← sum_mul,hy.2,one_mul])
  · intro h j
    rw [← payoff_pure]
    exact h _ (pure_mem _)

/-- Dual LP inequality, in both coordinate and mixed-strategy form. -/
theorem against_rows {A : I → J → ℝ} {y : J → ℝ} {v : ℝ} :
    (∀ i, v ≤ rowCost A y i) ↔ ∀ x, InSimplex x → v ≤ payoff A x y := by
  constructor
  · intro h x hx
    calc
      _ = ∑ i, x i * v := by rw [← sum_mul, hx.2, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)
  · intro h i
    rw [← pure_payoff]
    exact h _ (pure_mem _)

noncomputable def average (T : ℕ) (x : ℕ → I → ℝ) (i : I) : ℝ :=
  (∑ t ∈ range T, x t i) / T

theorem average_mem {T : ℕ} (ht : 0 < T) {x : ℕ → I → ℝ} (hx : ∀ t, InSimplex (x t)) :
    InSimplex (average T x) := by
  refine ⟨fun i => div_nonneg (sum_nonneg fun t _ => (hx t).1 i) (by positivity), ?_⟩
  unfold average
  rw [← sum_div, sum_comm]
  simp only [(hx _).2, sum_const, card_range, nsmul_eq_mul, mul_one, div_self (by positivity :
    (T : ℝ) ≠ 0)]

variable [Nonempty J] (A : I → J → ℝ)

/-- Pick one maximizing column. Ties are resolved by the same choice rule each round. -/
noncomputable def response (x : I → ℝ) : J :=
  (exists_max_image univ (colCost A x) univ_nonempty).choose

theorem response_optimal (x : I → ℝ) (j : J) : colCost A x j ≤ colCost A x (response A x) :=
  (exists_max_image univ (colCost A x) univ_nonempty).choose_spec.2 j (mem_univ _)

theorem best_response (x : I → ℝ) {y : J → ℝ} (hy : InSimplex y) :
    payoff A x y ≤ payoff A x (purePlay (response A x)) := by
  rw [payoff_pure]
  exact against_columns.mp (response_optimal A x) _ hy

/-- Recursive implementation of Algorithm 28. Index zero denotes the first play. -/
noncomputable def rows (η : ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1 / Fintype.card I
  | t+1 =>
    let x := rows η t
    expUpdate η x (fun i => A i (response A x))

noncomputable def columns (η : ℝ) (t : ℕ) : J → ℝ := purePlay (response A (rows A η t))

noncomputable def rate (n T : ℕ) : ℝ := Real.sqrt (2 * Real.log n / T)

/-- The returned row strategy. -/
noncomputable def simpleLP (T : ℕ) : I → ℝ := average T (rows A (rate (Fintype.card I) T))

/-- The replies already computed by the algorithm supply the dual certificate. -/
noncomputable def simpleDual (T : ℕ) : J → ℝ := average T (columns A (rate (Fintype.card I) T))

variable [Nonempty I]

theorem rows_mem (η : ℝ) (t : ℕ) : InSimplex (rows A η t) ∧ ∀ i, 0 < rows A η t i := by
  induction t with
  | zero =>
    rw [rows, ← normalize_const (one_pos : (0 : ℝ) < 1)]
    exact ⟨normalize_mem (fun _ => one_pos), normalize_pos (fun _ => one_pos)⟩
  | succ t ih =>
    rw [rows]
    have h := multUpdate_pos η (fun i => A i (response A (rows A η t))) ih.2
    exact ⟨normalize_mem h, normalize_pos h⟩

theorem simpleLP_mem {T : ℕ} (ht : 0 < T) : InSimplex (simpleLP A T) :=
  average_mem ht fun t => (rows_mem A _ t).1

omit [Nonempty I] in
theorem simpleDual_mem {T : ℕ} (ht : 0 < T) : InSimplex (simpleDual A T) :=
  average_mem ht fun _ => pure_mem _

variable {A} {T : ℕ}

/-- Equation (8.1) for the actual feedback stream, including n = 1. -/
theorem response_regret (hA : ∀ i j, |A i j| ≤ 1) (ht : 0 < T) (i : I) :
    let η := rate (Fintype.card I) T
    let x := rows A η
    ∑ t ∈ range T, (colCost A (x t) (response A (x t)) - A i (response A (x t))) ≤
      T * η := by
  intro η x
  by_cases hn : 1 < Fintype.card I
  · have hl := Real.log_pos (show (1 : ℝ) < Fintype.card I by exact_mod_cast hn)
    have hη : 0 < η := by unfold η rate; positivity
    have hh := eg_signed (x := x) (g := fun t k => A k (response A (x t))) (T := T)
      hη.le (by intro k; rw [show x 0 = rows A η 0 from rfl, rows])
      (by intro t _; show rows A η (t+1) = _; rw [rows]) (fun _ _ _ => hA _ _) i
    apply le_of_mul_le_mul_left _ hη
    refine hh.trans_eq ?_
    have he : η ^ 2 = 2 * Real.log (Fintype.card I) / T := Real.sq_sqrt (by positivity)
    rw [mul_left_comm η, ← sq, he, mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0)]
    ring
  · have hcard := Fintype.card_pos (α := I)
    have hc : Fintype.card I = 1 := by omega
    let : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hc.le
    have he (f : I → ℝ) : ∑ k, f k = f i :=
      sum_eq_single_of_mem i (mem_univ i) fun k _ h => (h (Subsingleton.elim k i)).elim
    have hx (t : ℕ) : x t i = 1 := (he _).symm.trans (rows_mem A η t).1.2
    simp only [colCost, he, hx, one_mul, sub_self, sum_const_zero]
    unfold η rate
    positivity

/-- Equation (8.1) against any fixed mixed strategy. -/
theorem response_regret_mixed (hA : ∀ i j, |A i j| ≤ 1) (ht : 0 < T)
    {p : I → ℝ} (hp : InSimplex p) :
    let η := rate (Fintype.card I) T
    let x := rows A η
    let y := columns A η
    ∑ t ∈ range T, payoff A (x t) (y t) ≤
      ∑ t ∈ range T, payoff A p (y t) + T * η := by
  intro η x y
  let L := ∑ t ∈ range T, colCost A (x t) (response A (x t))
  let C := fun i => ∑ t ∈ range T, A i (response A (x t))
  have hi (i : I) : L - T * η ≤ C i := by
    have hh := response_regret hA ht i
    change (∑ t ∈ range T, (colCost A (x t) (response A (x t)) - A i (response A (x t)))) ≤
      (T : ℝ) * η at hh
    rw [sum_sub_distrib] at hh
    change L - C i ≤ T * η at hh
    linarith only [hh]
  have hr : L - T * η ≤ ∑ i, p i * C i := by
    calc
      _ = ∑ i, p i * (L - T * η) := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hp.1 i)
  simp only [y, columns, payoff_pure]
  change L ≤ (∑ t ∈ range T, colCost A p (response A (x t))) + T * η
  rw [← sub_le_iff_le_add]
  unfold colCost
  rw [sum_comm]
  simpa only [C, mul_sum] using hr

/-- Lemma 8.4 with the gap between the feasible primal and dual solutions
bounded by √(2 log n / T). This implies each of the primal constraints
in the statement even with the smaller of the two constants on p. 147. -/
theorem simpleLP_gap (hA : ∀ i j, |A i j| ≤ 1) (ht : 0 < T) (j : J) (i : I) :
    colCost A (simpleLP A T) j ≤ rowCost A (simpleDual A T) i + rate (Fintype.card I) T := by
  classical
  let η := rate (Fintype.card I) T
  let x := rows A η
  have hc : colCost A (simpleLP A T) j =
      (∑ t ∈ range T, colCost A (x t) j) / T := by
    change (∑ k, ((∑ t ∈ range T, x t k) / T) * A k j) = _
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul, colCost]
    rw [sum_comm]
  have hr : rowCost A (simpleDual A T) i =
      (∑ t ∈ range T, A i (response A (x t))) / T := by
    change (∑ k, ((∑ t ∈ range T, purePlay (response A (x t)) k) / T) * A i k) = _
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    simp [purePlay]
  have hg := response_regret hA ht i
  change (∑ t ∈ range T, (colCost A (x t) (response A (x t)) - A i (response A (x t)))) ≤
    (T : ℝ) * η at hg
  rw [sum_sub_distrib] at hg
  rw [hc, hr, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity : (0 : ℝ) < T)]
  have he := sum_le_sum (s := range T) fun t _ => response_optimal A (x t) j
  change _ ≤ η * T
  linarith only [he,hg]

end LeanOCO.Chapter08
