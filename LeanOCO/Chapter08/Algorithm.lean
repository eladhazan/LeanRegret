module

public import LeanOCO.Chapter08.Minimax
public import LeanOCO.Chapter05.Exponentiated

/-!
# Algorithm 28 with the learning rate of Corollary 5.7

The row player updates against the observed mixed columns. Any best
response is allowed, and a pure choice gives an explicit recursive run.
Time starts at zero. The sharper Hoeffding variant remains in Game.lean.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset LeanOCO.Chapter05

variable {I J : Type*} [Fintype I] [Fintype J] {T : ℕ} {A : I → J → ℝ}
  {y : ℕ → J → ℝ}

/-- The row strategy of Algorithm 28 before seeing the current response. -/
noncomputable def gameRows (A : I → J → ℝ) (T : ℕ) (y : ℕ → J → ℝ) : ℕ → I → ℝ :=
  egPlay (egRate (Fintype.card I) T 1) (fun t => rowCost A (y t))

/-- The responses may be mixed, and ties may be resolved differently each time. -/
def BestReplies (A : I → J → ℝ) (T : ℕ) (y : ℕ → J → ℝ) : Prop :=
  (∀ t, InSimplex (y t)) ∧ ∀ t < T, ∀ q, InSimplex q →
    payoff A (gameRows A T y t) q ≤ payoff A (gameRows A T y t) (y t)

omit [Fintype I] in
private theorem row_bound (hA : ∀ i j, |A i j| ≤ 1) {q : J → ℝ} (hq : InSimplex q)
    (i : I) : |rowCost A q i| ≤ 1 := by
  unfold rowCost
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← hq.2]
  apply sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (hq.1 j)]
  exact mul_le_of_le_one_right (hq.1 j) (hA i j)

private theorem payoff_average_rows (A : I → J → ℝ) (T : ℕ)
    (x : ℕ → I → ℝ) (q : J → ℝ) :
    payoff A (average T x) q = (∑ t ∈ range T, payoff A (x t) q) / T := by
  simp only [payoff, average, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]

private theorem payoff_average_columns (A : I → J → ℝ) (T : ℕ)
    (p : I → ℝ) (y : ℕ → J → ℝ) :
    payoff A p (average T y) = (∑ t ∈ range T, payoff A p (y t)) / T := by
  simp only [payoff_columns, average, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]

variable [Nonempty I]

/-- Normalizing the cumulative weights gives exactly the printed update. -/
theorem gameRows_next (A : I → J → ℝ) (T : ℕ) (y : ℕ → J → ℝ) (t : ℕ) :
    gameRows A T y (t+1) =
      expUpdate (egRate (Fintype.card I) T 1) (gameRows A T y t) (rowCost A (y t)) :=
  egPlay_next _ (fun s => rowCost A (y s)) t

/-- Equation (8.1) for every sequence of mixed columns, even adaptive ones. -/
theorem game_regret (hA : ∀ i j, |A i j| ≤ 1) (hy : ∀ t, InSimplex (y t))
    {p : I → ℝ} (hp : InSimplex p) :
    ∑ t ∈ range T, payoff A (gameRows A T y t) (y t) ≤
      ∑ t ∈ range T, payoff A p (y t) + 2 * Real.sqrt (2 * T * Real.log (Fintype.card I)) := by
  have h := eg_linear_regret_le (g := fun t => rowCost A (y t)) (T := T)
    (G := 1) zero_le_one hp (fun t _ => row_bound hA (hy t))
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  rw [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro t _
  unfold payoff gameRows
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Lemma 8.4 before specializing to an optimal row. First compare each
fixed column with the actual responses, then apply (8.1) and average. -/
theorem game_gap (hA : ∀ i j, |A i j| ≤ 1) (ht : 0 < T) (hy : BestReplies A T y)
    {p : I → ℝ} (hp : InSimplex p) {q : J → ℝ} (hq : InSimplex q) :
    payoff A (average T (gameRows A T y)) q ≤
      payoff A p (average T y) + 2 * rate (Fintype.card I) T := by
  have ht' : 0 < (T : ℝ) := by positivity
  have he : Real.sqrt (2 * (T : ℝ) * Real.log (Fintype.card I)) =
      (T : ℝ) * rate (Fintype.card I) T := by
    unfold rate
    conv_rhs => lhs; rw [← Real.sqrt_sq ht'.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have h := game_regret (T := T) hA hy.1 hp
  rw [he] at h
  have hb := sum_le_sum (s := range T) fun t h => hy.2 t (mem_range.mp h) q hq
  rw [payoff_average_rows, payoff_average_columns, ← sub_le_iff_le_add', ← sub_div,
    div_le_iff₀ ht']
  linarith only [hb,h]

variable [Nonempty J]

/-- The pure best-response implementation satisfies the mixed specification. -/
theorem columns_bestReplies (A : I → J → ℝ) (T : ℕ) :
    BestReplies A T (columns A (egRate (Fintype.card I) T 1)) := by
  classical
  let η := egRate (Fintype.card I) T 1
  have hx (t : ℕ) : gameRows A T (columns A η) t = rows A η t := by
    induction t with
    | zero =>
      rw [rows]
      exact funext (egPlay_initial _ _)
    | succ t ih =>
      rw [gameRows_next, ih, rows]
      have he : rowCost A (columns A η t) = fun i => A i (response A (rows A η t)) := by
        funext i
        simp [rowCost, columns, purePlay]
      rw [he]
  refine ⟨fun _ => pure_mem _, fun t _ q hq => ?_⟩
  rw [hx t]
  exact best_response A _ hq

/-- Lemma 8.4. The returned average satisfies all mixed constraints. -/
theorem algorithm28_value (hA : ∀ i j, |A i j| ≤ 1) (ht : 0 < T)
    (hy : BestReplies A T y) :
    InSimplex (average T (gameRows A T y)) ∧ ∀ q, InSimplex q →
      payoff A (average T (gameRows A T y)) q ≤
        sInf (rowValues A) + 2 * rate (Fintype.card I) T := by
  obtain ⟨v,p,r,hs⟩ := minimax A
  refine ⟨average_mem ht (fun t => egPlay_mem _ _ t), fun q hq => ?_⟩
  rw [(saddle_iff_values.mp ⟨p,r,hs⟩).1.csInf_eq]
  exact (game_gap hA ht hy hs.1 hq).trans
    (add_le_add (hs.2.2.1 _ (average_mem ht hy.1)) le_rfl)

/-- Eight times log n divided by ε² rounds suffice, with T positive. -/
theorem algorithm28_approx (hA : ∀ i j, |A i j| ≤ 1) (ht : 0 < T)
    (hy : BestReplies A T y) {ε : ℝ} (he : 0 < ε)
    (hT : 8 * Real.log (Fintype.card I) / ε^2 ≤ T) :
    InSimplex (average T (gameRows A T y)) ∧ ∀ q, InSimplex q →
      payoff A (average T (gameRows A T y)) q ≤ sInf (rowValues A) + ε := by
  obtain ⟨hm,hv⟩ := algorithm28_value hA ht hy
  refine ⟨hm, fun q hq => (hv q hq).trans (add_le_add le_rfl ?_)⟩
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (T : ℝ))]
  linarith only [(div_le_iff₀ (sq_pos_of_pos he)).mp hT]

end LeanOCO.Chapter08
