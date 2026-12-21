module

public import LeanOCO.Basic

/-!
# The hidden marks in the optimizable experts lower bound

The instance for Theorem 14.1 uses zero-based indices. The offset in each of
the first `n` blocks of length `n` is a separate coordinate of `h`. We keep the
cost function on natural numbers, restricting both arguments to `range N`
when using the matrix. In particular, any padding indices are unmarked.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset
open scoped Classical

variable {n N : ℕ}

/-- The unique marked index of block `j`. -/
def mark (h : Fin n → Fin n) (j : Fin n) : ℕ := j.val * n + (h j).val

def marked (h : Fin n → Fin n) (i : ℕ) : Prop := ∃ j, mark h j = i

theorem marked_mark (h : Fin n → Fin n) (j : Fin n) : marked h (mark h j) := ⟨j, rfl⟩

private theorem block_lt {j k : Fin n} (hjk : j < k) (i : Fin n) :
    j.val * n + i.val < k.val * n := by
  calc
    _ < j.val * n + n := Nat.add_lt_add_left i.isLt _
    _ = (j.val + 1) * n := (Nat.succ_mul _ _).symm
    _ ≤ k.val * n := Nat.mul_le_mul_right n hjk

theorem mark_strictMono (h : Fin n → Fin n) : StrictMono (mark h) := by
  intro j k hjk
  exact (block_lt hjk (h j)).trans_le (Nat.le_add_right _ _)

theorem mark_lt (h : Fin n → Fin n) (j : Fin n) (hN : n^2 ≤ N) : mark h j < N := by
  calc
    _ < j.val * n + n := Nat.add_lt_add_left (h j).isLt _
    _ = (j.val + 1) * n := (Nat.succ_mul _ _).symm
    _ ≤ n * n := Nat.mul_le_mul_right n j.isLt
    _ ≤ N := by simpa only [sq] using hN

theorem mark_eq_iff (h : Fin n → Fin n) (j k i : Fin n) :
    mark h j = k.val * n + i.val ↔ j = k ∧ h j = i := by
  constructor
  · intro he
    have hjk : j = k := by
      rcases lt_trichotomy j k with hlt | heq | hgt
      · exact False.elim ((ne_of_lt ((block_lt hlt (h j)).trans_le (Nat.le_add_right _ _))) he)
      · exact heq
      · exact False.elim ((ne_of_lt ((block_lt hgt i).trans_le (Nat.le_add_right _ _))) he.symm)
    subst k
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel he)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The value oracle `Val`. -/
noncomputable def loss (h : Fin n → Fin n) (i y : ℕ) : ℝ :=
  if marked h i ∧ marked h y ∧ y ≤ i then 0 else 1

theorem loss_binary (h : Fin n → Fin n) (i y : ℕ) :
    loss h i y = 0 ∨ loss h i y = 1 := by
  unfold loss
  split <;> simp

theorem loss_nonneg (h : Fin n → Fin n) (i y : ℕ) : 0 ≤ loss h i y := by
  rcases loss_binary h i y with he | he <;> simp [he]

/-- To pay zero one must already have named a mark in the current or a later block. -/
theorem loss_zero_iff (h : Fin n → Fin n) (i : ℕ) (t : Fin n) :
    loss h i (mark h t) = 0 ↔ ∃ j, t ≤ j ∧ mark h j = i := by
  simp only [loss, marked_mark, true_and, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  constructor
  · rintro ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, (mark_strictMono h).le_iff_le.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨marked_mark h j, (mark_strictMono h).monotone hj⟩

theorem loss_one_of_miss (h : Fin n → Fin n) (i : ℕ) (t : Fin n)
    (hm : ¬ ∃ j, t ≤ j ∧ mark h j = i) : loss h i (mark h t) = 1 :=
  (loss_binary h i (mark h t)).resolve_left (mt (loss_zero_iff h i t).mp hm)

def finalBlock (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

def lastMark (h : Fin n → Fin n) (hn : 0 < n) : ℕ := mark h (finalBlock hn)

/-- The adversary reveals the marks in order, repeating the last one indefinitely. -/
def column (h : Fin n → Fin n) (hn : 0 < n) (t : ℕ) : ℕ :=
  mark h ⟨min t (n - 1), by omega⟩

theorem lastMark_lt (h : Fin n → Fin n) (hn : 0 < n) (hN : n^2 ≤ N) :
    lastMark h hn < N := mark_lt h _ hN

theorem column_lt (h : Fin n → Fin n) (hn : 0 < n) (t : ℕ) (hN : n^2 ≤ N) :
    column h hn t < N := mark_lt h _ hN

theorem column_eq (h : Fin n → Fin n) (hn : 0 < n) (t : Fin n) :
    column h hn t.val = mark h t := by
  unfold column
  congr 1
  apply Fin.ext
  exact min_eq_left (by omega)

theorem lastMark_zero (h : Fin n → Fin n) (hn : 0 < n) (t : ℕ) :
    loss h (lastMark h hn) (column h hn t) = 0 := by
  unfold column
  exact (loss_zero_iff h _ _).mpr ⟨finalBlock hn, min_le_right t (n - 1), rfl⟩

theorem zero_best_cost (h : Fin n → Fin n) (hn : 0 < n) (T : ℕ) :
    (∑ t ∈ range T, loss h (lastMark h hn) (column h hn t)) = 0 ∧
    ∀ i, 0 ≤ ∑ t ∈ range T, loss h i (column h hn t) := by
  exact ⟨sum_eq_zero fun _ _ => lastMark_zero h hn _, fun _ => sum_nonneg fun _ _ =>
    loss_nonneg h _ _⟩

/-! ## Simulating the two oracles

We specify a query by its finite support `s` and strictly positive weights
there. Neither normalization nor equal weights are needed. We first prove
that the oracles depend only on the marks revealed at their input indices.
-/

theorem loss_congr {h h' : Fin n → Fin n} {i y : ℕ}
    (hi : marked h i ↔ marked h' i) (hy : marked h y ↔ marked h' y) :
    loss h i y = loss h' i y := by
  simp only [loss, hi, hy]

/-- Return the largest mark in the support, or the first index if there are none. -/
noncomputable def opt (h : Fin n → Fin n) (s : Finset ℕ) : ℕ :=
  if H : (s.filter (marked h)).Nonempty then (s.filter (marked h)).max' H else 0

theorem opt_congr {h h' : Fin n → Fin n} {s : Finset ℕ}
    (hs : ∀ y ∈ s, marked h y ↔ marked h' y) : opt h s = opt h' s := by
  simp only [opt, filter_congr hs]

private theorem opt_spec {h : Fin n → Fin n} {s : Finset ℕ}
    (H : (s.filter (marked h)).Nonempty) :
    (opt h s ∈ s ∧ marked h (opt h s)) ∧ ∀ y ∈ s, marked h y → y ≤ opt h s := by
  rw [opt, dite_eq_left H]
  exact ⟨mem_filter.mp (max'_mem _ H), fun y hy hym => le_max' _ y (mem_filter.mpr ⟨hy, hym⟩)⟩

theorem opt_lt (h : Fin n → Fin n) (s : Finset ℕ) (hN : 0 < N) (hs : s ⊆ range N) :
    opt h s < N := by
  by_cases H : (s.filter (marked h)).Nonempty
  · exact mem_range.mp (hs (opt_spec H).1.1)
  · rwa [opt, dite_eq_right H]

noncomputable def weightedCost (h : Fin n → Fin n) (s : Finset ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ y ∈ s, q y * loss h i y

private theorem opt_pointwise (h : Fin n → Fin n) (s : Finset ℕ) {q : ℕ → ℝ}
    (hq : ∀ y ∈ s, 0 < q y) (i : ℕ) (y : ℕ) (hy : y ∈ s) :
    q y * loss h (opt h s) y ≤ q y * loss h i y := by
  apply mul_le_mul_of_nonneg_left _ (hq y hy).le
  by_cases hym : marked h y
  · have H : (s.filter (marked h)).Nonempty := ⟨y, mem_filter.mpr ⟨hy, hym⟩⟩
    have he : loss h (opt h s) y = 0 :=
      ite_eq_left ⟨(opt_spec H).1.2, hym, (opt_spec H).2 y hy hym⟩
    rw [he]
    exact loss_nonneg _ _ _
  · simp [loss, hym]

/-- This simulation really does return a minimizer, with ties broken toward
the smallest index. A smaller index pays strictly more on the largest mark. -/
theorem opt_correct (h : Fin n → Fin n) (s : Finset ℕ) {q : ℕ → ℝ}
    (hq : ∀ y ∈ s, 0 < q y) (i : ℕ) :
    weightedCost h s q (opt h s) ≤ weightedCost h s q i ∧
    (weightedCost h s q i = weightedCost h s q (opt h s) → opt h s ≤ i) := by
  have hle := opt_pointwise h s hq i
  refine ⟨sum_le_sum hle, fun he => le_of_not_gt fun hi => ?_⟩
  have H : (s.filter (marked h)).Nonempty := by
    by_contra H
    rw [opt, dite_eq_right H] at hi
    exact Nat.not_lt_zero i hi
  have hs := (opt_spec H).1
  apply (ne_of_lt (sum_lt_sum hle ?_)) he.symm
  refine ⟨opt h s, hs.1, ?_⟩
  simpa [loss, hs.2, not_le.mpr hi] using hq _ hs.1

/-- A change to a hidden offset preserves the membership answer for an index
that gives the same equality test against the old and new positions. -/
theorem marked_update_iff (h : Fin n → Fin n) (j i : Fin n) (y : ℕ)
    (hy : y = mark h j ↔ y = j.val * n + i.val) :
    marked (Function.update h j i) y ↔ marked h y := by
  apply exists_congr
  intro k
  by_cases hk : k = j
  · subst k
    simpa only [mark, Function.update_self, eq_comm] using hy.symm
  · simp only [mark, Function.update_of_ne hk]

theorem column_update_of_lt (h : Fin n → Fin n) (hn : 0 < n) (j i : Fin n) {t : ℕ}
    (ht : t < j.val) : column (Function.update h j i) hn t = column h hn t := by
  let k : Fin n := ⟨t, ht.trans j.isLt⟩
  have hk : k ≠ j := ne_of_lt (show k < j from ht)
  rw [column_eq (Function.update h j i) hn k, column_eq h hn k]
  simp only [mark, Function.update_of_ne hk]

/-- For the transcript condition in the lower bound, `s` is the set of indices
written previously. No query on a subset of `s` can distinguish the two matrices.
Reusing an old list with new weights gives no additional information. -/
theorem oracle_invariant (h : Fin n → Fin n) (j i : Fin n) (s : Finset ℕ)
    (hs : ∀ y ∈ s, y = mark h j ↔ y = j.val * n + i.val) :
    (∀ a ∈ s, ∀ y ∈ s, loss (Function.update h j i) a y = loss h a y) ∧
    (∀ r ⊆ s, opt (Function.update h j i) r = opt h r) := by
  have hm := fun y hy => marked_update_iff h j i y (hs y hy)
  exact ⟨fun a ha y hy => loss_congr (hm a ha) (hm y hy),
    fun _ hr => opt_congr fun y hy => hm y (hr hy)⟩

/-- With full support the oracle immediately reveals the last mark. Writing
down all the indices in the query already costs `N` units of time. -/
theorem opt_full_support (h : Fin n → Fin n) (hn : 0 < n) (hN : n^2 ≤ N) :
    opt h (range N) = lastMark h hn := by
  have hm : marked h (lastMark h hn) := marked_mark h _
  have hs := mem_range.mpr (lastMark_lt h hn hN)
  have H : ((range N).filter (marked h)).Nonempty := ⟨_, mem_filter.mpr ⟨hs, hm⟩⟩
  apply le_antisymm _ ((opt_spec H).2 _ hs hm)
  obtain ⟨k, hk⟩ := (opt_spec H).1.2
  rw [← hk]
  apply (mark_strictMono h).monotone
  change k.val ≤ n - 1
  omega

/-! ## Identifying the best expert using a perturbation

In (14.2), the perturbation subtracts `i / N` for index `i` in zero-based notation.
The largest mark is the unique minimizing row, already after the first example.
-/

theorem first_example_identifies (h : Fin n → Fin n) (hn : 0 < n) (hN : n^2 ≤ N)
    {i : ℕ} (hi : i < N) (hne : i ≠ lastMark h hn) :
    loss h (lastMark h hn) (column h hn 0) - (lastMark h hn : ℝ) / N <
      loss h i (column h hn 0) - (i : ℝ) / N := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (pow_pos hn 2).trans_le hN
  rw [lastMark_zero]
  rcases loss_binary h i (column h hn 0) with he | he
  · have hle : i ≤ lastMark h hn := by
      unfold column at he
      obtain ⟨j, _, rfl⟩ := (loss_zero_iff h _ _).mp he
      apply (mark_strictMono h).monotone
      change j.val ≤ n - 1
      omega
    rw [he]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by exact_mod_cast hle.lt_of_ne hne) hpos) _
  · rw [he]
    have hsmall : (i : ℝ) / N < 1 :=
      (div_lt_one hpos).mpr (by exact_mod_cast hi)
    have hnn : 0 ≤ (lastMark h hn : ℝ) / N := by positivity
    linarith

/-- Pay at most one on the first round and use the oracle's answer thereafter. -/
theorem first_example_total (h : Fin n → Fin n) (hn : 0 < n) (i T : ℕ) :
    (∑ t ∈ range T, loss h (if t = 0 then i else lastMark h hn) (column h hn t)) ≤ 1 := by
  cases T with
  | zero => simp
  | succ T =>
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, lastMark_zero, sum_const_zero, zero_add]
    rcases loss_binary h i (column h hn 0) with he | he <;> simp [he]

/-- Figure 14.1. A marked expert pays zero up through its own reveal,
then one on each later marked column. -/
theorem marked_loss (h : Fin n → Fin n) (j t : Fin n) :
    loss h (mark h j) (mark h t) = if t ≤ j then 0 else 1 := by
  simp only [loss, marked_mark, true_and, (mark_strictMono h).le_iff_le]

end LeanOCO.OracleRegret
