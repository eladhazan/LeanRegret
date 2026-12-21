module

public import LeanOCO.OracleRegret.Matrix
public import LeanOCO.OracleRegret.Cube

/-! # Exercise 14.2. Perturbing only the block index -/

@[expose] public section

namespace LeanOCO.OracleRegret

open scoped RealInnerProductSpace

variable {n k : ℕ}

/-- The first k coordinates of a 2k-bit vertex encode the quotient by 2^k.
Their linear perturbation is the block index divided by the number of blocks. -/
theorem block_perturbation (i : Fin (2 ^ (k + k))) :
    ⟪bitWeights k, vertex (fun j => bits i (Fin.castAdd k j))⟫ =
      ((i.val / 2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  let b : Fin (2 ^ k) := ⟨i.val / 2 ^ k,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_add]; exact i.isLt)⟩
  have hb : (fun j : Fin k => bits i (Fin.castAdd k j)) = bits b := by
    funext j
    apply congrArg finTwoEquiv
    apply Fin.ext
    change i.val / 2 ^ (Fin.castAdd k j).rev.val % 2 = i.val / 2 ^ k / 2 ^ j.rev.val % 2
    rw [Nat.div_div_eq_div_mul, ← pow_add,
      show (Fin.castAdd k j).rev.val = k + j.rev.val by
        rw [Fin.val_rev, Fin.val_castAdd, Fin.val_rev]; omega]
  rw [hb]
  exact bit_perturbation b

/-- The first loss after subtracting the normalized block index. -/
noncomputable def blockCost (h : Fin n → Fin n) (hn : 0 < n) (i : ℕ) : ℝ :=
  loss h i (column h hn 0) - ((i / n : ℕ) : ℝ) / n

private theorem blockCost_mark (h : Fin n → Fin n) (hn : 0 < n) (j : Fin n) :
    blockCost h hn (mark h j) = 0 - (j.val : ℝ) / n := by
  have he : loss h (mark h j) (column h hn 0) = 0 :=
    (loss_zero_iff h _ _).mpr ⟨j, by change min 0 (n - 1) ≤ j.val; simp, rfl⟩
  rw [blockCost, he, mark, Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (h j).isLt,
    Nat.add_zero]

/-- Each incorrect answer costs at least 1/n more than the last mark. -/
theorem block_gap (h : Fin n → Fin n) (hn : 0 < n) {i : ℕ}
    (hi : i < n ^ 2) (hne : i ≠ lastMark h hn) :
    blockCost h hn (lastMark h hn) + 1 / (n : ℝ) ≤ blockCost h hn i := by
  rw [lastMark, blockCost_mark]
  rcases loss_binary h i (column h hn 0) with he | he
  · unfold column at he
    obtain ⟨j, _, rfl⟩ := (loss_zero_iff h _ _).mp he
    have hj : j.val ≠ (finalBlock hn).val := fun e => hne (congrArg (mark h) (Fin.ext e))
    have hle : (j.val : ℝ) + 1 ≤ (finalBlock hn).val := by
      change j.val ≠ n - 1 at hj
      exact_mod_cast (show j.val + 1 ≤ n - 1 by omega)
    rw [blockCost_mark]
    field_simp
    linarith
  · rw [blockCost, he]
    have hlt : i / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [← sq])
    have hle : ((i / n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) (finalBlock hn).val]

/-- The penultimate mark attains the gap, so the error tolerance must be strict. -/
theorem block_oracle_iff (h : Fin n → Fin n) (hn : 2 ≤ n) (ε : ℝ) :
    let hp : 0 < n := by omega
    (∀ i < n ^ 2, blockCost h hp i ≤ blockCost h hp (lastMark h hp) + ε →
      i = lastMark h hp) ↔ ε < 1 / (n : ℝ) := by
  intro hp
  constructor
  · intro hall
    by_contra! hε
    let j : Fin n := ⟨n - 2, by omega⟩
    have hj : j.val + 1 = (finalBlock hp).val := by
      change n - 2 + 1 = n - 1
      omega
    have hne : j ≠ finalBlock hp := fun e => by rw [e] at hj; omega
    apply hne
    apply (mark_strictMono h).injective
    apply hall _ (mark_lt h j le_rfl)
    refine le_trans ?_ (add_le_add_right hε _)
    rw [lastMark, blockCost_mark, blockCost_mark, ← hj, Nat.cast_add, Nat.cast_one, add_div]
    linarith
  · intro hε i hi hiε
    by_contra hne
    exact (not_lt_of_ge (block_gap h hp hi hne)) (hiε.trans_lt (add_lt_add_right hε _))

end LeanOCO.OracleRegret
