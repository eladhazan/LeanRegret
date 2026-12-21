module

public import LeanOCO.OracleRegret.Probes

/-!
# Exercise 14.4. The value of a zero-sum game with best-response oracles

The same marks as in Theorem 14.1 carry ranks 1 through n. All other
actions, including padding, have rank zero. The row player minimizes.
A bit at the last diagonal entry determines the value. One common
best-response rule for both players reveals the next mark.

A slot lets the algorithm write an index and make oracle queries on
previously written indices. Even giving it one more mark after each slot
does not help on a short run. We stop the counting argument at the first
lucky guess, since later best responses could skip arbitrarily far ahead.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset MeasureTheory
open scoped Classical

variable {n : ℕ}

/-- Positions are zero-based. A mark in block j has rank j + 1. -/
noncomputable def gameRank (h : Fin n → Fin n) (x : ℕ) : ℕ :=
  if marked h x then x / n + 1 else 0

theorem gameRank_mark (h : Fin n → Fin n) (j : Fin n) :
    gameRank h (mark h j) = j.val + 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [gameRank, ite_eq_left (marked_mark h j), mark, Nat.add_comm (j.val * n), Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt (h j).isLt, zero_add]

theorem gameRank_le (h : Fin n → Fin n) (x : ℕ) : gameRank h x ≤ n := by
  by_cases hx : marked h x
  · obtain ⟨j, rfl⟩ := hx
    rw [gameRank_mark]
    exact j.isLt
  · simp [gameRank, hx]

def bitValue (b : Bool) : ℝ := if b then 1 else 0

/-- The game restricted to indices below N uses n² ≤ N positions. -/
noncomputable def hiddenGame (h : Fin n → Fin n) (b : Bool) (i j : ℕ) : ℝ :=
  if gameRank h i = n ∧ gameRank h j = n then bitValue b
  else if gameRank h i < gameRank h j then 1 else 0

theorem game_binary (h : Fin n → Fin n) (b : Bool) (i j : ℕ) :
    hiddenGame h b i j = 0 ∨ hiddenGame h b i j = 1 := by
  unfold hiddenGame bitValue
  split_ifs <;> simp

/-- Pure saddle inequalities, together with the value at the saddle. -/
theorem game_saddle (hn : 0 < n) (h : Fin n → Fin n) (b : Bool) :
    hiddenGame h b (lastMark h hn) (lastMark h hn) = bitValue b ∧
    ∀ i j, hiddenGame h b (lastMark h hn) j ≤ bitValue b ∧
      bitValue b ≤ hiddenGame h b i (lastMark h hn) := by
  have hl : gameRank h (lastMark h hn) = n := by
    rw [lastMark, gameRank_mark, finalBlock]
    simp only
    omega
  refine ⟨by simp [hiddenGame, hl], fun i j => ?_⟩
  have hi := gameRank_le h i
  have hj := gameRank_le h j
  simp only [hiddenGame, hl, true_and, and_true, bitValue]
  split_ifs <;> norm_num <;> omega

/-- Both oracles use this tie-breaking rule. The maximum of the empty
support is taken to be zero. -/
noncomputable def nextResponse (hn : 0 < n) (h : Fin n → Fin n) (s : Finset ℕ) : ℕ :=
  column h hn (s.sup (gameRank h))

theorem response_lt {N : ℕ} (hn : 0 < n) (h : Fin n → Fin n) (s : Finset ℕ)
    (hN : n ^ 2 ≤ N) : nextResponse hn h s < N :=
  column_lt h hn _ hN

private theorem response_pointwise (hn : 0 < n) (h : Fin n → Fin n) (b : Bool)
    (s : Finset ℕ) (i j : ℕ) (hj : j ∈ s) :
    hiddenGame h b (nextResponse hn h s) j ≤ hiddenGame h b i j ∧
    hiddenGame h b j i ≤ hiddenGame h b j (nextResponse hn h s) := by
  have hr : gameRank h (nextResponse hn h s) = min (s.sup (gameRank h)) (n - 1) + 1 := by
    rw [nextResponse, column, gameRank_mark]
  have hle : gameRank h j ≤ s.sup (gameRank h) := le_sup hj
  have hjn := gameRank_le h j
  by_cases htop : gameRank h j = n
  · have hx : gameRank h (nextResponse hn h s) = n := by omega
    have hi := gameRank_le h i
    simp only [hiddenGame, hx, htop, true_and, and_true, bitValue]
    split_ifs <;> norm_num <;> omega
  · have hlt : gameRank h j < gameRank h (nextResponse hn h s) := by omega
    have hzero : hiddenGame h b (nextResponse hn h s) j = 0 := by
      simp [hiddenGame, htop, not_lt.mpr hlt.le]
    have hone : hiddenGame h b j (nextResponse hn h s) = 1 := by
      simp [hiddenGame, htop, hlt]
    rw [hzero, hone]
    constructor
    · rcases game_binary h b i j with e | e <;> simp [e]
    · rcases game_binary h b j i with e | e <;> simp [e]

/-- One rule gives exact best responses to every mixed strategy for both
players. Even unnormalized nonnegative weights are allowed. -/
theorem game_best_responses (hn : 0 < n) (h : Fin n → Fin n) (b : Bool)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (i : ℕ) :
    (∑ j ∈ s, w j * hiddenGame h b (nextResponse hn h s) j) ≤
        ∑ j ∈ s, w j * hiddenGame h b i j ∧
    (∑ j ∈ s, w j * hiddenGame h b j i) ≤
        ∑ j ∈ s, w j * hiddenGame h b j (nextResponse hn h s) :=
  ⟨sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (response_pointwise hn h b s i j hj).1 (hw j hj),
   sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (response_pointwise hn h b s i j hj).2 (hw j hj)⟩

/-! ## The observation model

At time t the learner knows its t previous writes and the first t marks.
It may inspect all ranks and payoffs on those actions. In the next slot
it can ask for responses to *every* support on those actions, at unit cost.
It gets the next mark free. It also gets to write one index per slot. This
only strengthens the usual model with explicit lists, one write or one call
per unit of work. If a guess ever succeeds the comparison below stops
before the learner could use a response beyond the known prefix.
-/

def available (hn : 0 < n) (h : Fin n → Fin n) (w : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (range t).image w ∪ (range t).image (column h hn)

/-- Fix the seed. The transcript condition only requires causality. If the
same replies would have been given along this run through k slots, the next
write and any output at k agree. We only require this while response
indices belong to the disclosed prefix. Writes are padded after termination. -/
structure GameRun (n : ℕ) where
  write : (Fin n → Fin n) → Bool → ℕ → ℕ
  time : (Fin n → Fin n) → Bool → ℕ
  estimate : (Fin n → Fin n) → Bool → ℝ
  transcript : ∀ (hn : 0 < n) h b g c k,
    (∀ t < k, column g hn t = column h hn t) →
    (let s := available hn h (write h b) k
     (∀ i ∈ s, gameRank g i = gameRank h i) ∧
     (∀ i ∈ s, ∀ j ∈ s, hiddenGame g c i j = hiddenGame h b i j)) →
    (∀ t < k, ∀ q ⊆ available hn h (write h b) t,
      nextResponse hn g q = nextResponse hn h q ∧
      nextResponse hn h q ∈ (range (t + 1)).image (column h hn)) →
    write g c k = write h b k ∧ (time h b = k → estimate g c = estimate h b)

namespace GameRun

variable (r : GameRun n)

/-- The reference run uses the zero bit. A lucky write is one of rank
strictly greater than the number of marks already disclosed. -/
def safe (h : Fin n → Fin n) (k : ℕ) : Prop :=
  ∀ t < k, gameRank h (r.write h false t) ≤ t

private theorem available_bound (hn : 0 < n) (h : Fin n → Fin n) {k : ℕ}
    (hs : r.safe h k) {t : ℕ} (ht : t ≤ k) {i : ℕ}
    (hi : i ∈ available hn h (r.write h false) t) : gameRank h i ≤ t := by
  rcases mem_union.mp hi with hw | hc
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    have hut := mem_range.mp hu
    exact (hs u (hut.trans_le ht)).trans hut.le
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
    have hut := mem_range.mp hu
    rw [column, gameRank_mark]
    simp only
    omega

/-- A response at step t is computable from the first t+1 marks and
the membership tests on the previous writes, until the first lucky guess.
Even the payoff table on available actions then hides the bit. -/
theorem same_replies (hn : 0 < n) (h g : Fin n → Fin n) (c : Bool) {k : ℕ}
    (hk : k < n) (hs : r.safe h k)
    (hc : ∀ t < k, column g hn t = column h hn t)
    (hm : ∀ i ∈ available hn h (r.write h false) k, marked g i ↔ marked h i) :
    r.write g c k = r.write h false k ∧
    (r.time h false = k → r.estimate g c = r.estimate h false) := by
  have hr : ∀ i ∈ available hn h (r.write h false) k, gameRank g i = gameRank h i :=
    fun i hi => by simp only [gameRank, hm i hi]
  apply r.transcript hn h false g c k hc
  · refine ⟨hr, fun i hi j hj => ?_⟩
    have hne := ((r.available_bound hn h hs le_rfl hi).trans_lt hk).ne
    simp only [hiddenGame, hr i hi, hr j hj, hne, false_and, ↓reduceIte]
  · intro t ht q hq
    have hsub : q ⊆ available hn h (r.write h false) k :=
      hq.trans (union_subset_union (image_mono _ (range_mono ht.le))
        (image_mono _ (range_mono ht.le)))
    have he : q.sup (gameRank g) = q.sup (gameRank h) :=
      Finset.sup_congr rfl (fun i hi => hr i (hsub hi))
    have hle : q.sup (gameRank h) ≤ t :=
      Finset.sup_le fun i hi => r.available_bound hn h hs ht.le (hq hi)
    rw [nextResponse, nextResponse, he]
    exact ⟨hc _ (hle.trans_lt ht), mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩⟩

theorem stop_exists (h : Fin n → Fin n) :
    ∃ k, n / 5 ≤ k ∨ ¬r.safe h k := ⟨n / 5, Or.inl le_rfl⟩

/-- Truncate just after the first lucky write, so that this write is
counted but no information obtained after it is used. -/
noncomputable def probes : ProbeRun n 0 where
  time h := Nat.find (r.stop_exists h)
  write h := r.write h false
  seen _ k := k
  prediction _ t := Fin.elim0 t
  rounds _ := Nat.zero_le _
  inTime _ t := Fin.elim0 t
  before _ t := Fin.elim0 t
  ordered _ := monotone_id
  transcript h g k hn hk hc hm _ _ := by
    have hh : ¬(n / 5 ≤ k ∨ ¬r.safe h k) := Nat.find_min (r.stop_exists h) hk
    push Not at hh
    exact (r.same_replies hn h g false (by omega) hh.2 hc hm).1

/-- For at least three quarters of the tables a short run gives exactly
the same estimate for the two different game values. -/
theorem indistinguishable (hn : 0 < n) :
    ∃ bad : Finset (Fin n → Fin n), 4 * bad.card ≤ Fintype.card (Fin n → Fin n) ∧
      ∀ h ∉ bad, r.time h false ≤ n / 5 → r.estimate h true = r.estimate h false := by
  obtain ⟨bad, hb, hm⟩ := r.probes.few_guesses (fun _ _ => rfl)
  refine ⟨bad, hb, fun h hh ht => ?_⟩
  have safeAt (t : ℕ) (hlt : t < n / 5) (hs : t < r.probes.time h) :
      gameRank h (r.write h false t) ≤ t := by
    by_cases ha : marked h (r.write h false t)
    · obtain ⟨j, hj⟩ := ha
      have hje := hm h hh t hlt hs j hj.symm
      rw [← hj, gameRank_mark]
      exact hje
    · simp [gameRank, ha]
  have hstop : n / 5 ≤ r.probes.time h := by
    by_contra! he
    have hx : n / 5 ≤ r.probes.time h ∨ ¬r.safe h (r.probes.time h) :=
      Nat.find_spec (r.stop_exists h)
    exact hx.resolve_left (not_le.mpr he) fun t ht' => safeAt t (ht'.trans he) ht'
  have hs : r.safe h (r.time h false) :=
    fun t ht' => safeAt t (ht'.trans_le ht) (ht'.trans_le (ht.trans hstop))
  exact (r.same_replies hn h h true (by omega) hs (fun _ _ => rfl) (fun _ _ => .rfl)).2 rfl

/-- Indicator of additive error at most 1/4. -/
noncomputable def success (h : Fin n → Fin n) (b : Bool) : ℝ :=
  if |r.estimate h b - bitValue b| ≤ 1 / 4 then 1 else 0

private theorem success_le (h : Fin n → Fin n) (b : Bool) : r.success h b ≤ 1 := by
  unfold success
  split <;> simp

private theorem disjoint_success (h : Fin n → Fin n)
    (he : r.estimate h true = r.estimate h false) :
    r.success h false + r.success h true ≤ 1 := by
  simp only [success, he, bitValue, Bool.false_eq_true, ↓reduceIte, sub_zero]
  split_ifs with h₁ h₂
  · linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  all_goals norm_num

/-- Couple the two bits using the same marks and the same seed. Two
successful answers require either an early hit or a long zero-bit run. -/
theorem sum_game_charge (hn : 0 < n) :
    (∑ _h : Fin n → Fin n, (3 * (n : ℝ) / 4)) ≤
      ∑ h : Fin n → Fin n,
        ((n : ℝ) * (2 - r.success h false - r.success h true) + 5 * r.time h false) := by
  obtain ⟨bad, hb, he⟩ := r.indistinguishable hn
  have charge (h : Fin n → Fin n) :
      (n : ℝ) ≤ (n * (2 - r.success h false - r.success h true) + 5 * r.time h false) +
        n * (if h ∈ bad then (1 : ℝ) else 0) := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have ht0 : 0 ≤ (r.time h false : ℝ) := Nat.cast_nonneg _
    have hcost := mul_nonneg hn0 (show 0 ≤ 2 - r.success h false - r.success h true by
      linarith [r.success_le h false, r.success_le h true])
    by_cases hh : h ∈ bad
    · rw [ite_eq_left hh, mul_one]
      linarith
    rw [ite_eq_right hh, mul_zero, add_zero]
    by_cases ht : r.time h false ≤ n / 5
    · have hle := r.disjoint_success h (he h hh ht)
      have hx := mul_le_mul_of_nonneg_left hle hn0
      linarith
    · have hlong : n ≤ 5 * r.time h false := by omega
      linarith [show (n : ℝ) ≤ 5 * r.time h false by exact_mod_cast hlong]
  have hsum := sum_le_sum (s := univ) fun h _ => charge h
  have hind : (∑ h : Fin n → Fin n, if h ∈ bad then (1 : ℝ) else 0) = bad.card := by
    rw [sum_boole]
    simp
  rw [sum_add_distrib, ← mul_sum, hind, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hb' : 4 * (bad.card : ℝ) ≤ Fintype.card (Fin n → Fin n) := by exact_mod_cast hb
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) n)]

end GameRun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exercise 14.4. Suppose a randomized algorithm approximates the value
to within 1/4 with probability at least 2/3 on every game. On some fixed
zero-bit game it needs expected work at least n/60. We only need finite
expectations on the zero-bit side of the coupling. -/
theorem game_time_lower (hn : 0 < n) (A : Ω → GameRun n)
    (hw : ∀ h b, Integrable (fun ω => (A ω).success h b) μ)
    (ht : ∀ h, Integrable (fun ω => ((A ω).time h false : ℝ)) μ)
    (hacc : ∀ h b, 2 / 3 ≤ ∫ ω, (A ω).success h b ∂μ) :
    ∃ h, (n : ℝ) / 60 ≤ ∫ ω, ((A ω).time h false : ℝ) ∂μ := by
  let score (h : Fin n → Fin n) (ω : Ω) : ℝ :=
    n * (2 - (A ω).success h false - (A ω).success h true) + 5 * ((A ω).time h false : ℝ)
  have hc : Integrable (fun _ : Ω => (2 : ℝ)) μ := integrable_const _
  have hi (h) : Integrable (score h) μ :=
    (((hc.sub (hw h false)).sub (hw h true)).const_mul (n : ℝ)).add ((ht h).const_mul 5)
  have hmass : (∑ _h : Fin n → Fin n, 3 * (n : ℝ) / 4) ≤
      ∑ h : Fin n → Fin n, ∫ ω, score h ω ∂μ := by
    rw [← integral_finsetSum _ (fun h _ => hi h)]
    have hle : (fun _ : Ω => ∑ _h : Fin n → Fin n, 3 * (n : ℝ) / 4) ≤
        fun ω => ∑ h : Fin n → Fin n, score h ω :=
      fun ω => (A ω).sum_game_charge hn
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) (integrable_finsetSum _ (fun h _ => hi h)) hle
  by_contra! hall
  apply not_lt_of_ge hmass
  refine sum_lt_sum_of_nonempty ⟨id, mem_univ _⟩ fun h _ => ?_
  unfold score
  have hf : Integrable (fun ω => 2 - (A ω).success h false) μ := hc.sub (hw h false)
  have hd : Integrable (fun ω => 2 - (A ω).success h false - (A ω).success h true) μ :=
    hf.sub (hw h true)
  rw [integral_add (hd.const_mul (n : ℝ))
      ((ht h).const_mul 5), integral_const_mul, integral_const_mul,
      integral_sub hf (hw h true), integral_sub hc (hw h false),
      integral_const, probReal_univ, one_smul]
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  linarith only [hall h, mul_le_mul_of_nonneg_left (hacc h false) hn0,
    mul_le_mul_of_nonneg_left (hacc h true) hn0]

/-- Take n = ⌊√N⌋ and leave the padding actions unmarked. The saddle
and the responses are legal by `lastMark_lt` and `response_lt`. -/
theorem game_lower_bound {N : ℕ} (hN : 0 < N) (A : Ω → GameRun N.sqrt)
    (hw : ∀ h b, Integrable (fun ω => (A ω).success h b) μ)
    (ht : ∀ h, Integrable (fun ω => ((A ω).time h false : ℝ)) μ)
    (hacc : ∀ h b, 2 / 3 ≤ ∫ ω, (A ω).success h b ∂μ) :
    ∃ h, Real.sqrt N / 120 < ∫ ω, ((A ω).time h false : ℝ) ∂μ := by
  have hn := Nat.sqrt_pos.mpr hN
  obtain ⟨h, hh⟩ := game_time_lower hn A hw ht hacc
  refine ⟨h, ?_⟩
  have he : Real.sqrt N < (N.sqrt : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' N
  have hn' : (1 : ℝ) ≤ N.sqrt := by exact_mod_cast hn
  linarith only [he, hn', hh]

end LeanOCO.OracleRegret
