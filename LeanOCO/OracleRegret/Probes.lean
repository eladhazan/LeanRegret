module

public import LeanOCO.OracleRegret.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# An adaptive probe lower bound for optimizable experts

Every time an index is written, including for a prediction, give the learner its
marked bit for free. This suffices to simulate both oracles (see Matrix.lean).
A fixed random seed gives one trace for each choice of marks. The only restriction
on the learner's information used below is that changing a still hidden mark
cannot affect the next index if the previous answers are unchanged.

We count assignments directly, avoiding conditioning on an adaptive transcript.
If write k is the first hit on an unrevealed mark, moving that mark to any of at
least n-k previously unexamined positions leaves write k unchanged. Its value
recovers the original assignment, so distinct hits have disjoint sets of variants.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset MeasureTheory
open scoped Classical

/-- A deterministic run on every hidden matrix, with the random seed fixed.
Time slots are zero based. A slot records the index written there, or an unused
index outside the matrix for a step without a write. The field `seen` counts
columns revealed strictly before a slot. A prediction is an index write made
before the corresponding column is revealed.

The transcript condition gives the learner all past columns and every oracle
answer it could form from them and the indices already written. It even gets
each marked bit for free. If two matrices agree on this information, the next
write must be the same. We impose only this necessary condition, allowing
arbitrary free computation and reuse of lists between writes. -/
structure ProbeRun (n T : ℕ) where
  time : (Fin n → Fin n) → ℕ
  write : (Fin n → Fin n) → ℕ → ℕ
  seen : (Fin n → Fin n) → ℕ → ℕ
  prediction : (Fin n → Fin n) → Fin T → ℕ
  rounds : ∀ h, T ≤ time h
  inTime : ∀ h t, prediction h t < time h
  before : ∀ h t, seen h (prediction h t) ≤ t.val
  ordered : ∀ h, Monotone (seen h)
  transcript : ∀ h g k (hn : 0 < n), k < time h →
    (∀ t < seen h k, column g hn t = column h hn t) →
    let s := (range k).image (write h) ∪ (range (seen h k)).image (column h hn)
    (∀ y ∈ s, marked g y ↔ marked h y) →
    (∀ a ∈ s, ∀ y ∈ s, loss g a y = loss h a y) →
    (∀ q ⊆ s, opt g q = opt h q) →
    write g k = write h k

namespace ProbeRun

variable {n T : ℕ} (r : ProbeRun n T)

/-- Changing a hidden offset preserves the transcript up to a slot if all
earlier writes miss both positions or the offset is unchanged. -/
theorem write_update (h : Fin n → Fin n) (k : ℕ) (j i : Fin n)
    (hk : k < r.time h) (hj : r.seen h k ≤ j.val)
    (ha : ∀ t < k, r.write h t = mark h j ↔ r.write h t = j.val * n + i.val) :
    r.write (Function.update h j i) k = r.write h k := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let s := (range k).image (r.write h) ∪ (range (r.seen h k)).image (column h hn)
  have hs : ∀ y ∈ s, y = mark h j ↔ y = j.val * n + i.val := by
    intro y hy
    rcases mem_union.mp hy with hw | hc
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
      exact ha t (mem_range.mp ht)
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
      have htj := (mem_range.mp ht).trans_le hj
      let u : Fin n := ⟨t, htj.trans j.isLt⟩
      have hne : u ≠ j := ne_of_lt (show u < j from htj)
      rw [column_eq h hn u]
      exact iff_of_false (fun e => hne ((mark_strictMono h).injective e))
        (fun e => hne ((mark_eq_iff h u j i).mp e).1)
  obtain ⟨hv, ho⟩ := oracle_invariant h j i s hs
  exact r.transcript h _ k hn hk (fun _ ht => column_update_of_lt h hn j i (ht.trans_le hj))
    (fun y hy => marked_update_iff h j i y (hs y hy)) hv ho

private noncomputable def firstHits (k : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter fun h => k < r.time h ∧ ∃ j : Fin n, r.seen h k ≤ j.val ∧
    r.write h k = mark h j ∧ ∀ s < k, r.write h s ≠ mark h j

private noncomputable def variants (k : ℕ) (h : Fin n → Fin n) : Finset (Fin n → Fin n) :=
  univ.filter fun g => r.write g k = r.write h k ∧
    ∃ j, r.write h k = mark h j ∧ ∀ l, l ≠ j → g l = h l

private theorem variants_disjoint (k : ℕ) :
    (r.firstHits k : Set (Fin n → Fin n)).PairwiseDisjoint (r.variants k) := by
  intro h _ g _ hne
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨ha, j, hj, ho⟩ := (mem_filter.mp hx).2
  obtain ⟨hb, l, hl, hp⟩ := (mem_filter.mp hx').2
  have he : mark h j = mark g l := by rw [← hj, ← hl, ← ha, ← hb]
  obtain ⟨rfl, hm⟩ := (mark_eq_iff h j l (g l)).mp he
  apply hne
  funext u
  by_cases hu : u = j
  · exact hu ▸ hm
  · exact (ho u hu).symm.trans (hp u hu)

private theorem variants_card (k : ℕ) (h : Fin n → Fin n) (hh : h ∈ r.firstHits k) :
    n - k ≤ (r.variants k h).card := by
  obtain ⟨hk, j, hj, he, hf⟩ := (mem_filter.mp hh).2
  let idx (i : Fin n) := j.val * n + i.val
  let past := (range k).image (r.write h)
  let tested := univ.filter fun i => idx i ∈ past
  have bound : tested.card ≤ k := by
    have hi : Function.Injective idx := fun _ _ eq => Fin.ext (Nat.add_left_cancel eq)
    have hsub : tested.image idx ⊆ past := by
      intro a ha
      obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hi').2
    rw [← card_image_of_injective tested hi]
    exact (card_le_card hsub).trans (card_image_le.trans (card_range k).le)
  let fresh := univ \ tested
  have hcount : n - k ≤ fresh.card := by
    have ha : fresh.card + tested.card = n := by
      simpa only [card_univ, Fintype.card_fin] using
        card_sdiff_add_card_eq_card (subset_univ tested)
    omega
  let move (i : Fin n) := Function.update h j i
  have hmove : Function.Injective move := by
    intro i l el
    simpa [move] using congrFun el j
  apply hcount.trans
  rw [← card_image_of_injective fresh hmove]
  apply card_le_card
  intro g hg
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
  refine mem_filter.mpr ⟨mem_univ _, r.write_update h k j i hk hj ?_, j, he, ?_⟩
  · intro s hs
    have hmiss : r.write h s ≠ idx i := by
      intro hsi
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨s, mem_range.mpr hs, hsi⟩⟩)
    exact iff_of_false (hf s hs) hmiss
  · intro l hl
    exact Function.update_of_ne hl i h

private theorem hits_bound (k : ℕ) :
    (n-k) * (r.firstHits k).card ≤ Fintype.card (Fin n → Fin n) := by
  calc
    _ = ∑ _h ∈ r.firstHits k, (n-k) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ h ∈ r.firstHits k, (r.variants k h).card := sum_le_sum (r.variants_card k)
    _ = _ := (card_biUnion (r.variants_disjoint k)).symm
    _ ≤ _ := card_le_univ _

private noncomputable def early : Finset (Fin n → Fin n) :=
  (range (n / 5)).biUnion r.firstHits

private theorem early_bound : 4 * r.early.card ≤ Fintype.card (Fin n → Fin n) := by
  let m := n / 5
  by_cases hm : m = 0
  · simp [early, show n / 5 = 0 from hm]
  have key : m * (4 * r.early.card) ≤ m * Fintype.card (Fin n → Fin n) := by
    calc
      _ = (4 * m) * r.early.card := by ring
      _ ≤ (4 * m) * ∑ k ∈ range m, (r.firstHits k).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ k ∈ range m, (4 * m) * (r.firstHits k).card := mul_sum _ _ _
      _ ≤ ∑ _k ∈ range m, Fintype.card (Fin n → Fin n) := by
        refine sum_le_sum fun k hk => le_trans ?_ (r.hits_bound k)
        have hkm := mem_range.mp hk
        have hm5 : m = n / 5 := rfl
        exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_left key (Nat.pos_of_ne_zero hm)

/-- The best expert in hindsight pays zero by `zero_best_cost`. -/
noncomputable def averageRegret (hn : 0 < n) (h : Fin n → Fin n) : ℝ :=
  (∑ t : Fin T, loss h (r.write h (r.prediction h t)) (column h hn t.val)) / T

private theorem average_nonneg (hn : 0 < n) (h : Fin n → Fin n) :
    0 ≤ r.averageRegret hn h :=
  div_nonneg (sum_nonneg fun _ _ => loss_nonneg h _ _) (Nat.cast_nonneg _)

/-- A short run with no early hit pays one at every prediction. This includes
preprocessing in the budget. When T exceeds n no such short run exists. -/
private theorem no_hit (hn : 0 < n) (hT : 0 < T) (h : Fin n → Fin n)
    (hs : r.time h ≤ n / 5) (hmiss : h ∉ r.early) : r.averageRegret hn h = 1 := by
  have pay (t : Fin T) :
      loss h (r.write h (r.prediction h t)) (column h hn t.val) = 1 := by
    let u : Fin n := ⟨t.val, t.isLt.trans_le ((r.rounds h).trans (hs.trans (Nat.div_le_self _ _)))⟩
    rw [column_eq h hn u]
    apply loss_one_of_miss
    rintro ⟨j, hj, he⟩
    have hex : ∃ k, r.write h k = mark h j := ⟨r.prediction h t, he.symm⟩
    have hk := Nat.find_min' hex (show r.write h (r.prediction h t) = mark h j from he.symm)
    have hkt := lt_of_le_of_lt hk (r.inTime h t)
    apply hmiss
    refine mem_biUnion.mpr ⟨Nat.find hex, mem_range.mpr (lt_of_lt_of_le hkt hs), ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, hkt, j, (r.ordered h hk).trans ((r.before h t).trans hj),
      Nat.find_spec hex, fun _ hlt => Nat.find_min hex hlt⟩
  simp [averageRegret, pay, hT.ne']

private theorem charge (hn : 0 < n) (hT : 0 < T) (h : Fin n → Fin n) :
    (n : ℝ) ≤ (n * r.averageRegret hn h + 5 * r.time h) +
      n * (if h ∈ r.early then (1 : ℝ) else 0) := by
  have h₀ : 0 ≤ (n : ℝ) * r.averageRegret hn h :=
    mul_nonneg (Nat.cast_nonneg _) (r.average_nonneg hn h)
  have ht : (0 : ℝ) ≤ r.time h := Nat.cast_nonneg _
  by_cases he : h ∈ r.early
  · rw [ite_eq_left he, mul_one]
    linarith
  rw [ite_eq_right he, mul_zero, add_zero]
  by_cases hs : r.time h ≤ n / 5
  · rw [r.no_hit hn hT h hs he, mul_one]
    linarith
  have hlo : n ≤ 5 * r.time h := by omega
  exact le_trans (by exact_mod_cast hlo : (n : ℝ) ≤ 5 * r.time h) (le_add_of_nonneg_left h₀)

/-- Sum over all choices of the hidden marks before averaging over the seed.
No measurability assumptions on intermediate transcripts are needed. -/
theorem sum_charge (hn : 0 < n) (hT : 0 < T) :
    (∑ _h : Fin n → Fin n, (3 * (n : ℝ) / 4)) ≤
      ∑ h : Fin n → Fin n, (n * r.averageRegret hn h + 5 * (r.time h : ℝ)) := by
  have hsum := sum_le_sum (s := univ) fun h _ => r.charge hn hT h
  have hind : (∑ h : Fin n → Fin n, if h ∈ r.early then (1 : ℝ) else 0) = r.early.card := by
    rw [sum_boole]
    simp
  rw [sum_add_distrib, ← mul_sum, hind, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hb : 4 * (r.early.card : ℝ) ≤ Fintype.card (Fin n → Fin n) := by
    exact_mod_cast r.early_bound
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]

end ProbeRun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Some fixed instance realizes at least the average charge over all marks. -/
theorem probe_tradeoff {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (A : Ω → ProbeRun n T)
    (hcost : ∀ h, Integrable (fun ω => (A ω).averageRegret hn h) μ)
    (htime : ∀ h, Integrable (fun ω => ((A ω).time h : ℝ)) μ) :
    ∃ h, 3 * (n : ℝ) / 4 ≤
      n * (∫ ω, (A ω).averageRegret hn h ∂μ) + 5 * ∫ ω, ((A ω).time h : ℝ) ∂μ := by
  let score (h : Fin n → Fin n) (ω : Ω) : ℝ :=
    n * (A ω).averageRegret hn h + 5 * ((A ω).time h : ℝ)
  have hi (h) : Integrable (score h) μ :=
    ((hcost h).const_mul (n : ℝ)).add ((htime h).const_mul 5)
  have hmass : (∑ _h : Fin n → Fin n, 3 * (n : ℝ) / 4) ≤
      ∑ h : Fin n → Fin n, ∫ ω, score h ω ∂μ := by
    rw [← integral_finsetSum _ (fun h _ => hi h)]
    have hle : (fun _ : Ω => ∑ _h : Fin n → Fin n, 3 * (n : ℝ) / 4) ≤
        fun ω => ∑ h : Fin n → Fin n, score h ω :=
      fun ω => (A ω).sum_charge hn hT
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) (integrable_finsetSum _ (fun h _ => hi h)) hle
  by_contra! hall
  apply (not_lt_of_ge hmass)
  refine sum_lt_sum_of_nonempty ⟨id, mem_univ _⟩ fun h _ => ?_
  unfold score
  rw [integral_add ((hcost h).const_mul (n : ℝ)) ((htime h).const_mul 5),
    integral_const_mul, integral_const_mul]
  exact hall h

/-- The fixed-instance conclusion, in terms of the block size. The random seed
may come from any probability space. We only assume finite expectations of the
regret and the running time, as required for the real-valued integrals. -/
theorem probe_lower_bound {n T : ℕ} (hn : 0 < n) (hT : 0 < T) (A : Ω → ProbeRun n T)
    (hcost : ∀ h, Integrable (fun ω => (A ω).averageRegret hn h) μ)
    (htime : ∀ h, Integrable (fun ω => ((A ω).time h : ℝ)) μ)
    (hreg : ∀ h, (∫ ω, (A ω).averageRegret hn h ∂μ) < 1 / 2) :
    ∃ h, (n : ℝ) / 20 < ∫ ω, ((A ω).time h : ℝ) ∂μ := by
  obtain ⟨h, hh⟩ := probe_tradeoff hn hT A hcost htime
  refine ⟨h, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  linarith only [hh, mul_lt_mul_of_pos_left (hreg h) hn']

/-- Theorem 14.1 (Hazan and Koren). For N experts, paying for writing the
indices supplied to either oracle and for the predictions, some fixed zero-one
matrix and oblivious column sequence require expected time greater than √N/40.
Here n is the integer square root of N. `mark_lt` and `column_lt` ensure that
the instance fits in the matrix, and `lastMark_zero` supplies a perfect row.
The time lower bound holds even in the stronger marked-bit model. -/
theorem hazan_koren_le {N T : ℕ} (hN : 0 < N) (hT : 0 < T) (A : Ω → ProbeRun N.sqrt T)
    (hcost : ∀ h, Integrable (fun ω => (A ω).averageRegret (Nat.sqrt_pos.mpr hN) h) μ)
    (htime : ∀ h, Integrable (fun ω => ((A ω).time h : ℝ)) μ)
    (hreg : ∀ h, (∫ ω, (A ω).averageRegret (Nat.sqrt_pos.mpr hN) h ∂μ) ≤ 1 / 2) :
    ∃ h, Real.sqrt N / 40 < ∫ ω, ((A ω).time h : ℝ) ∂μ := by
  have hn := Nat.sqrt_pos.mpr hN
  obtain ⟨h, hh⟩ := probe_tradeoff hn hT A hcost htime
  refine ⟨h, ?_⟩
  have he : Real.sqrt N < (N.sqrt : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' N
  have hn' : (1 : ℝ) ≤ N.sqrt := by exact_mod_cast hn
  linarith only [he, hn', hh, mul_le_mul_of_nonneg_left (hreg h) (Nat.cast_nonneg N.sqrt)]

/-- The strict-regret version follows from the same bound at the endpoint. -/
theorem hazan_koren {N T : ℕ} (hN : 0 < N) (hT : 0 < T) (A : Ω → ProbeRun N.sqrt T)
    (hcost : ∀ h, Integrable (fun ω => (A ω).averageRegret (Nat.sqrt_pos.mpr hN) h) μ)
    (htime : ∀ h, Integrable (fun ω => ((A ω).time h : ℝ)) μ)
    (hreg : ∀ h, (∫ ω, (A ω).averageRegret (Nat.sqrt_pos.mpr hN) h ∂μ) < 1 / 2) :
    ∃ h, Real.sqrt N / 40 < ∫ ω, ((A ω).time h : ℝ) ∂μ :=
  hazan_koren_le hN hT A hcost htime (fun h => (hreg h).le)

/-- The counting argument alone, also for traces with no predictions. Outside
a set of mass at most 1/4, every early write that hits a mark is in a block
already revealed. We specialize to a clock revealing one mark per slot. -/
theorem ProbeRun.few_guesses {n : ℕ} (r : ProbeRun n 0)
    (hs : ∀ h t, r.seen h t = t) :
    ∃ bad : Finset (Fin n → Fin n), 4 * bad.card ≤ Fintype.card (Fin n → Fin n) ∧
      ∀ h ∉ bad, ∀ k < n / 5, k < r.time h → ∀ j : Fin n,
        r.write h k = mark h j → j.val < k := by
  refine ⟨r.early, r.early_bound, ?_⟩
  intro h hh k hk ht j hj
  by_contra! hkj
  have ex : ∃ l, r.write h l = mark h j := ⟨k, hj⟩
  have hle := Nat.find_min' ex hj
  apply hh
  refine mem_biUnion.mpr ⟨Nat.find ex, mem_range.mpr (hle.trans_lt hk), ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, hle.trans_lt ht, j, by rw [hs]; omega,
    Nat.find_spec ex, fun _ hlt => Nat.find_min ex hlt⟩

end LeanOCO.OracleRegret
