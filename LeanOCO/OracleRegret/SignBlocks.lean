module

public import LeanOCO.Chapter03.RandomWalk

/-!
# Independent two-expert problems on a set of labelled points

A learner's expected cost on the next loss is odd in that loss for each
fixed history. Thus the average contribution of each new fair sign is zero.
Select an entire block by averaging before observing any learner randomness.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open LeanOCO.Chapter03 Finset

variable {X : Type*} {d : ℕ} {a : ℝ}

/-- History in reverse chronological order. The stage cost sees the strictly
earlier losses and the loss being scored, in separate arguments. -/
noncomputable def totalCost (pay : List (X → ℝ) → (X → ℝ) → ℝ) : List (X → ℝ) → ℝ
  | [] => 0
  | f :: h => pay h f + totalCost pay h

private noncomputable def bitCost (decode : X → Fin d → Bool) (a : ℝ) (i : Fin d)
    (u : Bool) (x : X) : ℝ := coin u * coin (decode x i) * a

variable (pay : List (X → ℝ) → (X → ℝ) → ℝ)
  (odd : ∀ h f, pay h (-f) = -pay h f)

include odd in
private theorem block_mean (decode : X → Fin d → Bool) (a : ℝ) (i : Fin d)
    (h : List (X → ℝ)) (m : ℕ) :
    signMean m (fun s => totalCost pay (s.map (bitCost decode a i) ++ h)) =
      totalCost pay h := by
  have flip : bitCost decode a i false = -bitCost decode a i true := by
    funext x
    cases hd : decode x i <;> simp [bitCost, coin, hd]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [signMean_succ]
    refine Eq.trans ?_ ih
    apply congrArg (signMean m)
    funext s
    simp only [List.map_cons, List.cons_append, totalCost, flip, odd]
    ring

private theorem fixed_block (decode : X → Fin d → Bool) (a : ℝ) (i : Fin d)
    (h : List (X → ℝ)) (x : X) (s : List Bool) :
    totalCost (fun _ f => f x) (s.map (bitCost decode a i) ++ h) =
      walk s * coin (decode x i) * a + totalCost (fun _ f => f x) h := by
  induction s with
  | nil => simp
  | cons u s ih =>
    rw [List.map_cons, List.cons_append, totalCost, ih, walk_cons, bitCost]
    ring

include odd in
private theorem choose_block (decode : X → Fin d → Bool) (ha : 0 ≤ a) (i : Fin d)
    (h : List (X → ℝ)) (m : ℕ) :
    ∃ s : List Bool, s.length = m ∧
      totalCost pay h + a * (Real.sqrt m / Real.sqrt 3) ≤
        totalCost pay (s.map (bitCost decode a i) ++ h) + a * |walk s| := by
  obtain ⟨s, hs, hav⟩ := signMean_exists_ge (T := m)
    (fun s => totalCost pay (s.map (bitCost decode a i) ++ h) + a * |walk s|)
  refine ⟨s, hs, le_trans ?_ hav⟩
  rw [signMean_add, block_mean pay odd, signMean_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (signMean_walk_abs m) ha)

include odd in
/-- Each block fixes one bit of the comparator. All unused bits remain free.
Zero losses pad the history to the prescribed horizon. -/
theorem sign_blocks {p : (Fin d → Bool) → X} (hi : Function.Injective p)
    (ha : 0 ≤ a) (m pad : ℕ) (S : Finset (Fin d)) :
    ∃ h : List (X → ℝ), h.length = S.card * m + pad ∧ (∀ f ∈ h, ∀ x, |f x| ≤ a) ∧
      ∃ bits : Fin d → Bool, ∀ b : Fin d → Bool, (∀ j ∈ S, b j = bits j) →
        (S.card : ℝ) * (a * (Real.sqrt m / Real.sqrt 3)) ≤
          totalCost pay h - totalCost (fun _ f => f (p b)) h := by
  classical
  let decode := Function.invFun p
  have hinv : Function.LeftInverse decode p := Function.leftInverse_invFun hi
  induction S using Finset.induction_on with
  | empty =>
    have hz (h) : pay h 0 = 0 := by
      have h0 := odd h 0
      rw [neg_zero] at h0
      linarith
    refine ⟨List.replicate pad 0, by simp, ?_, fun _ => true, ?_⟩
    · intro f hf x
      rw [(List.mem_replicate.mp hf).2]
      simpa using ha
    · intro b _
      simp only [card_empty, Nat.cast_zero, zero_mul]
      induction pad with
      | zero => simp [totalCost]
      | succ n ih => simpa [List.replicate_succ, totalCost, hz] using ih
  | @insert i S hiS ih =>
    obtain ⟨h, hh, hb, bits, hbits⟩ := ih
    obtain ⟨s, hs, hav⟩ := choose_block pay odd decode ha i h m
    let best : Bool := if walk s < 0 then true else false
    have hw : walk s * coin best = -|walk s| := by
      by_cases hn : walk s < 0
      · simp [best, hn, coin, abs_of_neg hn]
      · simp [best, hn, coin, abs_of_nonneg (le_of_not_gt hn)]
    refine ⟨s.map (bitCost decode a i) ++ h, ?_, ?_,
      fun j => if j = i then best else bits j, ?_⟩
    · rw [List.length_append, List.length_map, hs, hh, card_insert_of_notMem hiS,
        Nat.add_mul, one_mul]
      omega
    · intro f hf x
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
        have hone (b) : |coin b| = 1 := by cases b <;> simp [coin]
        simp [bitCost, abs_mul, hone, abs_of_nonneg ha]
      · exact hb f hf x
    · intro b he
      have hbi : b i = best := by simpa using he i (mem_insert_self _ _)
      have hold := hbits b (by
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hiS hj
        simpa only [ite_eq_right hji] using he j (mem_insert_of_mem hj))
      rw [fixed_block, hinv b, hbi, hw, card_insert_of_notMem hiS, Nat.cast_add,
        Nat.cast_one]
      linarith only [hav, hold]

end LeanOCO.OracleRegret
