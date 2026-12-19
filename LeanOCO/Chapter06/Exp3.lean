module

public import LeanOCO.Chapter05.Entropy

/-!
# EXP3 with importance-weighted estimates

Hazan, *Introduction to Online Convex Optimization*, §6.2.1, Algorithm 21
and Lemma 6.3. We evaluate the expected loss by summing the finite decision
tree, with a new sampling distribution after each observed outcome. The
loss table is fixed in advance. Round zero is the first round.

Keeping the factor 1/2 in the quadratic bound for the exponential yields
a second-order estimate even for unbounded nonnegative losses.
-/

@[expose] public section

namespace LeanOCO.Chapter06.Exp3

open Finset LeanOCO.Chapter05

variable {ι : Type*} [DecidableEq ι]

/-- The selected arm and its observed scalar loss determine the estimate. -/
noncomputable def estimate (p : ι → ℝ) (i : ι) (v : ℝ) (j : ι) : ℝ :=
  if i = j then v / p i else 0

variable [Fintype ι]

/-- The same normalized exponential update as in Chapter 5. -/
noncomputable def update (η : ℝ) (p : ι → ℝ) (i : ι) (v : ℝ) : ι → ℝ :=
  expUpdate η p (estimate p i v)

/-- Exact expected cumulative loss starting from p. The branch for arm i
has probability p i and uses only the feedback ℓ 0 i in its update. -/
noncomputable def cost (η : ℝ) : ℕ → (ℕ → ι → ℝ) → (ι → ℝ) → ℝ
  | 0, _, _ => 0
  | T + 1, ℓ, p => ∑ i, p i * (ℓ 0 i +
      cost η T (fun t => ℓ (t+1)) (update η p i (ℓ 0 i)))

/-- The uniform initial distribution in Algorithm 21. -/
noncomputable def expectedLoss (η : ℝ) (T : ℕ) (ℓ : ℕ → ι → ℝ) : ℝ :=
  cost η T ℓ (fun _ => 1 / Fintype.card ι)

variable {p : ι → ℝ} {η : ℝ}

/-- The importance-weighted loss agrees with the actual loss of the draw. -/
theorem estimate_loss (hp : ∀ i, 0 < p i) (i : ι) (v : ℝ) :
    ∑ j, p j * estimate p i v j = v := by
  simp [estimate, mul_ite, mul_div_cancel₀ _ (hp i).ne']

/-- First identity in (6.1), at each state of the algorithm. -/
theorem estimate_unbiased (hp : ∀ i, 0 < p i) (a : ι → ℝ) (j : ι) :
    ∑ i, p i * estimate p i (a i) j = a j := by
  simp [estimate, mul_ite, mul_div_cancel₀ _ (hp j).ne']

/-- Second identity in (6.1). Two copies of the sampling probability
cancel the square of the inverse probability. -/
theorem estimate_second_moment (hp : ∀ i, 0 < p i) (a : ι → ℝ) :
    ∑ i, p i * ∑ j, p j * (estimate p i (a i) j) ^ 2 = ∑ i, (a i) ^ 2 := by
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp only [estimate, ite_true]
    have := hp i
    field_simp
  · intro j _ hji
    simp [estimate, Ne.symm hji]

private theorem exp_neg_bound {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have hp : 0 ≤ 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hz) hp,
    sq_nonneg (z ^ 2)]

variable [Nonempty ι]

/-- Strict positivity persists on every history, so all future estimates
can use division by the sampling probabilities. -/
theorem update_prob (hp : ∀ i, 0 < p i) (η : ℝ) (i : ι) (v : ℝ) :
    (∀ j, 0 < update η p i v j) ∧ InSimplex (update η p i v) :=
  ⟨normalize_pos (multUpdate_pos η _ hp), normalize_mem (multUpdate_pos η _ hp)⟩

omit [DecidableEq ι] in
/-- Log potential for nonnegative estimates. No upper bound on the
importance weights or lower bound on the sampling probabilities is needed. -/
theorem potential_step (hp : ∀ i, 0 < p i) (hs : InSimplex p)
    (hη : 0 ≤ η) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (j : ι) :
    η * (∑ i, p i * g i) - Real.log (expUpdate η p g j) ≤
      -Real.log (p j) + η * g j + η ^ 2 / 2 * ∑ i, p i * (g i) ^ 2 := by
  have hw := multUpdate_pos η g hp
  have hz := weight_sum_pos hw
  have hmass : ∑ i, multUpdate η p g i ≤
      ∑ i, (p i - η * (p i * g i) + η ^ 2 / 2 * (p i * g i ^ 2)) := by
    refine sum_le_sum fun i _ => ?_
    unfold multUpdate
    rw [neg_mul]
    refine (mul_le_mul_of_nonneg_left (exp_neg_bound (mul_nonneg hη (hg i))) (hp i).le).trans_eq ?_
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs.2] at hmass
  unfold expUpdate Chapter05.normalize
  rw [Real.log_div (hw j).ne' hz.ne']
  have hlog : Real.log (multUpdate η p g j) = Real.log (p j) + -η * g j := by
    rw [multUpdate, Real.log_mul (hp j).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [hmass, hlog, Real.log_le_sub_one_of_pos hz]

/-- Conditional expected potential inequality. -/
theorem expected_step (hp : ∀ i, 0 < p i) (hs : InSimplex p)
    (hη : 0 ≤ η) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (j : ι) :
    ∑ i, p i * (η * a i - Real.log (update η p i (a i) j)) ≤
      -Real.log (p j) + η * a j + η ^ 2 / 2 * ∑ i, (a i) ^ 2 := by
  have h (i : ι) : ∀ k, 0 ≤ estimate p i (a i) k := by
    intro k
    unfold estimate
    split
    · exact div_nonneg (ha i) (hp i).le
    · exact le_rfl
  have hstep (i : ι) := potential_step hp hs hη (h i) j
  simp only [estimate_loss hp] at hstep
  refine (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hstep i) (hp i).le)).trans_eq ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (p _) η, mul_left_comm (p _) (η ^ 2 / 2)]
  rw [← sum_mul, hs.2, one_mul, ← mul_sum, ← mul_sum, estimate_unbiased hp,
    estimate_second_moment hp]

variable {T : ℕ} {ℓ : ℕ → ι → ℝ}

/-- The entire continuation of the sampled process from any positive
probability vector. The comparator j stays fixed over all histories. -/
theorem cost_bound (hp : ∀ i, 0 < p i) (hs : InSimplex p) (hη : 0 ≤ η)
    (hℓ : ∀ t < T, ∀ i, 0 ≤ ℓ t i) (j : ι) :
    η * (cost η T ℓ p - ∑ t ∈ range T, ℓ t j) ≤
      -Real.log (p j) + η ^ 2 / 2 * ∑ t ∈ range T, ∑ i, (ℓ t i) ^ 2 := by
  induction T generalizing ℓ p with
  | zero =>
    have hj : p j ≤ 1 := (single_le_sum (f := p) (fun i _ => hs.1 i) (mem_univ j)).trans_eq hs.2
    simpa [cost] using Real.log_nonpos (hp j).le hj
  | succ T ih =>
    let L := ∑ t ∈ range T, ℓ (t+1) j
    let V := ∑ t ∈ range T, ∑ i, (ℓ (t+1) i) ^ 2
    let q := fun i => update η p i (ℓ 0 i)
    let C := fun i => cost η T (fun t => ℓ (t+1)) (q i)
    have htail (i : ι) : η * (C i - L) ≤ -Real.log (q i j) + η ^ 2 / 2 * V :=
      ih (ℓ := fun t => ℓ (t+1)) (update_prob hp η i (ℓ 0 i)).1
        (update_prob hp η i (ℓ 0 i)).2 (fun t ht => hℓ _ (Nat.succ_lt_succ ht))
    have hstep := expected_step hp hs hη (hℓ 0 (Nat.succ_pos T)) j
    rw [cost, sum_range_succ', sum_range_succ']
    calc
      _ = ∑ i, p i * (η * (ℓ 0 i + C i - (L + ℓ 0 j))) := by
        simp only [mul_left_comm (p _) η, ← mul_sum, mul_sub (p _), sum_sub_distrib,
          ← sum_mul, hs.2, one_mul, C, L, q]
      _ ≤ ∑ i, p i * (η * ℓ 0 i - Real.log (q i j) + (η ^ 2 / 2 * V - η * ℓ 0 j)) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
        linarith only [htail i]
      _ ≤ _ := by
        simp only [mul_add (p _), sum_add_distrib, ← sum_mul, hs.2, one_mul]
        unfold q V
        linarith only [hstep]

/-- A bound for the actual expected loss in terms of the squared entries
of the loss table. No upper bound on the losses is required here. -/
theorem regret_second_moment (hη : 0 < η) (hℓ : ∀ t < T, ∀ i, 0 ≤ ℓ t i) (j : ι) :
    expectedLoss η T ℓ - ∑ t ∈ range T, ℓ t j ≤
      Real.log (Fintype.card ι) / η + η / 2 * ∑ t ∈ range T, ∑ i, (ℓ t i) ^ 2 := by
  have hw (_ : ι) : (0 : ℝ) < 1 := zero_lt_one
  have h := cost_bound (normalize_pos (w := fun _ : ι => 1) hw)
    (normalize_mem hw) hη.le hℓ j
  rw [normalize_const zero_lt_one, Real.log_div one_ne_zero (by positivity), Real.log_one,
    zero_sub, neg_neg] at h
  apply le_of_mul_le_mul_left _ hη
  refine h.trans_eq ?_
  field_simp

/-- Lemma 6.3 before tuning. -/
theorem regret (hη : 0 < η) (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (j : ι) :
    expectedLoss η T ℓ - ∑ t ∈ range T, ℓ t j ≤
      Real.log (Fintype.card ι) / η + η / 2 * (T * (Fintype.card ι : ℝ)) := by
  refine (regret_second_moment hη (fun t ht i => (hℓ t ht i).1) j).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ _t ∈ range T, ∑ _i : ι, (1 : ℝ) := by
      refine sum_le_sum fun t ht => sum_le_sum fun i _ => ?_
      obtain ⟨hl, hu⟩ := hℓ t (mem_range.mp ht) i
      simpa using pow_le_pow_left₀ hl hu 2
    _ = _ := by simp

/-- With a single arm the expected loss equals its cumulative loss,
including at zero learning rate. -/
theorem one_arm [Subsingleton ι] (η : ℝ) (hp : ∀ i, 0 < p i) (hs : InSimplex p)
    (ℓ : ℕ → ι → ℝ) (T : ℕ) (j : ι) :
    cost η T ℓ p = ∑ t ∈ range T, ℓ t j := by
  have he (f : ι → ℝ) : ∑ i, f i = f j :=
    sum_eq_single_of_mem j (mem_univ j) fun i _ h => (h (Subsingleton.elim i j)).elim
  induction T generalizing ℓ p with
  | zero => simp [cost]
  | succ T ih =>
    rw [cost, he, ← he p, hs.2, one_mul, sum_range_succ']
    rw [ih (update_prob hp η j (ℓ 0 j)).1 (update_prob hp η j (ℓ 0 j)).2]
    exact add_comm _ _

/-- The learning rate in Lemma 6.3. -/
noncomputable def rate (n T : ℕ) : ℝ := Real.sqrt (Real.log n / (T * (n : ℝ)))

private theorem rate_identity {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    a / (k * Real.sqrt (a / b)) + k * Real.sqrt (a / b) / 2 * b =
    (1 / k + k / 2) * Real.sqrt (b * a) := by
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_div ha.le, Real.sqrt_mul hb.le]
  field_simp
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  ring

/-- The comparison to the best arm after the horizon, for any positive
multiple of the printed rate. This includes a single arm or zero rounds. -/
theorem regret_scaled {k : ℝ} (hk : 0 < k)
    (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    expectedLoss (k * rate (Fintype.card ι) T) T ℓ -
      univ.inf' univ_nonempty (fun j => ∑ t ∈ range T, ℓ t j) ≤
      (1 / k + k / 2) * Real.sqrt (T * (Fintype.card ι : ℝ) * Real.log (Fintype.card ι)) := by
  rw [sub_le_comm]
  refine le_inf' _ _ (fun j _ => sub_le_comm.mpr ?_)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [expectedLoss, cost]
  rcases lt_or_ge 1 (Fintype.card ι) with hn | hn
  · have hl := Real.log_pos (show (1 : ℝ) < Fintype.card ι by exact_mod_cast hn)
    have ht : 0 < T * (Fintype.card ι : ℝ) := by positivity
    have hη : 0 < k * rate (Fintype.card ι) T := by unfold rate; positivity
    exact (regret hη hℓ j).trans_eq (rate_identity hl ht hk)
  · have := Fintype.card_le_one_iff_subsingleton.mp hn
    have hw (_ : ι) : (0 : ℝ) < 1 := zero_lt_one
    have hh := one_arm (k * rate (Fintype.card ι) T) (normalize_pos (w := fun _ : ι => 1) hw)
      (normalize_mem hw) ℓ T j
    rw [normalize_const zero_lt_one] at hh
    rw [expectedLoss, hh, sub_self]
    positivity

/-- At the rate in Lemma 6.3 the constant improves from 2 to 3/2. -/
theorem regret_tuned (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    expectedLoss (rate (Fintype.card ι) T) T ℓ -
      univ.inf' univ_nonempty (fun j => ∑ t ∈ range T, ℓ t j) ≤
      3 / 2 * Real.sqrt (T * (Fintype.card ι : ℝ) * Real.log (Fintype.card ι)) := by
  have h := regret_scaled zero_lt_one hℓ
  rw [one_mul, show (1 : ℝ) / 1 + 1 / 2 = 3 / 2 by norm_num] at h
  exact h

/-- Multiplying the rate by √2 yields √(2 T n log n). -/
theorem regret_sqrt_two (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    expectedLoss (Real.sqrt 2 * rate (Fintype.card ι) T) T ℓ -
      univ.inf' univ_nonempty (fun j => ∑ t ∈ range T, ℓ t j) ≤
      Real.sqrt (2 * T * (Fintype.card ι : ℝ) * Real.log (Fintype.card ι)) := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have he : 1 / Real.sqrt 2 + Real.sqrt 2 / 2 = Real.sqrt 2 := by
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine (regret_scaled hp hℓ).trans_eq ?_
  rw [he, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

end LeanOCO.Chapter06.Exp3
