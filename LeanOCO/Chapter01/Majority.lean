module

public import LeanOCO.Chapter01.Experts

/-!
# Weighted majority

Lemmas 1.3 and 1.4 and Theorem 1.2. The two predictors use the same
weights. They differ only in whether they take the majority vote or
sample an expert. The deterministic predictor breaks ties toward true.
-/

@[expose] public section

namespace LeanOCO.Chapter01

open LeanOCO.Chapter05 Finset
open Real (log)

/-- The scalar estimate controlling the comparator's discount. -/
theorem discount_log {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    -(ε + ε^2) ≤ log (1-ε) := by
  have hp : 0 < 1 - ε := by linarith
  rw [← Real.exp_le_exp, Real.exp_log hp, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have he2 : ε^2 ≤ 1/4 := by nlinarith
  have he3 : ε^3 ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_left he2 he.le]
  have h : 0 ≤ ε^2 * (1 - ε - ε^2 - ε^3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hee := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ε + ε^2 by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left hee hp.le]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {ε : ℝ} {a : ℕ → ι → Bool} {y : ℕ → Bool} {T : ℕ}

/-- The algorithm sees the votes a at the start of the round, then learns y. -/
def errors (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) (i : ι) : ℝ :=
  mistake (a t i) (y t)

/-- Exponential weights with rate -log(1-ε) implement the exact discount. -/
noncomputable def wm (ε : ℝ) (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) : ι → ℝ :=
  egPlay (-log (1 - ε)) (errors a y) t

theorem wm_pos (ε : ℝ) (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) (i : ι) :
    0 < wm ε a y t i := normalize_pos (egWeights_pos _ _ _) i

theorem wm_simplex (ε : ℝ) (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) :
    InSimplex (wm ε a y t) := egPlay_mem _ _ _

omit [Fintype ι] [Nonempty ι] in
theorem discount_eq (he' : ε ≤ 1/2) (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) (i : ι) :
    Real.exp (- -log (1-ε) * errors a y t i) = 1 - ε * errors a y t i := by
  unfold errors mistake
  split
  · simp
  · simp [Real.exp_log (by linarith : 0 < 1 - ε)]

theorem wm_update (he' : ε ≤ 1/2) (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) (i : ι) :
    wm ε a y (t+1) i = (wm ε a y t i * (1 - ε * errors a y t i)) /
      (∑ j, wm ε a y t j * (1 - ε * errors a y t j)) := by
  unfold wm
  rw [egPlay_next]
  simp only [expUpdate, Chapter05.normalize, multUpdate, discount_eq he']

theorem wm_potential (he : 0 < ε) (he' : ε ≤ 1/2)
    (a : ℕ → ι → Bool) (y : ℕ → Bool) (t : ℕ) (i : ι) :
    ε * (∑ j, wm ε a y t j * errors a y t j) - log (wm ε a y (t+1) i) ≤
      -log (wm ε a y t i) + (ε + ε^2) * errors a y t i := by
  let p := wm ε a y t
  let e := errors a y t
  have hd (j : ι) : 0 < 1 - ε * e j := by
    rw [show 1 - ε * e j = _ from (discount_eq he' a y t j).symm]
    exact Real.exp_pos _
  have hw (j : ι) : 0 < p j * (1 - ε * e j) := mul_pos (wm_pos _ _ _ _ j) (hd j)
  have ht := sum_pos (s := univ) (fun j _ => hw j) univ_nonempty
  have hmass : ∑ j, p j * (1 - ε * e j) = 1 - ε * (∑ j, p j * e j) := by
    rw [mul_sum]
    conv_rhs => lhs; rw [← (show ∑ j, p j = 1 from (wm_simplex ε a y t).2)]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hb : -(ε + ε^2) * e i ≤ log (1 - ε * e i) := by
    unfold e errors mistake
    split
    · simp
    · simpa only [mul_one] using discount_log he he'
  have hl := Real.log_le_sub_one_of_pos ht
  rw [wm_update he', Real.log_div (hw i).ne' ht.ne',
    Real.log_mul (wm_pos _ _ _ _ i).ne' (hd i).ne']
  unfold p e at hmass hl hb
  linarith only [hmass, hl, hb]

/-- Keeping the terminal log probability makes strictness transparent. -/
theorem rwm_refined (he : 0 < ε) (he' : ε ≤ 1/2) (a : ℕ → ι → Bool)
    (y : ℕ → Bool) (T : ℕ) (i : ι) :
    sampledLoss (wm ε a y) (errors a y) T ≤
      (1+ε) * (∑ t ∈ range T, errors a y t i) +
        (log (Fintype.card ι) + log (wm ε a y T i)) / ε := by
  have h := sum_potential (p := wm ε a y) (T := T)
    (loss := fun t => ε * ∑ j, wm ε a y t j * errors a y t j)
    (charge := fun t => (ε+ε^2) * errors a y t i)
    i (egPlay_initial _ _ i) (fun t _ => wm_potential he he' a y t i)
  rw [← mul_sum, ← mul_sum] at h
  rw [sampledLoss_eq (wm_simplex _ _ _)]
  apply le_of_mul_le_mul_left _ he
  rw [mul_add, mul_div_cancel₀ _ he.ne']
  linarith only [h]

/-- Lemma 1.4 against every expert. -/
theorem rwm (he : 0 < ε) (he' : ε ≤ 1/2) (a : ℕ → ι → Bool)
    (y : ℕ → Bool) (T : ℕ) (i : ι) :
    sampledLoss (wm ε a y) (errors a y) T ≤
      (1+ε) * (∑ t ∈ range T, errors a y t i) + log (Fintype.card ι) / ε := by
  refine (rwm_refined he he' a y T i).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ he.le))
  exact add_le_of_nonpos_right (log_nonpos_of_simplex (wm_simplex _ _ _ _) _)

noncomputable def majority (p : ι → ℝ) (votes : ι → Bool) : Bool :=
  if (∑ i, p i * mistake (votes i) false) ≥ 1/2 then true else false

omit [Nonempty ι] in
theorem majority_step {p : ι → ℝ} (hp : InSimplex p) (v : ι → Bool) (b : Bool) :
    mistake (majority p v) b ≤ 2 * ∑ i, p i * mistake (v i) b := by
  have hs : (∑ i, p i * mistake (v i) false) + (∑ i, p i * mistake (v i) true) = 1 := by
    rw [← sum_add_distrib, ← hp.2]
    refine sum_congr rfl fun i _ => ?_
    cases v i <;> simp [mistake]
  have hn (z : Bool) : 0 ≤ ∑ i, p i * mistake (v i) z :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 _) (by unfold mistake; split <;> norm_num)
  unfold majority
  split <;> cases b <;> norm_num [show mistake true true = 0 by rfl,
    show mistake false false = 0 by rfl, show mistake false true = 1 by rfl,
    show mistake true false = 1 by rfl] <;> linarith [hn false, hn true]

noncomputable def mistakes (ε : ℝ) (a : ℕ → ι → Bool) (y : ℕ → Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, mistake (majority (wm ε a y t) (a t)) (y t)

theorem mistakes_le_expected (ε : ℝ) (a : ℕ → ι → Bool) (y : ℕ → Bool) (T : ℕ) :
    mistakes ε a y T ≤ 2 * sampledLoss (wm ε a y) (errors a y) T := by
  rw [sampledLoss_eq (wm_simplex _ _ _), mul_sum]
  exact sum_le_sum fun t _ => majority_step (wm_simplex _ _ _ _) (a t) (y t)

/-- Lemma 1.3. -/
theorem weighted_majority (he : 0 < ε) (he' : ε ≤ 1/2)
    (a : ℕ → ι → Bool) (y : ℕ → Bool) (T : ℕ) (i : ι) :
    mistakes ε a y T ≤ 2 * (1+ε) * (∑ t ∈ range T, errors a y t i) +
      2 * log (Fintype.card ι) / ε := by
  rw [mul_div_assoc]
  linarith only [mistakes_le_expected ε a y T, rwm he he' a y T i]

/-- Theorem 1.2, including the strict deterministic estimate when there
is a second expert. For a single perfect expert both sides equal zero. -/
theorem expert_guarantees (he : 0 < ε) (he' : ε ≤ 1/2) (hn : 1 < Fintype.card ι)
    (a : ℕ → ι → Bool) (y : ℕ → Bool) (T : ℕ) :
    ∃ L : ℝ, (∃ i, (∑ t ∈ range T, errors a y t i) = L) ∧
      (∀ j, L ≤ ∑ t ∈ range T, errors a y t j) ∧
      mistakes ε a y T < 2 * (1+ε) * L + 2 * log (Fintype.card ι) / ε ∧
      sampledLoss (wm ε a y) (errors a y) T ≤ (1+ε) * L + log (Fintype.card ι) / ε := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => ∑ t ∈ range T, errors a y t j) univ_nonempty
  refine ⟨_, ⟨i, rfl⟩, fun j => hi j (mem_univ _), ?_, rwm he he' a y T i⟩
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hsmall : wm ε a y T i < 1 := by
    classical
    have h := sum_le_sum_of_subset_of_nonneg
      (show ({i,j} : Finset ι) ⊆ univ from subset_univ _) (f := wm ε a y T)
      (fun z _ _ => (wm_pos ε a y T z).le)
    rw [sum_pair hj.symm, (wm_simplex ε a y T).2] at h
    linarith only [h, wm_pos ε a y T j]
  have hh := div_neg_of_neg_of_pos (Real.log_neg (wm_pos _ _ _ _ _) hsmall) he
  have hr := rwm_refined he he' a y T i
  rw [add_div] at hr
  rw [mul_div_assoc]
  linarith only [hr, hh, mistakes_le_expected ε a y T]

end LeanOCO.Chapter01
