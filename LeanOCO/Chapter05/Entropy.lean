module

public import LeanOCO.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Negative entropy and multiplicative updates

Hazan, *Introduction to Online Convex Optimization*, §5.4.2.
We write the coordinate pairing explicitly, keeping the domain as functions
on a finite set. The base point of the divergence has positive coordinates.
Competitors may have zero coordinates, with the convention `0 * log 0 = 0`.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset
variable {ι : Type*} [Fintype ι]

/-- Probability vectors, including the boundary of the simplex. -/
def InSimplex (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

/-- Normalize weights by their total mass. -/
noncomputable def normalize (w : ι → ℝ) : ι → ℝ := fun i => w i / ∑ j, w j

/-- The unnormalized multiplication in Algorithm 15. -/
noncomputable def multUpdate (η : ℝ) (w g : ι → ℝ) : ι → ℝ :=
  fun i => w i * Real.exp (-η * g i)

/-- The normalized prediction in §5.4.2. -/
noncomputable def expUpdate (η : ℝ) (w g : ι → ℝ) : ι → ℝ :=
  normalize (multUpdate η w g)

omit [Fintype ι] in
theorem multUpdate_pos (η : ℝ) {w : ι → ℝ} (g : ι → ℝ) (hw : ∀ i, 0 < w i) (i : ι) :
    0 < multUpdate η w g i :=
  mul_pos (hw i) (Real.exp_pos _)

section
variable [Nonempty ι] {w : ι → ℝ}

theorem weight_sum_pos (hw : ∀ i, 0 < w i) : 0 < ∑ i, w i :=
  sum_pos (fun i _ => hw i) univ_nonempty

theorem normalize_pos (hw : ∀ i, 0 < w i) (i : ι) : 0 < normalize w i :=
  div_pos (hw i) (weight_sum_pos hw)

theorem normalize_mem (hw : ∀ i, 0 < w i) : InSimplex (normalize w) := by
  refine ⟨fun i => (normalize_pos hw i).le, ?_⟩
  unfold normalize
  rw [← sum_div, div_self (weight_sum_pos hw).ne']

end

/-- The regularizer in §5.4.2, including zero components. -/
noncomputable def negEntropy (x : ι → ℝ) : ℝ := ∑ i, x i * Real.log (x i)

/-- The first-order Taylor remainder in a single coordinate. -/
noncomputable def entropyTerm (a b : ℝ) : ℝ :=
  a * Real.log a - b * Real.log b - (1 + Real.log b) * (a - b)

/-- Definition 5.1 for negative entropy, written coordinatewise. -/
noncomputable def entropyDiv (x w : ι → ℝ) : ℝ := ∑ i, entropyTerm (x i) (w i)

theorem entropyDiv_eq (x w : ι → ℝ) : entropyDiv x w =
    negEntropy x - negEntropy w - ∑ i, (1 + Real.log (w i)) * (x i - w i) := by
  simp only [entropyDiv, entropyTerm, sum_sub_distrib, negEntropy]

theorem entropyTerm_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    0 < entropyTerm a b := by
  unfold entropyTerm
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    linarith only [hb]
  · have hl := Real.log_lt_sub_one_of_pos (div_pos hb h)
      (fun he => hne ((div_eq_one_iff_eq h.ne').mp he).symm)
    rw [Real.log_div hb.ne' h.ne'] at hl
    have hm := mul_lt_mul_of_pos_right hl h
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at hm
    linarith only [hm]

theorem entropyTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ entropyTerm a b := by
  by_cases h : a = b
  · simp [entropyTerm, h]
  · exact (entropyTerm_pos ha hb h).le

variable {x w : ι → ℝ}

theorem entropyDiv_pos (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i) (hne : x ≠ w) :
    0 < entropyDiv x w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact sum_pos' (fun j _ => entropyTerm_nonneg (hx j) (hw j))
    ⟨i, mem_univ i, entropyTerm_pos (hx i) (hw i) hi⟩

theorem entropyDiv_nonneg (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i) :
    0 ≤ entropyDiv x w :=
  sum_nonneg (fun i _ => entropyTerm_nonneg (hx i) (hw i))

/-- The simplex constraint makes the normalizing constant cancel. -/
theorem entropy_projection_identity [Nonempty ι] (hx : InSimplex x) (hw : ∀ i, 0 < w i) :
    entropyDiv x w = entropyDiv x (normalize w) + entropyDiv (normalize w) w := by
  have he (i : ι) : entropyTerm (x i) (w i) =
      entropyTerm (x i) (normalize w i) + entropyTerm (normalize w i) (w i) -
        Real.log (∑ j, w j) * (x i - normalize w i) := by
    have hl : Real.log (normalize w i) = Real.log (w i) - Real.log (∑ j, w j) :=
      Real.log_div (hw i).ne' (weight_sum_pos hw).ne'
    unfold entropyTerm
    rw [hl]
    ring
  unfold entropyDiv
  conv_lhs => arg 2; ext i; rw [he i]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hx.2,
    (normalize_mem hw).2, sub_self, mul_zero, sub_zero]

/-- The Bregman projection problem with feasible competitors on the closed simplex. -/
def IsEntropyProjection (w x : ι → ℝ) : Prop :=
  InSimplex x ∧ ∀ u, InSimplex u → entropyDiv x w ≤ entropyDiv u w

variable [Nonempty ι]

/-- Exercise in §5.4.2. Normalization is the unique projection, even allowing
competitors on the boundary of the simplex. -/
theorem entropy_projection_iff (hw : ∀ i, 0 < w i) :
    IsEntropyProjection w x ↔ x = normalize w := by
  constructor
  · intro hx
    by_contra hne
    have hp := entropyDiv_pos hx.1.1 (normalize_pos hw) hne
    linarith only [hp, entropy_projection_identity hx.1 hw, hx.2 _ (normalize_mem hw)]
  · rintro rfl
    refine ⟨normalize_mem hw, fun u hu => ?_⟩
    rw [entropy_projection_identity hu hw]
    exact le_add_of_nonneg_left (entropyDiv_nonneg hu.1 (normalize_pos hw))

/-- Constant positive weights project to the uniform distribution. -/
theorem normalize_const {c : ℝ} (hc : 0 < c) :
    normalize (fun _ : ι => c) = fun _ => 1 / (Fintype.card ι : ℝ) := by
  funext i
  simp only [normalize, sum_const, card_univ, nsmul_eq_mul]
  have hcard : 0 < (Fintype.card ι : ℝ) := by positivity
  field_simp

/-- Starting with the normalized or the unnormalized weights gives the same
next prediction. -/
theorem expUpdate_normalize (η : ℝ) (g : ι → ℝ) (hw : ∀ i, 0 < w i) :
    expUpdate η (normalize w) g = expUpdate η w g := by
  have he : multUpdate η (normalize w) g = fun i => multUpdate η w g i / ∑ j, w j := by
    funext i
    dsimp only [multUpdate, normalize]
    ring
  funext i
  unfold expUpdate
  rw [he]
  simp only [normalize, ← sum_div]
  exact div_div_div_cancel_right₀ (weight_sum_pos hw).ne' _ _

omit [Fintype ι] [Nonempty ι] in
/-- A logarithmic dual step is exactly multiplication by exponential factors. -/
theorem entropy_dual_step_iff {z : ι → ℝ} (η : ℝ) (g : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i) :
    (∀ i, Real.log (z i) = Real.log (w i) - η * g i) ↔ z = multUpdate η w g := by
  constructor
  · intro h
    funext i
    have he := congrArg Real.exp (h i)
    rw [Real.exp_log (hz i), sub_eq_add_neg, Real.exp_add, Real.exp_log (hw i), ← neg_mul] at he
    exact he
  · rintro rfl i
    unfold multUpdate
    rw [Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- Lazy and agile updates of Algorithm 14, followed by Bregman projection,
both give the normalized exponential update of §5.4.2. -/
theorem entropy_update_eq {w' x' : ι → ℝ} {η : ℝ} {g : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (hx : IsEntropyProjection w x) (hx' : IsEntropyProjection w' x')
    (hstep : (∀ i, Real.log (w' i) = Real.log (w i) - η * g i) ∨
      (∀ i, Real.log (w' i) = Real.log (x i) - η * g i)) :
    x' = expUpdate η x g := by
  rw [(entropy_projection_iff hw').mp hx']
  rcases hstep with h | h
  · rw [(entropy_dual_step_iff η g hw hw').mp h, (entropy_projection_iff hw).mp hx,
      expUpdate_normalize η g hw]
    rfl
  · have hp : ∀ i, 0 < x i := (entropy_projection_iff hw).mp hx ▸ normalize_pos hw
    rw [(entropy_dual_step_iff η g hp hw').mp h]
    rfl

/-- The entropy instance of Algorithm 14. Any constant positive initial
weight gives the same first prediction. Either dual update may be selected
in any round, so this also covers mixtures of the lazy and agile rules. -/
structure IsEntropyOMDRun (η : ℝ) (g x w : ℕ → ι → ℝ) (T : ℕ) : Prop where
  initial : ∃ c : ℝ, 0 < c ∧ w 0 = fun _ => c
  pos : ∀ t ≤ T, ∀ i, 0 < w t i
  project : ∀ t ≤ T, IsEntropyProjection (w t) (x t)
  step : ∀ t < T,
    (∀ i, Real.log (w (t + 1) i) = Real.log (w t i) - η * g t i) ∨
    (∀ i, Real.log (w (t + 1) i) = Real.log (x t i) - η * g t i)

section Runs
variable {η : ℝ} {g X W : ℕ → ι → ℝ} {T : ℕ}

theorem IsEntropyOMDRun.uniform (run : IsEntropyOMDRun η g X W T) :
    X 0 = fun _ => 1 / (Fintype.card ι : ℝ) := by
  obtain ⟨c, hc, he⟩ := run.initial
  have ht := Nat.zero_le T
  rw [(entropy_projection_iff (run.pos 0 ht)).mp (run.project 0 ht), he, normalize_const hc]

theorem IsEntropyOMDRun.update (run : IsEntropyOMDRun η g X W T) {t : ℕ} (ht : t < T) :
    X (t + 1) = expUpdate η (X t) (g t) :=
  entropy_update_eq (run.pos t ht.le) (run.pos (t + 1) ht)
    (run.project t ht.le) (run.project (t + 1) ht) (run.step t ht)

/-- Every play agrees with the normalized exponential update, independently
of the dual coordinate convention selected at each step. -/
theorem IsEntropyOMDRun.eq_of_expUpdate (run : IsEntropyOMDRun η g X W T)
    {Y : ℕ → ι → ℝ} (h0 : Y 0 = fun _ => 1 / (Fintype.card ι : ℝ))
    (hstep : ∀ t < T, Y (t + 1) = expUpdate η (Y t) (g t)) :
    ∀ t ≤ T, X t = Y t := by
  intro t
  induction t with
  | zero => intro _; exact run.uniform.trans h0.symm
  | succ t ih =>
    intro ht
    rw [run.update ht, hstep t ht, ih (Nat.le_of_succ_le ht)]

theorem IsEntropyOMDRun.plays_eq (run : IsEntropyOMDRun η g X W T) {Y V : ℕ → ι → ℝ}
    (other : IsEntropyOMDRun η g Y V T) : ∀ t ≤ T, X t = Y t :=
  run.eq_of_expUpdate other.uniform (fun _ ht => other.update ht)

end Runs

/-- On the simplex negative entropy lies between `-log n` and zero. -/
theorem negEntropy_bounds (hx : InSimplex x) :
    -Real.log (Fintype.card ι) ≤ negEntropy x ∧ negEntropy x ≤ 0 := by
  constructor
  · let u : ι → ℝ := fun _ => 1 / (Fintype.card ι : ℝ)
    have hu : ∀ i, 0 < u i := fun _ => by unfold u; positivity
    have hu1 : (∑ i, u i) = 1 := by
      have h := (normalize_mem (w := fun _ : ι => 1) (fun _ => zero_lt_one)).2
      rw [normalize_const zero_lt_one] at h
      exact h
    have hlog (i : ι) : Real.log (u i) = -Real.log (Fintype.card ι) := by
      rw [show u i = 1 / (Fintype.card ι : ℝ) from rfl, one_div, Real.log_inv]
    have hn := entropyDiv_nonneg hx.1 hu
    rw [entropyDiv_eq] at hn
    have hval : negEntropy u = -Real.log (Fintype.card ι) := by
      simp only [negEntropy, hlog, ← sum_mul, hu1, one_mul]
    rw [hval] at hn
    simp only [hlog, ← mul_sum, sum_sub_distrib, hx.2, hu1, sub_self, mul_zero, sub_zero] at hn
    exact sub_nonneg.mp hn
  · apply sum_nonpos
    intro i _
    have hi : x i ≤ 1 := (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2
    exact mul_nonpos_of_nonneg_of_nonpos (hx.1 i) (Real.log_nonpos (hx.1 i) hi)

/-- The regularizer diameter squared in §5.4.2 is at most `log n`. -/
theorem negEntropy_diameter {u : ι → ℝ} (hx : InSimplex x) (hu : InSimplex u) :
    negEntropy x - negEntropy u ≤ Real.log (Fintype.card ι) := by
  linarith only [(negEntropy_bounds hx).2, (negEntropy_bounds hu).1]

omit [Nonempty ι] in
/-- Exercise 5. On probability vectors the linear correction cancels,
leaving the relative entropy. The first vector may have zero coordinates. -/
theorem entropyDiv_eq_relativeEntropy (hx : InSimplex x) (hw : InSimplex w)
    (hp : ∀ i, 0 < w i) :
    entropyDiv x w = ∑ i, x i * Real.log (x i / w i) := by
  calc
    _ = ∑ i, (x i * Real.log (x i / w i) - (x i - w i)) := by
      unfold entropyDiv
      apply sum_congr rfl
      intro i _
      unfold entropyTerm
      by_cases hi : x i = 0
      · rw [hi]
        ring
      · rw [Real.log_div hi (hp i).ne']
        ring
    _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, hx.2, hw.2, sub_self, sub_zero]

/-- The diameter bound in Exercise 5 is attained by a vertex and the
uniform vector, including on the one-point simplex. -/
theorem negEntropy_diameter_attained :
    ∃ x u : ι → ℝ, InSimplex x ∧ InSimplex u ∧
      negEntropy x - negEntropy u = Real.log (Fintype.card ι) := by
  classical
  let j := Classical.arbitrary ι
  let x := fun i : ι => if i = j then (1 : ℝ) else 0
  let u := fun _ : ι => 1 / (Fintype.card ι : ℝ)
  have hx : InSimplex x := by
    constructor
    · intro i
      unfold x
      split <;> norm_num
    · simp [x]
  have hu : InSimplex u := by
    have hm := normalize_mem (w := fun _ : ι => 1) (fun _ => zero_lt_one)
    rw [normalize_const zero_lt_one] at hm
    exact hm
  have hvertex : negEntropy x = 0 := by
    apply sum_eq_zero
    intro i _
    unfold x
    split <;> simp
  have hlog (i : ι) : Real.log (u i) = -Real.log (Fintype.card ι) := by
    rw [show u i = 1 / (Fintype.card ι : ℝ) from rfl, one_div, Real.log_inv]
  have huniform : negEntropy u = -Real.log (Fintype.card ι) := by
    simp only [negEntropy, hlog, ← sum_mul, hu.2, one_mul]
  exact ⟨x, u, hx, hu, by rw [hvertex, huniform, zero_sub, neg_neg]⟩

end LeanOCO.Chapter05
