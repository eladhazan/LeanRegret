module

public import LeanOCO.Chapter11.EG

/-!
# AdaBoost

Hazan, *Introduction to Online Convex Optimization*, Algorithm 35.
The adaptive coefficient depends only on the current weighted error.
At the first error of zero or one, return the hypothesis or its negation,
respectively. Only interior errors require a logarithm.
-/

@[expose] public section

namespace LeanOCO.Chapter11.AdaBoost

open LeanOCO.Chapter09 LeanOCO.Chapter05 Finset Real
open scoped Classical

variable {X : Type*} {m k T : ℕ} [NeZero m] {γ β : ℝ}

/-- The weighted error for a correctness vector r. -/
noncomputable def error (p : Positive m) (r : Fin m → ℝ) : ℝ := 1 - p.toLaw.avg r

/-- The full sampling tree pads stopped runs. No coefficient is needed
at a stopping round, so we use zero there. -/
noncomputable def coefficient (e : ℝ) : ℝ :=
  if 0 < e ∧ e < 1 then log ((1 - e) / e) / 2 else 0

/-- The probability update of Algorithm 35. -/
noncomputable def policy (m : ℕ) [NeZero m] : Policy m (Positive m) where
  start := uniform m
  play := Positive.toLaw
  uniform _ := rfl
  update p r := advance p r (coefficient (error p r))

variable (x : Fin m → X) (y : X → Bool) (p : Positive m) (r : Fin m → ℝ)

omit [NeZero m] in
theorem error_pos {h : X → Bool} (he : ∃ i, h (x i) ≠ y (x i)) :
    0 < error p (correct x y h) := by
  obtain ⟨i,hi⟩ := he
  rw [error, accuracy_eq, sub_sub_cancel]
  have hnn : ∀ j ∈ (univ : Finset (Fin m)),
      0 ≤ p.mass j * ind (h (x j) ≠ y (x j)) :=
    fun j _ => mul_nonneg (p.nonneg j) (by unfold ind; split <;> norm_num)
  refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ i))
  simpa [ind, hi] using p.pos i

omit [NeZero m] in
theorem error_eq_zero_iff (h : X → Bool) :
    error p (correct x y h) = 0 ↔ ∀ i, h (x i) = y (x i) := by
  constructor
  · intro he i
    by_contra hi
    exact (error_pos x y p (h := h) ⟨i, hi⟩).ne' he
  · intro hi
    simp [error, Law.avg, correct, hi, p.total]

omit [NeZero m] in
theorem error_eq_one_iff (h : X → Bool) :
    error p (correct x y h) = 1 ↔ ∀ i, h (x i) ≠ y (x i) := by
  constructor
  · intro he i hi
    have hnn : ∀ j ∈ (univ : Finset (Fin m)), 0 ≤ p.mass j * correct x y h j :=
      fun j _ => mul_nonneg (p.nonneg j) (by unfold correct; split <;> norm_num)
    have ha : 0 < p.toLaw.avg (correct x y h) := by
      refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ i))
      simpa [correct, hi] using p.pos i
    unfold error at he
    linarith
  · intro hi
    simp [error, Law.avg, correct, hi]

omit [NeZero m] in
theorem mass_factor (hr : ∀ i, r i = 0 ∨ r i = 1) (a : ℝ) :
    ∑ i, multUpdate a p.mass (signed r) i =
      (1 - error p r) * exp (-a) + error p r * exp a := by
  have he (i : Fin m) : multUpdate a p.mass (signed r) i =
      p.mass i * r i * exp (-a) + (p.mass i - p.mass i * r i) * exp a := by
    rcases hr i with hi | hi <;> norm_num [multUpdate, signed, hi]
  simp only [he, sum_add_distrib, ← sum_mul, sum_sub_distrib, p.total, error, Law.avg]
  ring

/-- The adaptive coefficient makes both terms equal, giving the
squared normalizer 4ε(1−ε). -/
theorem normalizer_sq {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ((1-e) * exp (-coefficient e) + e * exp (coefficient e))^2 = 4*e*(1-e) := by
  have ha : exp (coefficient e) ^ 2 = (1-e) / e := by
    rw [sq, ← exp_add, coefficient, ite_eq_left (And.intro he he'), add_halves,
      exp_log (div_pos (by linarith) he)]
  have heq : (1-e) * exp (-coefficient e) = e * exp (coefficient e) := by
    rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos _).ne', mul_assoc, ← sq, ha]
    field_simp
  rw [heq, ← two_mul, mul_pow, mul_pow, ha]
  field_simp
  norm_num

omit [NeZero m] in
theorem mass_bound (hr : ∀ i, r i = 0 ∨ r i = 1) (hg : 0 < γ)
    (he : 0 < error p r) (ha : 1/2 + γ ≤ p.toLaw.avg r) :
    ∑ i, multUpdate (coefficient (error p r)) p.mass (signed r) i ≤ exp (-2 * γ^2) := by
  have hb : error p r ≤ 1/2 - γ := by unfold error; linarith
  rw [mass_factor p r hr]
  have hs := normalizer_sq he (by linarith)
  have hc : 4 * error p r * (1 - error p r) ≤ 1 - 4 * γ^2 := by
    nlinarith only [pow_le_pow_left₀ hg.le (show γ ≤ 1/2 - error p r by linarith) 2]
  have ht : 1 - 4 * γ^2 ≤ exp (-2 * γ^2)^2 := by
    rw [sq (exp _), ← exp_add]
    linarith only [add_one_le_exp (-2 * γ^2 + -2 * γ^2)]
  nlinarith only [hs,hc,ht,exp_pos (-2 * γ^2)]

/-- The score is the weighted signed sum used in Algorithm 35. -/
noncomputable def score : (T : ℕ) → Positive m → (Fin T → X → Bool) → X → ℝ
  | 0, _, _, _ => 0
  | T + 1, q, h, z =>
    let b := correct x y (h 0)
    coefficient (error q b) * signBit (h 0 z) +
      score T ((policy m).update q b) (fun t => h t.succ) z

/-- An exponential potential for the whole ensemble. -/
theorem potential {h : Fin T → X → Bool} (hg : 0 < γ)
    (he : ∀ t, ∃ i, h t (x i) ≠ y (x i))
    (ha : (policy m).Good γ T p (fun t => correct x y (h t))) :
    (∑ i, p.mass i * exp (-signBit (y (x i)) * score x y T p h (x i))) ≤
      exp (-2 * γ^2 * T) := by
  induction T generalizing p with
  | zero => simp [score,p.total]
  | succ T ih =>
    rw [Policy.Good] at ha
    let b := correct x y (h 0)
    let a := coefficient (error p b)
    let p' := (policy m).update p b
    let w := multUpdate a p.mass (signed b)
    let Z := ∑ i, w i
    have hz : 0 < Z := weight_sum_pos (multUpdate_pos a (signed b) p.pos)
    have hZ : Z ≤ exp (-2 * γ^2) := mass_bound p b (correct_binary x y (h 0)) hg
      (error_pos x y p (he 0)) ha.1
    let tail := fun t : Fin T => h t.succ
    have hsum (i : Fin m) :
        p.mass i * exp (-signBit (y (x i)) * score x y (T+1) p h (x i)) =
          Z * (p'.mass i * exp (-signBit (y (x i)) * score x y T p' tail (x i))) := by
      have hw : Z * p'.mass i = w i := mul_div_cancel₀ _ hz.ne'
      rw [← mul_assoc, hw]
      unfold w multUpdate
      rw [mul_assoc, ← exp_add]
      congr 2
      rw [score]
      change -signBit (y (x i)) *
        (a * signBit (h 0 (x i)) + score x y T p' tail (x i)) = _
      rw [show signed b i = signBit (y (x i)) * signBit (h 0 (x i)) from
        (correct_sign x y (h 0) i).symm]
      ring
    simp_rw [hsum]
    rw [← mul_sum, Nat.cast_succ, mul_add, mul_one, add_comm, exp_add]
    exact (mul_le_mul_of_nonneg_left (ih p' (h := tail) (fun t => he t.succ) ha.2) hz.le).trans
      (mul_le_mul_of_nonneg_right hZ (exp_pos _).le)

/-- Full support makes the stopping test independent of the current weights. -/
noncomputable def endpoints (h : Fin T → X → Bool) : Finset (Fin T) :=
  univ.filter fun t => (∀ i, h t (x i) = y (x i)) ∨ (∀ i, h t (x i) ≠ y (x i))

omit [NeZero m] in
theorem mem_endpoints_iff (h : Fin T → X → Bool) (t : Fin T) :
    t ∈ endpoints x y h ↔
      error p (correct x y (h t)) = 0 ∨ error p (correct x y (h t)) = 1 := by
  simp only [endpoints, mem_filter, mem_univ, true_and, error_eq_zero_iff, error_eq_one_iff]

noncomputable def endpointOutput (h : X → Bool) : X → Bool :=
  if ∀ i, h (x i) = y (x i) then h else fun z => !(h z)

omit [NeZero m] in
theorem endpoint_correct {h : Fin T → X → Bool} {t : Fin T} (ht : t ∈ endpoints x y h) :
    ∀ i, endpointOutput x y (h t) (x i) = y (x i) := by
  simp only [endpoints, mem_filter, mem_univ, true_and] at ht
  unfold endpointOutput
  split
  · next hp => exact hp
  · next hp =>
      intro i
      have hi := (ht.resolve_left hp) i
      exact (show ∀ a b : Bool, a ≠ b → (!a) = b by
        intro a b; cases a <;> cases b <;> simp) _ _ hi

/-- Return the first stopping round's classifier, flipped at error one.
The weighted score is needed only if all errors are interior. -/
noncomputable def ensemble (h : Fin T → X → Bool) : X → Bool :=
  if hp : (endpoints x y h).Nonempty then
    endpointOutput x y (h ((endpoints x y h).min' hp))
  else fun z => predict (score x y T (uniform m) h z)

theorem ensemble_correct {h : Fin T → X → Bool}
    (hg : 0 < γ) (ht : log m < 2 * γ^2 * T)
    (ha : (policy m).Good γ T (uniform m) (fun t => correct x y (h t))) :
    ∀ i, ensemble x y h (x i) = y (x i) := by
  unfold ensemble
  split
  · next hp => exact endpoint_correct x y (min'_mem _ hp)
  · next hp =>
      have hnp : ¬ ∃ t, ∀ i, h t (x i) = y (x i) := by
        rintro ⟨t, ht⟩
        exact hp ⟨t, mem_filter.mpr ⟨mem_univ _, Or.inl ht⟩⟩
      push Not at hnp
      have hpot := potential x y (uniform m) hg hnp ha
      intro i
      apply predict_of_margin
      by_contra! hbad
      have he : 1 ≤ exp (-signBit (y (x i)) * score x y T (uniform m) h (x i)) := by
        rw [neg_mul, one_le_exp_iff]
        linarith
      have hu := (single_le_sum (f := fun j => (uniform m).mass j *
        exp (-signBit (y (x j)) * score x y T (uniform m) h (x j)))
        (fun j _ => mul_nonneg ((uniform m).nonneg j) (exp_pos _).le)
        (mem_univ i)).trans hpot
      have hl := (le_mul_of_one_le_right ((uniform m).nonneg i) he).trans hu
      change 1 / (m : ℝ) ≤ exp (-2 * γ^2 * T) at hl
      rw [one_div, ← exp_log (show (0 : ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)), ← exp_neg, exp_le_exp] at hl
      linarith

/-- Algorithm 35 at failure budget δ/T. The coefficient selection and
prediction rule use no input γ. The analysis uses it to select T. -/
theorem algorithm35 (W : Learner X k) (hT : 0 < T) (hg : 0 < γ)
    (ht : log m < 2 * γ^2 * T) {δ : ℝ} (hw : WeakOn W x y γ (δ / T)) :
    (policy m).tree W x y T (uniform m) (fun qs =>
      ind (∃ i, ensemble x y (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ δ :=
  ((policy m).training_error_bound W x y hw (ensemble x y)
    (fun _ => ensemble_correct x y hg ht)).trans_eq (mul_div_cancel₀ _ (by positivity))

end LeanOCO.Chapter11.AdaBoost
