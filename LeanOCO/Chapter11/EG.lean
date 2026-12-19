module

public import LeanOCO.Chapter11.Reduction
public import LeanOCO.Chapter08.Hoeffding

/-!
# Exponential weights as the OCO player in boosting

The signed correctness cost is in {-1,+1}. Updating on it at rate η
and updating on correctness at rate 2η give identical probabilities.
-/

@[expose] public section

namespace LeanOCO.Chapter11

open Finset LeanOCO.Chapter09 LeanOCO.Chapter05

variable {m k T : ℕ} [NeZero m] {γ η β : ℝ} {X : Type*}

/-- The distribution has full support throughout all finite rounds. -/
structure Positive (m : ℕ) extends Law (Fin m) where
  pos : ∀ i, 0 < mass i

noncomputable def uniform (m : ℕ) [NeZero m] : Positive m where
  mass _ := 1 / m
  nonneg _ := by positivity
  total := by simp [NeZero.ne m]
  pos _ := div_pos one_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))

variable (p : Positive m) (r : Fin m → ℝ)

omit [NeZero m] in
theorem Positive.simplex : InSimplex p.mass := ⟨p.nonneg, p.total⟩

noncomputable def signed (r : Fin m → ℝ) (i : Fin m) : ℝ := 2 * r i - 1

/-- An exponential update on signed correctness. -/
noncomputable def advance (η : ℝ) : Positive m where
  mass := expUpdate η p.mass (signed r)
  nonneg := (normalize_mem (multUpdate_pos η (signed r) p.pos)).1
  total := (normalize_mem (multUpdate_pos η (signed r) p.pos)).2
  pos := normalize_pos (multUpdate_pos η (signed r) p.pos)

/-- The factor common to all unnormalized weights cancels. -/
theorem advance_eq_update (η : ℝ) :
    (advance p r η).mass = expUpdate (2 * η) p.mass r := by
  have he (i : Fin m) :
      multUpdate η p.mass (signed r) i = multUpdate (2 * η) p.mass r i * Real.exp η := by
    unfold multUpdate signed
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  funext i
  change multUpdate η p.mass (signed r) i / (∑ j, multUpdate η p.mass (signed r) j) = _
  simp_rw [he]
  rw [← sum_mul, mul_div_mul_right _ _ (Real.exp_pos η).ne']
  rfl

noncomputable def fixed (m : ℕ) [NeZero m] (η : ℝ) : Policy m (Positive m) where
  start := uniform m
  play := Positive.toLaw
  uniform _ := rfl
  update p r := advance p r η

omit [NeZero m] in
theorem signed_le (hr : ∀ i, r i = 0 ∨ r i = 1) (i : Fin m) : |signed r i| ≤ 1 := by
  rcases hr i with hi | hi <;> norm_num [signed, hi]

private theorem fixed_cumulative (hη : 0 < η) (i : Fin m) {cost : Fin T → Fin m → ℝ}
    (hc : ∀ t j, cost t j = 0 ∨ cost t j = 1) :
    2 * η * ((fixed m η).total T p cost - ∑ t, cost t i) ≤
      -Real.log (p.mass i) + T * (η^2 / 2) := by
  induction T generalizing p with
  | zero =>
    have h : p.mass i ≤ 1 :=
      (single_le_sum (fun j _ => p.nonneg j) (mem_univ i)).trans_eq p.total
    simpa [Policy.total] using neg_nonneg.mpr (Real.log_nonpos (p.nonneg i) h)
  | succ T ih =>
    have h := Chapter08.log_update p.simplex p.pos (signed_le (cost 0) (hc 0)) hη.le i
    have he : (∑ j, p.mass j * signed (cost 0) j) =
        2 * p.toLaw.avg (cost 0) - 1 := by
      unfold signed Law.avg
      simp only [mul_sub, mul_one, sum_sub_distrib, p.total, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [he, signed] at h
    let p' := advance p (cost 0) η
    have ht := ih p' (cost := fun t => cost t.succ) (fun t => hc t.succ)
    rw [Policy.total, Fin.sum_univ_succ, Nat.cast_succ]
    change 2 * η * (p.toLaw.avg (cost 0) +
      (fixed m η).total T p' (fun t => cost t.succ) - _) ≤ _
    change η * (2 * p.toLaw.avg (cost 0) - 1 - (2 * cost 0 i - 1)) ≤
      Real.log (p'.mass i) - Real.log (p.mass i) + η^2 / 2 at h
    linarith only [ht,h]

theorem fixed_regret (hη : 0 < η) :
    (fixed m η).Regret T (Real.log m / (2 * η) + T * η / 4) := by
  intro cost hc i
  have h := fixed_cumulative (uniform m) hη i hc
  change 2 * η * (_ - _) ≤ -Real.log (1 / (m : ℝ)) + _ at h
  rw [one_div, Real.log_inv, neg_neg] at h
  rw [show (fixed m η).start = uniform m from rfl]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * η by positivity)
  rw [mul_add, mul_add, mul_div_cancel₀ _ (by positivity)]
  linarith only [h]

/-- At correctness learning rate 4γ, more than log(m)/(2γ²)
successful weak calls suffice for strict majorities on all examples. -/
theorem eg_majority (x : Fin m → X) (y : X → Bool) (h : Fin T → X → Bool)
    (hg : 0 < γ) (ht : Real.log m < 2 * γ^2 * T)
    (hgood : (fixed m (2*γ)).Good γ T (uniform m) (fun t => correct x y (h t))) :
    ∀ i, majority h (x i) = y (x i) := by
  refine (fixed m (2*γ)).majority_correct x y h (fixed_regret (by positivity)) ?_ hgood
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  linarith only [ht]

theorem eg_training (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (hg : 0 < γ) (ht : Real.log m < 2 * γ^2 * T)
    (hw : WeakOn W x y γ β) :
    (fixed m (2*γ)).tree W x y T (uniform m) (fun qs =>
      ind (∃ i, majority (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ T * β :=
  (fixed m (2*γ)).training_error_bound W x y hw majority
    (fun h => eg_majority x y h hg ht)

end LeanOCO.Chapter11
