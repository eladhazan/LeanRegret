module

public import LeanOCO.Basic

/-!
# The fair random walk in the proof of Theorem 3.2

An expectation over `T` independent signs is evaluated by averaging the two
possible extensions of each history. Histories store the newest sign first.
We prove the second and fourth moment formulas and the lower bound on the
first absolute moment requested in §3.2.
-/

@[expose] public section

namespace LeanOCO.Chapter03

/-- Encode a Boolean by a signed unit cost. -/
noncomputable def coin (b : Bool) : ℝ := if b then 1 else -1

/-- The sum of the signs in the history. -/
noncomputable def walk : List Bool → ℝ
  | [] => 0
  | b :: s => coin b + walk s

/-- Uniform expectation over all binary histories of length `T`. -/
noncomputable def signMean : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | t + 1, f => signMean t (fun s => (f (true :: s) + f (false :: s)) / 2)

@[simp] theorem walk_nil : walk [] = 0 := rfl
@[simp] theorem walk_cons (b : Bool) (s : List Bool) :
    walk (b :: s) = coin b + walk s := rfl

@[simp] theorem signMean_zero (f : List Bool → ℝ) : signMean 0 f = f [] := rfl
theorem signMean_succ (t : ℕ) (f : List Bool → ℝ) :
    signMean (t + 1) f = signMean t (fun s => (f (true :: s) + f (false :: s)) / 2) := rfl

@[simp] theorem signMean_const (T : ℕ) (c : ℝ) : signMean T (fun _ => c) = c := by
  induction T generalizing c with
  | zero => rfl
  | succ t ih => rw [signMean_succ, ih]; ring

theorem signMean_add (T : ℕ) (f g : List Bool → ℝ) :
    signMean T (fun s => f s + g s) = signMean T f + signMean T g := by
  induction T generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [signMean_succ, signMean_succ t f, signMean_succ t g, ← ih]
    apply congrArg (signMean t)
    funext s
    ring

theorem signMean_mul (T : ℕ) (a : ℝ) (f : List Bool → ℝ) :
    signMean T (fun s => a * f s) = a * signMean T f := by
  induction T generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [signMean_succ, signMean_succ t f, ← ih]
    apply congrArg (signMean t)
    funext s
    ring

theorem signMean_mono {T : ℕ} {f g : List Bool → ℝ}
    (h : ∀ s : List Bool, s.length = T → f s ≤ g s) : signMean T f ≤ signMean T g := by
  induction T generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    rw [signMean_succ, signMean_succ]
    apply ih
    intro s hs
    exact div_le_div_of_nonneg_right
      (add_le_add (h (true :: s) (by simp [hs])) (h (false :: s) (by simp [hs]))) (by norm_num)

/-- A finite history attains at least the mean. -/
theorem signMean_exists_ge {T : ℕ} (f : List Bool → ℝ) :
    ∃ s : List Bool, s.length = T ∧ signMean T f ≤ f s := by
  induction T generalizing f with
  | zero => exact ⟨[], rfl, le_rfl⟩
  | succ t ih =>
    rw [signMean_succ]
    obtain ⟨s, hs, havg⟩ := ih (fun s => (f (true :: s) + f (false :: s)) / 2)
    rcases le_total (f (true :: s)) (f (false :: s)) with h | h
    · exact ⟨false :: s, by simp [hs], havg.trans (by linarith only [h])⟩
    · exact ⟨true :: s, by simp [hs], havg.trans (by linarith only [h])⟩

/-- Unit variance accumulates additively. -/
theorem signMean_walk_sq (T : ℕ) :
    signMean T (fun s => walk s ^ 2) = T := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [signMean_succ]
    calc
      _ = signMean t (fun s => walk s ^ 2 + 1) := by
        apply congrArg (signMean t)
        funext s
        simp only [walk_cons, coin, ite_true, Bool.false_eq_true, ite_false]
        ring
      _ = _ := by rw [signMean_add, ih, signMean_const, Nat.cast_succ]

/-- Fourth moment of the simple symmetric random walk. -/
theorem signMean_walk_fourth (T : ℕ) :
    signMean T (fun s => walk s ^ 4) = 3 * (T : ℝ) ^ 2 - 2 * T := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [signMean_succ]
    calc
      _ = signMean t (fun s => walk s ^ 4 + 6 * walk s ^ 2 + 1) := by
        apply congrArg (signMean t)
        funext s
        simp only [walk_cons, coin, ite_true, Bool.false_eq_true, ite_false]
        ring
      _ = _ := by
        rw [signMean_add, signMean_add, ih, signMean_mul, signMean_walk_sq,
          signMean_const, Nat.cast_succ]
        ring

/-- A pointwise polynomial bound relating the second moment to the first
absolute and fourth moments. The slack factors as `z (z-y)² (z+2y)`
where `z = |u|`. -/
private theorem moment_bound (u : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    3 * y ^ 2 * u ^ 2 ≤ u ^ 4 + 2 * y ^ 3 * |u| := by
  have h : 0 ≤ |u| * (|u| - y) ^ 2 * (|u| + 2 * y) := by positivity
  calc
    _ = 3 * y ^ 2 * |u| ^ 2 := by rw [sq_abs]
    _ ≤ |u| ^ 4 + 2 * y ^ 3 * |u| := by linarith only [h]
    _ = _ := by
      rw [show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs]
      ring

/-- The expected absolute position after `T` independent signs is at least
`√(T/3)`. This is the random-walk estimate at the end of §3.2. -/
theorem signMean_walk_abs (T : ℕ) :
    Real.sqrt T / Real.sqrt 3 ≤ signMean T (fun s => |walk s|) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hT' : (0 : ℝ) < T := by positivity
  let y := Real.sqrt 3 * Real.sqrt T
  have hy : 0 ≤ y := by unfold y; positivity
  have hy2 : y ^ 2 = 3 * (T : ℝ) := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hT'.le]
  have hy3 : y ^ 3 = 3 * (T : ℝ) * y := by rw [pow_succ, hy2]
  have hm : signMean T (fun s => 3 * y ^ 2 * walk s ^ 2) ≤
      signMean T (fun s => walk s ^ 4 + 2 * y ^ 3 * |walk s|) :=
    signMean_mono (fun s _ => moment_bound (walk s) hy)
  rw [signMean_mul, signMean_walk_sq, signMean_add, signMean_walk_fourth,
    signMean_mul, hy2, hy3] at hm
  have haux : (T : ℝ) ≤ y * signMean T (fun s => |walk s|) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 6 * T by positivity)
    linarith only [hm, hT']
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 3)).mpr
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hT')
  rw [← pow_two, Real.sq_sqrt hT'.le]
  unfold y at haux
  linarith only [haux]

end LeanOCO.Chapter03
