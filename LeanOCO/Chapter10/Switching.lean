module

public import LeanOCO.Chapter05.Euclidean

/-!
# Linear interval regret after a single switch

Chapter 10, Exercises 2 and 3. Use the domain [0,1] and zero-based time
as in Chapter 3. The last block has optimal fixed decision 1 in both
examples. All gradients have magnitude at most one.
-/

@[expose] public section

namespace LeanOCO.Chapter10.Switching

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03 LeanOCO.Chapter05

variable {m n : ℕ} {η : ℕ → ℝ} {x : ℕ → ℝ}

/-- The minimizer moves from 0 to 1 at time m. -/
noncomputable def target (m t : ℕ) : ℝ := if t < m then 0 else 1

noncomputable def quadratic (m t : ℕ) (u : ℝ) := (u - target m t)^2 / 2

/-- The strong subgradient inequality of Theorem 3.3 holds with equality. -/
theorem strong_support (m t : ℕ) (u v : ℝ) :
    quadratic m t u + inner ℝ (u - target m t) (v - u) + ‖v - u‖^2 / 2 =
      quadratic m t v := by
  simp only [quadratic, Real.inner_apply, Real.norm_eq_abs, sq_abs]
  ring

theorem gradient_bound (m t : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖u - target m t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  unfold target
  split <;> constructor <;> linarith only [hu.1, hu.2]

/-- If each step after the switch is at most 1/(2n), the learner cannot
cross the midpoint in the remaining n rounds. -/
theorem strong_interval (hn : 0 < n)
    (run : IsOGDRun (Set.Icc 0 1) (m+n) η x (fun t => x t - target m t))
    (hx : x 0 = 0) (hs : ∀ t ∈ Ico m (m+n), 0 ≤ η t ∧ 2*(n : ℝ)*η t ≤ 1) :
    (n : ℝ)/8 ≤ ∑ t ∈ Ico m (m+n), (quadratic m t (x t) - quadratic m t 1) := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hstart : ∀ t ≤ m, x t = 0 := by
    intro t
    induction t with
    | zero => exact fun _ => hx
    | succ t ih =>
      intro ht
      have hp := (run.step t (by omega)).minimizes 0 hzero
      have hlt : t < m := ht
      simp [target, hlt, ih hlt.le] at hp
      exact hp
  have hmove (t : ℕ) (ht : t ∈ Ico m (m+n)) : x (t+1) ≤ x t + η t := by
    obtain ⟨hm,ht'⟩ := mem_Ico.mp ht
    have hmem := run.mem t ht'.le
    have he := (hs t ht).1
    have hpos : 0 ≤ x t - η t * (x t - 1) :=
      sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hmem.2)).trans hmem.1)
    have hproj := (run.step t ht').norm_sub_le (convex_Icc (0 : ℝ) 1) hzero
    simp only [target, ite_eq_right (not_lt.mpr hm), smul_eq_mul, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg hpos] at hproj
    linarith only [le_abs_self (x (t+1)), hproj, mul_nonneg he hmem.1]
  have hbound : ∀ j ≤ n, 2 * (n : ℝ) * x (m+j) ≤ j := by
    intro j
    induction j with
    | zero => intro _; simp [hstart m le_rfl]
    | succ j ih =>
      intro hj
      have ht : m+j ∈ Ico m (m+n) := mem_Ico.mpr ⟨by omega, by omega⟩
      rw [show m + j.succ = m+j+1 by omega, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_left (hmove _ ht) (by positivity : 0 ≤ 2 * (n : ℝ))
      linarith only [h, (hs _ ht).2, ih (by omega)]
  calc
    _ = ∑ _t ∈ Ico m (m+n), (1/8 : ℝ) := by
      rw [sum_const, Nat.card_Ico, show m+n-m = n by omega, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hm,ht'⟩ := mem_Ico.mp ht
      have h := hbound (t-m) (by omega)
      rw [show m + (t-m) = t by omega] at h
      have hj : ((t-m : ℕ) : ℝ) ≤ n := by exact_mod_cast (show t-m ≤ n by omega)
      have hx' : x t ≤ 1/2 := by
        apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (n : ℝ))
        linarith only [h, hj]
      simp only [quadratic, target, ite_eq_right (not_lt.mpr hm)]
      linarith only [hx', sq_nonneg (x t - 1/2)]

/-- Exercise 3. At horizon 3n, the last n rounds cost at least T/24. -/
theorem strong_ogd_lower (hn : 0 < n)
    (run : IsOGDRun (Set.Icc 0 1) (2*n+n) (ogdStrongRate 1) x
      (fun t => x t - target (2*n) t)) (hx : x 0 = 0) :
    (n : ℝ)/8 ≤
      ∑ t ∈ Ico (2*n) (2*n+n), (quadratic (2*n) t (x t) - quadratic (2*n) t 1) := by
  apply strong_interval hn run hx
  intro t ht
  have h : 2 * (n : ℝ) ≤ t := by exact_mod_cast (mem_Ico.mp ht).1
  unfold ogdStrongRate LeanOptimization.strongRate
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h]

/-- Linear losses reverse direction after n rounds. -/
noncomputable def slope (n t : ℕ) : ℝ := if t < n then 1 else -1

noncomputable def lazyState (n : ℕ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => lazyState n η t - η t * slope n t

/-- The unprojected state is still nonpositive throughout the second block. -/
theorem lazy_run (hη : ∀ t, 0 ≤ η t) (hd : Antitone η) (t : ℕ) (ht : t ≤ n+n) :
    IsProjection (Set.Icc 0 1) (lazyState n η t) 0 := by
  have hfirst : ∀ j ≤ n, lazyState n η j ≤ -(j : ℝ) * η n := by
    intro j
    induction j with
    | zero => intro _; simp [lazyState]
    | succ j ih =>
      intro hj
      have hlt : j < n := hj
      rw [lazyState, slope, ite_eq_left hlt, Nat.cast_succ]
      linarith only [ih hlt.le, hd hlt.le]
  have hlast (j : ℕ) : lazyState n η (n+j) ≤ ((j : ℝ) - n) * η n := by
    induction j with
    | zero => simpa using hfirst n le_rfl
    | succ j ih =>
      have hge : n ≤ n+j := by omega
      rw [show n + j.succ = n+j+1 by omega, lazyState, slope, ite_eq_right (not_lt.mpr hge), Nat.cast_succ]
      linarith only [ih, hd hge]
  have hy : lazyState n η t ≤ 0 := by
    by_cases h : t ≤ n
    · exact (hfirst t h).trans (mul_nonpos_of_nonpos_of_nonneg (by simp) (hη n))
    · have h' := hlast (t-n)
      rw [show n + (t-n) = t by omega] at h'
      have hj : ((t-n : ℕ) : ℝ) ≤ n := by exact_mod_cast (show t-n ≤ n by omega)
      exact h'.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) (hη n))
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  intro z hz
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hy,
    abs_of_nonpos (sub_nonpos.mpr (hy.trans hz.1))]
  linarith only [hz.1]

/-- Exercise 2. Any nonincreasing nonnegative schedule stays at zero
for all 2n rounds and loses n against the endpoint 1 on the last n. -/
theorem lazy_lower (hη : ∀ t, 0 ≤ η t) (hd : Antitone η)
    (hp : ∀ t < n+n, IsProjection (Set.Icc 0 1) (lazyState n η t) (x t)) :
    ∑ t ∈ Ico n (n+n), (slope n t * x t - slope n t * 1) = (n : ℝ) := by
  calc
    _ = ∑ _t ∈ Ico n (n+n), (1 : ℝ) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
      have he := (hp t h₂).unique (lazy_run hη hd t h₂.le) (convex_Icc (0 : ℝ) 1)
      simp [slope, not_lt.mpr h₁, he]
    _ = _ := by rw [sum_const, Nat.card_Ico, show n+n-n = n by omega, nsmul_eq_mul, mul_one]

/-- The same step sizes as in the adaptive OGD upper bound. -/
theorem lazy_ogd_lower
    (hp : ∀ t < n+n, IsProjection (Set.Icc 0 1) (lazyState n (ogdRate 1 1) t) (x t)) :
    ∑ t ∈ Ico n (n+n), (slope n t * x t - slope n t * 1) = (n : ℝ) := by
  refine lazy_lower (fun t => ?_) ?_ hp
  · unfold ogdRate LeanOptimization.convexRate
    positivity
  · intro i j hij
    simp only [ogdRate, LeanOptimization.convexRate, one_mul]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    apply Real.sqrt_le_sqrt
    exact add_le_add (by exact_mod_cast hij) le_rfl

end LeanOCO.Chapter10.Switching
