module

public import LeanOptimization.Acceleration.Coupling

/-!
# Restarting linear coupling

Each phase queries a fixed mixture and returns the average of its queries.
A restart keeps that average and resets the dual point to the initial anchor.
The phase length is m times a power of two. Taking m = 6 recovers OptML
Chapter 8. Taking m = 8 allows a smaller initial bound and gives a different
tradeoff between error and cost.
-/

@[expose] public section

namespace LeanOptimization.Acceleration

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {η L : ℝ} {u y z w : E} {T m : ℕ}

/-- Both updates use the same gradient, evaluated at the mixture. -/
noncomputable def step (g : E → E) (η L : ℝ) (s : E × E) : E × E :=
  let x := blend (η * L) s
  (x - (1 / L) • g x, s.2 - η • g x)

def IsPhase (g : E → E) (η L : ℝ) (y z : E) (T : ℕ) (w : E) : Prop :=
  ∃ s : ℕ → E × E, s 0 = (y, z) ∧ (∀ t < T, s (t+1) = step g η L (s t)) ∧
    w = uniformAverage T (fun t => blend (η * L) (s t))

theorem exists_phase (g : E → E) (η L : ℝ) (y z : E) (T : ℕ) :
    ∃ w, IsPhase g η L y z T w :=
  ⟨_, Nat.rec (y, z) (fun _ => step g η L), rfl, fun _ _ => rfl, rfl⟩

/-- Matching the mixing ratio to the step cancels the query value. -/
theorem fixed_step (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2)
    (hL : 0 < L) (hη : 0 < η) (s : E × E) (u : E) :
    2 * η * inner ℝ (g (blend (η * L) s)) (blend (η * L) s - u) ≤
      2 * η ^ 2 * L * (f s.1 - f (step g η L s).1) +
        (‖s.2 - u‖ ^ 2 - ‖(step g η L s).2 - u‖ ^ 2) := by
  let x := blend (η * L) s
  have h := coupled_step (d := g x) (δ := 0) (w := (step g η L s).2)
    (p := (step g η L s).1) (z := s.2) (u := u) hη.le (mul_nonneg hη.le hL.le)
    rfl le_rfl (hc x s.1) (by rw [add_zero]; exact descent hL (hs _ _))
  simp only [sub_self, inner_zero_left, mul_zero, add_zero] at h
  exact h.trans_eq (by ring)

theorem IsPhase.bound (run : IsPhase g η L y z T w)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2)
    (hL : 0 < L) (hη : 0 < η) (hm : ∀ a, f u ≤ f a) (hT : 0 < T) :
    (T : ℝ) * (f w - f u) ≤ η * L * (f y - f u) + ‖z - u‖ ^ 2 / (2 * η) := by
  obtain ⟨s, h0, hstep, rfl⟩ := run
  let x := fun t => blend (η * L) (s t)
  let p := fun t => 2 * η ^ 2 * L * f (s t).1 + ‖(s t).2 - u‖ ^ 2
  have hpos : 0 < 2 * η := by positivity
  have one (t : ℕ) (ht : t ∈ range T) : 2 * η * (f (x t) - f u) ≤ p t - p (t+1) := by
    have h := hc (x t) u
    rw [← neg_sub (x t) u, inner_neg_right] at h
    have hs' := fixed_step hc hs hL hη (s t) u
    rw [← hstep t (mem_range.mp ht)] at hs'
    unfold p x at *
    linarith only [hs', mul_le_mul_of_nonneg_left h hpos.le]
  have hsum := sum_le_sum one
  rw [← mul_sum, sum_range_sub' p] at hsum
  have hj := uniformAverage_gap (x := x) (convex_of_support hc) hT (fun _ _ => Set.mem_univ _) u
  have he : p 0 = 2 * η ^ 2 * L * f y + ‖z - u‖ ^ 2 := by simp only [p, h0]
  have hl : 2 * η ^ 2 * L * f u ≤ p T :=
    le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (hm (s T).1) (by positivity)) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add (2 * η) (η * L * (f y - f u)), mul_div_cancel₀ _ hpos.ne']
  change 2 * η * (T * (f (uniformAverage T x) - f u)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hj hpos.le, hsum, he, hl]

/-- The upper model forces the supporting vector at a minimizer to vanish. -/
theorem initial_gap
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2)
    (hL : 0 < L) (hm : ∀ a, f u ≤ f a) (z : E) :
    f z - f u ≤ L / 2 * ‖z - u‖ ^ 2 := by
  have h := descent hL (hs u (u - (1 / L) • g u))
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * L by positivity)
    (sub_nonpos.mpr (hm (u - (1 / L) • g u)))
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h.trans h0) (sq_nonneg _)))
  have hh := hs u z
  rw [hz, inner_zero_left] at hh
  linarith only [hh]

/-- The dual vector restarts at the same anchor in every phase. -/
structure IsRestarted (g : E → E) (L : ℝ) (m : ℕ) (z : E) (a : ℕ → E) : Prop where
  initial : a 0 = z
  phase : ∀ r : ℕ, IsPhase g (2 ^ r / L) L (a r) z (m * 2 ^ r) (a (r+1))

theorem exists_restarted (g : E → E) (L : ℝ) (m : ℕ) (z : E) :
    ∃ a, IsRestarted g L m z a := by
  choose out hout using fun (r : ℕ) (y : E) => exists_phase g (2^r/L) L y z (m * 2^r)
  let a : ℕ → E := Nat.rec z out
  exact ⟨a, rfl, fun r => hout r (a r)⟩

variable {a : ℕ → E} {C : ℝ}

private theorem quarter {q h j B : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hm : 0 < m) (hB : 0 ≤ B) (hc : 4*C + 2 ≤ m*C)
    (hstart : h ≤ C * L * B / q ^ 2)
    (he : m * q * j ≤ q / L * L * h + B / (2 * (q / L))) :
    j ≤ C * L * B / (q ^ 2 * 4) := by
  apply le_of_mul_le_mul_left _ (show 0 < m * q by positivity)
  calc
    _ ≤ q / L * L * (C * L * B / q ^ 2) + B / (2 * (q / L)) :=
      he.trans (add_le_add (mul_le_mul_of_nonneg_left hstart (by positivity)) le_rfl)
    _ ≤ _ := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right hc hB]

private theorem four_pow (r : ℕ) : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- If the phase length multiplier covers the reset cost, the guaranteed
gap decreases by a factor of four per phase. -/
theorem IsRestarted.rate (run : IsRestarted g L m z a)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2)
    (hL : 0 < L) (hm : ∀ a, f u ≤ f a) (hp : 0 < m)
    (hC : 1/2 ≤ C) (hcost : 4*C + 2 ≤ m*C) (R : ℕ) :
    f (a R) - f u ≤ C * L * ‖z - u‖ ^ 2 / 4 ^ R := by
  induction R with
  | zero =>
    rw [run.initial, pow_zero, div_one]
    refine (initial_gap hs hL hm z).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hC hL.le])
      (sq_nonneg _)
  | succ r ih =>
    have h := (run.phase r).bound hc hs hL (by positivity) hm (by positivity)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
    rw [pow_succ (4 : ℝ) r, four_pow]
    rw [four_pow] at ih
    exact quarter hL (by positivity : 0 < (2 : ℝ) ^ r) hp (sq_nonneg _) hcost ih h

/-- Actual number of gradient queries through the completed restarts. -/
def evaluations (m R : ℕ) : ℕ := ∑ r ∈ range R, m * 2 ^ r

theorem evaluations_add (m R : ℕ) : evaluations m R + m = m * 2 ^ R := by
  induction R with
  | zero => simp [evaluations]
  | succ r ih =>
    rw [evaluations, sum_range_succ, pow_succ]
    unfold evaluations at ih
    linarith

theorem evaluations_eq (m R : ℕ) : evaluations m R = m * (2 ^ R - 1) := by
  rw [Nat.mul_sub, mul_one, ← evaluations_add]
  omega

theorem IsRestarted.cost_bound (run : IsRestarted g L m z a)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2)
    (hL : 0 < L) (hm : ∀ a, f u ≤ f a) (hp : 0 < m)
    (hC : 1/2 ≤ C) (hcost : 4*C + 2 ≤ m*C) (R : ℕ) :
    f (a R) - f u ≤ (m : ℝ) ^ 2 * C * L * ‖z - u‖ ^ 2 / ((evaluations m R : ℝ) + m) ^ 2 := by
  have hcount : (evaluations m R : ℝ) + m = m * (2 : ℝ) ^ R := by
    exact_mod_cast evaluations_add m R
  refine (run.rate hc hs hL hm hp hC hcost R).trans_eq ?_
  rw [hcount, four_pow, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- No smaller leading coefficient follows by varying m and C under
the sufficient restart conditions in `cost_bound`. This compares those
certificates only. It makes no claim of an oracle lower bound. -/
theorem restart_coefficient_lower (hC : 1/2 ≤ C) (hcost : 4*C + 2 ≤ m*C) :
    32 ≤ (m : ℝ)^2 * C := by
  have hpos : 0 < C := by linarith
  have h := pow_le_pow_left₀ (show 0 ≤ 4*C + 2 by positivity) hcost 2
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h, sq_nonneg (4*C - 2)]

/-- A longer initial phase admits C = 1/2 and attains the coefficient
32. The choice m = 6 and C = 1 gives the coefficient 36. -/
theorem IsRestarted.eight (run : IsRestarted g L 8 z a)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2)
    (hL : 0 < L) (hm : ∀ a, f u ≤ f a) (R : ℕ) :
    f (a R) - f u ≤ 32 * L * ‖z - u‖ ^ 2 / ((evaluations 8 R : ℝ) + 8) ^ 2 := by
  convert run.cost_bound (C := 1/2) hc hs hL hm (by decide) le_rfl (by norm_num) R using 1
  norm_num

end LeanOptimization.Acceleration
