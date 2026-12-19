module

public import LeanOptimization.Acceleration.Coupling

/-!
# Acceleration at the last iterate

Mixing weights and step sizes change from round to round. The potential
charges only the initial dual distance. The defect theorem separates the
linear contribution of an oracle error from its quadratic contribution.
-/

@[expose] public section

namespace LeanOptimization.Acceleration

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L : ℝ} {u : E} {T : ℕ}

/-- The observed direction d can be history dependent. The first query
is the initial dual point, independent of the initial primal point. -/
structure IsFastRun (L : ℝ) (T : ℕ) (x y z d : ℕ → E) : Prop where
  query : ∀ t < T, x t = blend ((t : ℝ) / 2) (y t, z t)
  primal : ∀ t < T, y (t+1) = x t - (1 / L) • d t
  dual : ∀ t < T, z (t+1) = z t - (((t : ℝ) + 2) / (2 * L)) • d t

/-- The explicit recurrence defines a trajectory for every finite horizon. -/
theorem exists_fast (L : ℝ) (y₀ z₀ : E) (oracle : ℕ → E → E) :
    ∃ x y z : ℕ → E, y 0 = y₀ ∧ z 0 = z₀ ∧
      ∀ T, IsFastRun L T x y z (fun t => oracle t (x t)) := by
  let s : ℕ → E × E := Nat.rec (y₀, z₀) fun t p =>
    let q := blend ((t : ℝ) / 2) p
    let d := oracle t q
    (q - (1 / L) • d, p.2 - (((t : ℝ) + 2) / (2 * L)) • d)
  exact ⟨fun t => blend ((t : ℝ) / 2) (s t), fun t => (s t).1, fun t => (s t).2,
    rfl, rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

variable {x y z d : ℕ → E}

/-- The recurrence eliminates the value at the query point. -/
private theorem scaled {t X Y Z D D' e r : ℝ} (hL : 0 < L)
    (h : 2 * ((t+2) / (2*L)) * X ≤
      2 * ((t+2) / (2*L)) * (t/2) * (Y - X) +
      2 * ((t+2) / (2*L)) ^ 2 * L * (X - Z) + (D - D') +
      (2 * ((t+2) / (2*L)) * e + ((t+2) / (2*L)) ^ 2 * r)) :
    (t+2)^2 * Z + 2*L*D' ≤ t*(t+2)*Y + 2*L*D +
      (2*(t+2)*e + (t+2)^2/(2*L)*r) := by
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*L by positivity)
  field_simp at he ⊢
  linarith only [he]

/-- An arbitrary local descent defect can be used at each query. The
inequality needs support only at the primal point and the comparator. -/
theorem IsFastRun.defect (run : IsFastRun L T x y z d)
    (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    {b : ℕ → E} {δ : ℕ → ℝ}
    (hc : ∀ t < T, f (x t) + inner ℝ (b t) (y t - x t) ≤ f (y t))
    (hu : ∀ t < T, f (x t) + inner ℝ (b t) (u - x t) ≤ f u)
    (hs : ∀ t < T, ‖d t‖ ^ 2 ≤ 2 * L * (f (x t) - f (y (t+1))) + δ t) :
    ((T : ℝ) + 1) ^ 2 * (f (y T) - f u) + 2 * L * ‖z T - u‖ ^ 2 ≤
      2 * L * ‖z 0 - u‖ ^ 2 + ∑ t ∈ range T,
        (2 * ((t : ℝ) + 2) * inner ℝ (b t - d t) (z t - u) +
          ((t : ℝ) + 2) ^ 2 / (2 * L) * δ t) := by
  let p := fun t : ℕ => (if t = 0 then 0 else ((t : ℝ)+1)^2) * (f (y t) - f u) +
    2 * L * ‖z t - u‖ ^ 2
  have one (t : ℕ) (ht : t ∈ range T) :
      p (t+1) - p t ≤ 2 * ((t : ℝ) + 2) * inner ℝ (b t - d t) (z t - u) +
        ((t : ℝ) + 2) ^ 2 / (2 * L) * δ t := by
    have j := mem_range.mp ht
    have h := gap_step (η := ((t : ℝ)+2)/(2*L)) (w := z (t+1))
      (by positivity) (by positivity) (run.query t j)
      (by rw [run.dual t j]) (hc t j) (hu t j) (hs t j)
    have hh := scaled (t := t) (Y := f (y t) - f u) (Z := f (y (t+1)) - f u)
      (X := f (x t) - f u) (D := ‖z t - u‖ ^ 2) (D' := ‖z (t+1) - u‖ ^ 2)
      (e := inner ℝ (b t - d t) (z t - u)) (r := δ t) hL
      (by simpa only [sub_sub_sub_cancel_right] using h)
    simp only [p, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
    have hc' : (t : ℝ)*(t+2) ≤ if t = 0 then (0 : ℝ) else ((t : ℝ)+1)^2 := by
      split
      · subst t; simp
      · linarith
    linarith only [hh, mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr (hm (y t)))]
  have h := sum_le_sum one
  rw [sum_range_sub p] at h
  simpa only [p, hT.ne', ite_false, ite_true, zero_mul, zero_add, sub_le_iff_le_add',
    add_assoc] using h

/-- Exact accelerated descent has a final-point rate with constant 2. -/
theorem IsFastRun.exact_bound (run : IsFastRun L T x y z (fun t => g (x t)))
    (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 2 * ‖b - a‖ ^ 2) :
    f (y T) - f u ≤ 2 * L * ‖z 0 - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2 := by
  have h := run.defect hL hT hm (δ := fun _ => 0) (b := fun t => g (x t))
    (fun _ _ => hc _ _) (fun _ _ => hc _ _) (fun t ht => by
      rw [run.primal t ht, add_zero]
      exact descent hL (hs _ _))
  simp only [sub_self, inner_zero_left, mul_zero, add_zero, sum_const_zero] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * L * ‖z T - u‖ ^ 2)).trans h

/-- At half the usual smooth step, the linear oracle error is paired with
the current dual displacement. The remaining cost is quadratic in the error. -/
theorem IsFastRun.inexact (run : IsFastRun L T x y z d)
    (hL : 0 < L) (hT : 0 < T) (hm : ∀ a, f u ≤ f a)
    (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b)
    (hs : ∀ a b, f b ≤ f a + inner ℝ (g a) (b - a) + L / 4 * ‖b - a‖ ^ 2) :
    ((T : ℝ) + 1) ^ 2 * (f (y T) - f u) ≤
      2 * L * ‖z 0 - u‖ ^ 2 + ∑ t ∈ range T,
        (2 * ((t : ℝ) + 2) * inner ℝ (g (x t) - d t) (z t - u) +
          ((t : ℝ) + 2) ^ 2 / L * ‖g (x t) - d t‖ ^ 2) := by
  have h := run.defect hL hT hm (δ := fun t => 2 * ‖g (x t) - d t‖ ^ 2)
    (b := fun t => g (x t)) (fun _ _ => hc _ _) (fun _ _ => hc _ _)
    (fun t ht => by rw [run.primal t ht]; exact inexact_descent hL (hs _ _))
  refine ((le_add_of_nonneg_right (by positivity : 0 ≤ 2 * L * ‖z T - u‖ ^ 2)).trans h).trans_eq ?_
  congr 1
  exact sum_congr rfl fun _ _ => by field_simp

end LeanOptimization.Acceleration
