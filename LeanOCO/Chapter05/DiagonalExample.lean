module

public import LeanOCO.Chapter05.DiagonalOpt

/-!
# A one-dimensional test of Theorem 5.12

With the step size 1 on [0,1], the coefficient √2 fails in 649 rounds.
All losses are linear. Each unprojected point is feasible, and every
post-update scale is strictly positive.

Start at zero with gradient −1. Write S for the current scale, the root
sum of squares so far. For each of the next 320 pairs, play gradients
+(32/255) S and then −(32/255) S, using the updated S for the second
gradient. Finish with eight consecutive positive steps of the same form.

Each of the last 648 gradients multiplies S by 257/255 and changes the
iterate by 32/257 in magnitude. After each pair the iterate returns to 1.
The comparator is zero. No floating-point estimates enter the proof.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset

/-- Scalar trajectories without any clipping. We track the final point,
root sum of squares and cumulative linear loss respectively. -/
private def Path (T : ℕ) (z S R : ℝ) : Prop :=
  ∃ x g : ℕ → Unit → ℝ, x 0 () = 0 ∧
    (∀ t ≤ T, x t () ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t < T, 0 < diagScale g (t+1) () ∧ x (t+1) () = diagStep 1 g t (x t) ()) ∧
    x T () = z ∧ diagScale g T () = S ∧ ∑ t ∈ range T, g t () * x t () = R

private theorem path_zero : Path 0 0 0 0 := by
  refine ⟨0, 0, rfl, ?_, ?_, rfl, diagScale_zero _ _, by simp⟩
  · intro t _
    simp
  · intro t ht
    omega

private theorem path_extend {T : ℕ} {z S R : ℝ} (p : Path T z S R) (v : ℝ)
    {z' S' : ℝ} (hS : 0 < S') (hsq : S' ^ 2 = S ^ 2 + v ^ 2)
    (hz : z' = z - v / S') (hb : z' ∈ Set.Icc (0 : ℝ) 1) :
    Path (T + 1) z' S' (R + v * z) := by
  obtain ⟨x, g, hx, hmem, hstep, hend, hscale, hsum⟩ := p
  let X : ℕ → Unit → ℝ := fun t => if t ≤ T then x t else fun _ => z'
  let G : ℕ → Unit → ℝ := fun t => if t < T then g t else fun _ => v
  have hX (t : ℕ) (ht : t ≤ T) : X t = x t := ite_eq_left ht
  have hG (t : ℕ) (ht : t < T) : G t = g t := ite_eq_left ht
  have hS0 (t : ℕ) (ht : t ≤ T) : diagScale G t () = diagScale g t () := by
    rw [diagScale.eq_1, diagScale.eq_1]
    congr 1
    exact sum_congr rfl fun s hs => by rw [hG s (lt_of_lt_of_le (mem_range.mp hs) ht)]
  have hs : diagScale G (T+1) () = S' := by
    apply (sq_eq_sq₀ (diagScale_nonneg _ _ _) hS.le).mp
    rw [diagScale_succ_sq, hS0 _ le_rfl, hscale, hsq]
    simp [G]
  refine ⟨X, G, by rw [hX 0 (Nat.zero_le T), hx], ?_, ?_, by simp [X], hs, ?_⟩
  · intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl | ht'
    · simpa [X] using hb
    · rw [hX _ (Nat.le_of_lt_succ ht')]
      exact hmem _ (Nat.le_of_lt_succ ht')
  · intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht'
    · refine ⟨hs.symm ▸ hS, ?_⟩
      rw [diagStep.eq_1, hs, hX _ le_rfl, hend, one_mul]
      simpa [X, G] using hz
    · obtain ⟨hp, he⟩ := hstep t ht'
      rw [hS0 _ ht', hX _ ht', hX _ ht'.le, diagStep.eq_1, hG _ ht', hS0 _ ht']
      exact ⟨hp, he⟩
  · rw [sum_range_succ, ← hsum, hX _ le_rfl, hend]
    congr 1
    · exact sum_congr rfl fun t ht => by rw [hG _ (mem_range.mp ht), hX _ (mem_range.mp ht).le]
    · simp [G]

private theorem path_one : Path 1 1 1 0 := by
  simpa using path_extend path_zero (-1) (z' := 1) (S' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem path_pair {T : ℕ} {S : ℝ} (p : Path T 1 S (15/16 * (S-1))) (hs : 0 < S) :
    Path (T+2) 1 ((257/255)^2 * S) (15/16 * ((257/255)^2 * S - 1)) := by
  have hp := path_extend p (32 / 255 * S) (z' := 1 - 32/257) (S' := 257/255 * S)
    (by positivity) (by ring) (by field_simp) (by norm_num)
  have hn := path_extend hp (-(32 / 255 * (257/255 * S))) (z' := 1) (S' := (257/255)^2 * S)
    (by positivity) (by ring) (by field_simp; ring) (by norm_num)
  convert hn using 1
  ring

private theorem path_pairs (n : ℕ) :
    Path (1 + 2 * n) 1 ((257/255)^(2*n)) (15/16 * ((257/255)^(2*n) - 1)) := by
  induction n with
  | zero => simpa using path_one
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, mul_comm ((257/255 : ℝ)^(2*n))]
    exact path_pair ih (by positivity)

/-- The last positive steps, measured in units of scale at the start of this phase. -/
private noncomputable def tailLoss : ℕ → ℝ
  | 0 => 0
  | n + 1 => tailLoss n + 32/255 * (257/255)^n * (1 - n * (32/257 : ℝ))

private theorem path_tail {T : ℕ} {S : ℝ} (p : Path T 1 S (15/16 * (S-1))) (hs : 0 < S)
    (n : ℕ) (hn : n ≤ 8) :
    Path (T+n) (1 - n * (32/257 : ℝ)) ((257/255)^n * S) (15/16 * (S-1) + tailLoss n * S) := by
  induction n with
  | zero => simpa [tailLoss] using p
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ 8 := by exact_mod_cast hn
    have hu : 1 - ((n+1 : ℕ) : ℝ) * (32/257) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.mem_Icc, Nat.cast_succ]
      constructor <;> linarith only [hn', Nat.cast_nonneg (α := ℝ) n]
    have hp := path_extend (ih (Nat.le_of_succ_le hn)) (32/255 * ((257/255)^n * S))
      (S' := (257/255)^(n+1) * S) (by positivity) (by rw [pow_succ]; ring)
      (by rw [Nat.cast_succ, pow_succ]; field_simp; ring) hu
    rw [tailLoss]
    convert hp using 1
    ring

private theorem final_gap {S : ℝ} (hs : 140 ≤ S) :
    Real.sqrt 2 * ((257/255)^8 * S) < 15/16 * (S-1) + tailLoss 8 * S := by
  have hroot : Real.sqrt 2 ≤ 283/200 := (Real.sqrt_le_iff.mpr (by norm_num))
  have hpos : 0 < S := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hroot
    (by positivity : 0 ≤ (257/255)^8 * S))
  norm_num [tailLoss]
  linarith only [hs]

private theorem factor_bound : (140 : ℝ) ≤ ((257:ℝ)/255)^640 := by
  rw [show (640:ℕ) = 10*64 by rfl, pow_mul]
  have h : (1081:ℝ)/1000 ≤ ((257:ℝ)/255)^10 := by norm_num
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 64)

/-- The feasible set is the scalar interval represented by one coordinate. -/
private def box1 : Set (Unit → ℝ) := {w | w () ∈ Set.Icc (0 : ℝ) 1}

private theorem box1_convex : Convex ℝ box1 := by
  intro x hx y hy a b ha hb hab
  exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab

private theorem box1_diameter (a : Unit → ℝ) (ha : a ∈ box1)
    (b : Unit → ℝ) (hb : b ∈ box1) (i : Unit) : |a i - b i| ≤ 1 := by
  cases i
  change a () ∈ Set.Icc (0 : ℝ) 1 at ha
  change b () ∈ Set.Icc (0 : ℝ) 1 at hb
  exact abs_le.mpr ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

private theorem path_to_run {T : ℕ} {z S R : ℝ} (p : Path T z S R) :
    ∃ x g, IsDiagRun box1 1 T x g ∧ x 0 = 0 ∧
      (∀ t < T, 0 < diagScale g (t+1) ()) ∧
      diagTrace g T = S ∧ ∑ t ∈ range T, g t () * x t () = R := by
  obtain ⟨x, g, hx, hm, hp, _, hs, hr⟩ := p
  refine ⟨x, g, IsDiagRun.mk hm ?_, ?_, fun t ht => (hp t ht).1, ?_, hr⟩
  · intro t ht u _
    have he := (hp t ht).2
    simpa [diagDistSq.eq_1, he] using
      mul_nonneg (hp t ht).1.le (sq_nonneg (u () - diagStep 1 g t (x t) ()))
  · funext i
    cases i
    exact hx
  · simpa [diagTrace.eq_1] using hs

/-- At the learning rate in the printed statement of Theorem 5.12,
the regret against zero exceeds √2 times the root optimal fixed cost.
Every post-update metric is positive definite in this example. -/
theorem diag_printed_bound_counterexample :
    let K : Set (Unit → ℝ) := {w | w () ∈ Set.Icc (0 : ℝ) 1}
    Convex ℝ K ∧ (0 : Unit → ℝ) ∈ K ∧ (1 : Unit → ℝ) ∈ K ∧
    (∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ 1) ∧
    ∃ x g, IsDiagRun K 1 649 x g ∧ x 0 = 0 ∧
      (∀ t < 649, 0 < diagScale g (t+1) ()) ∧
      let f := fun t (z : Unit → ℝ) => g t () * z ()
      (∀ t < 649, ∀ u ∈ K, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) ∧
      Real.sqrt 2 * 1 * Real.sqrt (diagFixedMinimum g 649) < ∑ t ∈ range 649, (f t (x t) - f t 0) := by
  have hp := path_tail (path_pairs 320) (by positivity) 8 le_rfl
  obtain ⟨x, g, hrun, hx, hpos, hs, hr⟩ := path_to_run hp
  refine ⟨box1_convex, by simp, by simp, box1_diameter, x, g, hrun, hx, hpos, ?_, ?_⟩
  · intro t _ u _
    simp [mul_sub]
  · rw [sqrt_diagFixedMinimum]
    change Real.sqrt 2 * 1 * diagTrace g 649 <
      ∑ t ∈ range 649, (g t () * x t () - g t () * 0)
    simp only [mul_zero, sub_zero, mul_one]
    rw [show diagTrace g 649 = _ from hs,
      show (∑ t ∈ range 649, g t () * x t ()) = _ from hr]
    exact final_gap factor_bound

end LeanOCO.Chapter05
