module

public import LeanOCO.Chapter11.Reduction
public import LeanOCO.Chapter06.Explore

/-!
# Chapter 11, Exercise 1

Use the Euclidean simplex of Chapter 6 and the projected gradient
algorithm of Chapter 3 for the binary costs of Algorithm 34.
-/

@[expose] public section

namespace LeanOCO.Chapter11.Gradient

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03 LeanOCO.Chapter06.Explore LeanOCO.Chapter09

variable {X : Type*} {m k T : ℕ} {γ δ : ℝ}

private theorem norm_le_one {x : Point m} (hx : x ∈ simplex m) : ‖x‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    one_pow, ← hx.2]
  apply sum_le_sum
  intro i _
  have hi : x i ≤ 1 := (single_le_sum (f := fun j => x j)
    (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2
  rw [sq]
  exact mul_le_of_le_one_left (hx.1 i) hi

private theorem binary_norm (r : Fin m → ℝ) (hr : ∀ i, r i = 0 ∨ r i = 1) :
    ‖(WithLp.toLp 2 r : Point m)‖ ≤ Real.sqrt m := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      change r i ^ 2 ≤ 1
      rcases hr i with hi | hi <;> norm_num [hi]
    _ = _ := by simp

private theorem total_path {S : Type*} (A : Policy m S) (s : ℕ → S)
    (r : Fin T → Fin m → ℝ) (hs : ∀ t : Fin T, s (t.val + 1) = A.update (s t.val) (r t)) :
    A.total T (s 0) r = ∑ t, (A.play (s t.val)).avg (r t) := by
  induction T generalizing s with
  | zero => simp [Policy.total]
  | succ T ih =>
    rw [Policy.total, Fin.sum_univ_succ]
    have h0 : s 1 = A.update (s 0) (r 0) := hs 0
    rw [← h0]
    exact congrArg ((A.play (s 0)).avg (r 0) + ·)
      (ih (fun t => s (t+1)) (fun t => r t.succ) (fun t => hs t.succ))

abbrev State (m : ℕ) := ℕ × ↥(simplex m)

variable [NeZero m]

/-- Store the round number and the current distribution. -/
noncomputable def policy (m : ℕ) [NeZero m] : Policy m (State m) where
  start := (0, ⟨LeanOCO.Chapter06.Explore.uniform m, uniform_mem⟩)
  play s := ⟨s.2.val, s.2.property.1, s.2.property.2⟩
  uniform _ := rfl
  update s r := (s.1 + 1, ⟨_, (projection_spec (K := simplex m) ⟨_, uniform_mem⟩ simplex_closed simplex_convex
    (s.2.val - ogdRate 2 (Real.sqrt m) s.1 • (WithLp.toLp 2 r : Point m))).mem⟩)

private noncomputable def path (r : ℕ → Fin m → ℝ) : ℕ → State m
  | 0 => (policy m).start
  | t+1 => (policy m).update (path r t) (r t)

private theorem clock (r : ℕ → Fin m → ℝ) (t : ℕ) : (path r t).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (path r t).1 + 1 = t + 1
    rw [ih]

/-- Regret against every vertex of the simplex for every binary cost sequence. -/
theorem regret : (policy m).Regret T (3 * Real.sqrt m * Real.sqrt T) := by
  intro r hr i
  let c : ℕ → Fin m → ℝ := fun t => if h : t < T then r ⟨t,h⟩ else 0
  have hc (t : Fin T) : c t.val = r t := by simp [c, t.isLt]
  let g : ℕ → Point m := fun t => WithLp.toLp 2 (c t)
  let x : ℕ → Point m := fun t => (path c t).2.val
  have run : IsOGDRun (simplex m) T (ogdRate 2 (Real.sqrt m)) x g := by
    refine ⟨(path c 0).2.property, ?_⟩
    intro t _
    have hp := projection_spec (K := simplex m) ⟨_, uniform_mem⟩ simplex_closed simplex_convex
      (x t - ogdRate 2 (Real.sqrt m) (path c t).1 • g t)
    have hstep : IsProjection (simplex m)
        (x t - ogdRate 2 (Real.sqrt m) (path c t).1 • g t) (x (t+1)) := hp
    rw [clock] at hstep
    exact hstep
  have hd : ∀ a ∈ simplex m, ∀ b ∈ simplex m, ‖a - b‖ ≤ 2 := by
    intro a ha b hb
    exact (norm_sub_le a b).trans (by linarith only [norm_le_one ha, norm_le_one hb])
  have hg : ∀ t < T, ‖g t‖ ≤ Real.sqrt m := by
    intro t ht
    apply binary_norm (c t)
    rw [show c t = r ⟨t,ht⟩ from hc ⟨t,ht⟩]
    exact hr ⟨t,ht⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h := run.regret_le (f := fun t z => inner ℝ (g t) z)
    simplex_convex (by norm_num) (by positivity) hd hg (by
      intro t _ z _
      rw [inner_sub_right]
      linarith) (arm_mem i)
  rw [← Fin.sum_univ_eq_sum_range, sum_sub_distrib] at h
  have htotal : (policy m).total T (policy m).start r =
      ∑ t : Fin T, inner ℝ (g t.val) (x t.val) := by
    have hs (t : Fin T) : path c (t.val+1) = (policy m).update (path c t.val) (r t) := by
      rw [path, hc]
    refine (total_path (policy m) (path c) r hs).trans ?_
    apply sum_congr rfl
    intro t _
    rw [PiLp.inner_apply]
    unfold Law.avg
    apply sum_congr rfl
    intro j _
    simp only [Real.inner_apply, g, hc]
    exact mul_comm _ _
  have hi : (∑ t : Fin T, inner ℝ (g t.val) (arm i)) = ∑ t, r t i := by
    apply sum_congr rfl
    intro t _
    rw [real_inner_comm, arm, EuclideanSpace.inner_single_left]
    simp [g, hc]
  rw [htotal, ← hi]
  linarith only [h]

/-- Exercise 1. With projected OGD, 36m/γ² rounds suffice. -/
theorem training (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (hT : 0 < T) (hg : 0 < γ) (ht : 36 * (m : ℝ) / γ ^ 2 ≤ T)
    (hw : WeakOn W x y γ (δ / T)) :
    (policy m).tree W x y T (policy m).start (fun qs =>
      ind (∃ i, majority (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ δ := by
  refine (policy m).algorithm34 W x y hT hg regret ?_ hw
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp ht)
    (show 0 ≤ (T : ℝ) by positivity)
  rw [← sq_le_sq₀ (show 0 ≤ 3 * Real.sqrt m * Real.sqrt T by positivity)
    (show 0 ≤ (T : ℝ) * γ / 2 by positivity), div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [h]

end LeanOCO.Chapter11.Gradient
