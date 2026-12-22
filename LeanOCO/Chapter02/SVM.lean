module

public import LeanOCO.Chapter02.Averaging

/-!
# Support vector machine training

Hazan, *Introduction to Online Convex Optimization*, §2.5, (2.8) and
Algorithm 7. We store the signed examples zᵢ = bᵢ • aᵢ. A point on the
margin is counted as active, as in the book. A bound on the actual
iterates replaces the global bounded-subgradient assumption, which
would fail on the whole space because of the quadratic regularizer.
-/

@[expose] public section

namespace LeanOCO.Chapter02.SVM

open Finset LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} (z : Fin n → E) (c : ℝ)

/-- The hinge loss for one signed example. -/
noncomputable def hinge (v x : E) : ℝ := max 0 (1 - inner ℝ v x)

/-- A signed example contributes its negative to the hinge subgradient
precisely when its margin is at most one. -/
noncomputable def active (v x : E) : E := if 1 < inner ℝ v x then 0 else v

noncomputable def objective (x : E) : ℝ :=
  c / n * ∑ i, hinge (z i) x + ‖x‖ ^ 2 / 2

noncomputable def direction (x : E) : E := (c / n) • ∑ i, active (z i) x

noncomputable def gradient (x : E) : E := x - direction z c x

/-- Algorithm 7 with the schedule 2/(t+1) in one-based indexing. -/
noncomputable def iterates : ℕ → E :=
  ogd id 0 (averagingRate 1) (fun _ => gradient z c)

noncomputable def train (T : ℕ) : E := weightedAverage T (iterates z c)

noncomputable def radius : ℝ := c / n * ∑ i, ‖z i‖

theorem hinge_support (v x y : E) :
    hinge v x - inner ℝ (active v x) (y - x) ≤ hinge v y := by
  unfold hinge active
  split
  · next h =>
      rw [inner_zero_left, sub_zero, max_eq_left (by linarith : 1 - inner ℝ v x ≤ 0)]
      exact le_max_left _ _
  · next h =>
      rw [max_eq_right (by linarith : 0 ≤ 1 - inner ℝ v x), inner_sub_right]
      linarith only [le_max_right (0 : ℝ) (1 - inner ℝ v y)]

variable {c}

theorem lower_model (hc : 0 ≤ c) (x y : E) :
    objective z c x + inner ℝ (gradient z c x) (y - x) +
      (1 : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ objective z c y := by
  have hh := sum_le_sum (s := univ) (fun i _ => hinge_support (z i) x y)
  rw [sum_sub_distrib] at hh
  unfold objective gradient direction
  rw [inner_sub_left, real_inner_smul_left, sum_inner, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm y x]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ c / n by positivity)]

theorem convex (hc : 0 ≤ c) : ConvexOn ℝ Set.univ (objective z c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let w := a • x + b • y
  have hs (v : E) : objective z c w + inner ℝ (gradient z c w) (v - w) ≤ objective z c v :=
    (le_add_of_nonneg_right (by positivity)).trans (lower_model z hc w v)
  have he : a • (x - w) + b • (y - w) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self w
  have h := add_le_add (mul_le_mul_of_nonneg_left (hs x) ha) (mul_le_mul_of_nonneg_left (hs y) hb)
  rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hab, one_mul, ← real_inner_smul_right,
    ← real_inner_smul_right, ← inner_add_right, he, inner_zero_right, add_zero] at h
  exact h

theorem direction_bound (hc : 0 ≤ c) (x : E) : ‖direction z c x‖ ≤ radius z c := by
  unfold direction radius
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c / n)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro i _
  unfold active
  split <;> simp

theorem iterates_bound (hc : 0 ≤ c) (t : ℕ) : ‖iterates z c t‖ ≤ radius z c := by
  induction t with
  | zero =>
    simp only [iterates, ogd, norm_zero, radius]
    positivity
  | succ t ih =>
    let η := averagingRate 1 t
    have hη : 0 ≤ η := by unfold η averagingRate LeanOptimization.linearRate; positivity
    have hle : η ≤ 1 := by
      unfold η averagingRate LeanOptimization.linearRate
      rw [div_le_iff₀ (by positivity)]
      simp
    let x := iterates z c t
    have he : iterates z c (t + 1) = (1 - η) • x + η • direction z c x := by
      change x - η • (x - direction z c x) = _
      rw [smul_sub, sub_smul, one_smul, sub_sub_eq_add_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hη]
    calc
      _ ≤ (1 - η) * radius z c + η * radius z c :=
        add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hle))
          (mul_le_mul_of_nonneg_left (direction_bound z hc x) hη)
      _ = radius z c := by ring

/-- The subgradients at the plays have norm at most twice the scaled
mean example norm. The resulting excess objective bound holds against
any point in the full ambient space. -/
theorem train_bound (_hn : 0 < n) (hc : 0 ≤ c) {T : ℕ} (hT : 0 < T) (u : E) :
    objective z c (train z c T) - objective z c u ≤
      8 * (c / n * ∑ i, ‖z i‖) ^ 2 / (T + 1) := by
  have hp (x : E) : IsProjection Set.univ x (id x) :=
    ⟨Set.mem_univ _, fun y _ => by simp⟩
  have run := ogd_isRun hp (Set.mem_univ (0 : E)) T (averagingRate 1) (fun _ => gradient z c)
  have hg (t : ℕ) (_ : t < T) : ‖gradient z c (iterates z c t)‖ ≤ 2 * radius z c :=
    (norm_sub_le _ _).trans ((add_le_add (iterates_bound z hc t)
      (direction_bound z hc _)).trans_eq (two_mul _).symm)
  have h := weighted_descent_bound run (convex z hc) zero_lt_one hT hg
    (Set.mem_univ u) (fun _ _ => lower_model z hc _ u)
  refine h.trans_eq ?_
  unfold radius
  ring

end LeanOCO.Chapter02.SVM
