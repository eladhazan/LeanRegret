module

public import LeanOCO.Chapter02.SVM
public import LeanOCO.Chapter09.Generalization
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Chapter 9, Exercise 4

Store each labeled example as its signed feature vector. Run projected
OGD on the original hinge losses, normalizing only for Theorem 9.5.
The returned hypothesis is the mean of the pre-update predictions.
-/

@[expose] public section

namespace LeanOCO.Chapter09.Hinge

open Finset Metric Real LeanOCO.Chapter02 LeanOCO.Chapter02.SVM LeanOCO.Chapter03
open scoped Classical

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : ℕ} {B : ℝ} {v : Z → E} {proj : E → E}

theorem signed_norm {x : E} (hx : ‖x‖ ≤ 1) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    ‖y • x‖ ≤ 1 := by
  rcases hy with rfl | rfl <;> simpa using hx

noncomputable def loss (v : Z → E) (w : E) (z : Z) := hinge (v z) w

noncomputable def scaled (B : ℝ) (v : Z → E) (w : E) (z : Z) :=
  loss v w z / (1 + B)

theorem scaled_mem (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1)
    (w : E) (hw : w ∈ closedBall 0 B) (z : Z) :
    scaled B v w z ∈ Set.Icc (0 : ℝ) 1 := by
  have hw' : ‖w‖ ≤ B := by simpa [mem_closedBall] using hw
  have hi := (abs_real_inner_le_norm (v z) w).trans
    (mul_le_of_le_one_left (norm_nonneg w) (hv z))
  unfold scaled loss hinge
  refine ⟨div_nonneg (le_max_left _ _) (by positivity), (div_le_iff₀ (by positivity)).2 ?_⟩
  rw [one_mul]
  exact max_le (by positivity) (by linarith only [(abs_le.mp hi).1, hw'])

theorem scaled_convex (hB : 0 < B) (v : Z → E) (z : Z) :
    ConvexOn ℝ (closedBall (0 : E) B) (fun w => scaled B v w z) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [scaled, loss, hinge, smul_eq_mul, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
    (mul_nonneg hb (le_max_left _ _))) ?_
  linarith only [hab, mul_le_mul_of_nonneg_left (le_max_right 0 (1 - inner ℝ (v z) x)) ha,
    mul_le_mul_of_nonneg_left (le_max_right 0 (1 - inner ℝ (v z) y)) hb]

noncomputable def feature (v : Z → E) (s : Fin T → Z) (t : ℕ) : E :=
  if h : t < T then v (s ⟨t,h⟩) else 0

omit [InnerProductSpace ℝ E] in
private theorem feature_at (v : Z → E) (s : Fin T → Z) (t : Fin T) :
    feature v s t.val = v (s t) := by
  rw [feature, dite_eq_left t.isLt]

/-- Algorithm 8 with diameter 2B and subgradient norm at most one. -/
noncomputable def path (B : ℝ) (v : Z → E) (proj : E → E) (s : Fin T → Z) : ℕ → E :=
  ogd proj 0 (ogdRate (2*B) 1) (fun t w => -active (feature v s t) w)

noncomputable def play (B : ℝ) (v : Z → E) (proj : E → E)
    (t : Fin T) (s : Fin T → Z) : E := path B v proj s t.val

theorem predictable (B : ℝ) (v : Z → E) (proj : E → E) :
    Predictable (play (T := T) B v proj) := by
  intro t s s' h
  have he (n : ℕ) (hn : n ≤ t.val) : path B v proj s n = path B v proj s' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n < T := lt_trans (show n < t.val from hn) t.isLt
      have hf : feature v s n = feature v s' n := by
        simp only [feature, dite_eq_left hn', h ⟨n,hn'⟩ (show n < t.val from hn)]
      have hp := ih (Nat.le_of_succ_le hn)
      unfold path at hp ⊢
      simp only [ogd, hp, hf]
  exact he t.val le_rfl

private theorem run (hB : 0 < B)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w)) (v : Z → E) (s : Fin T → Z) :
    IsOGDRun (closedBall 0 B) T (ogdRate (2*B) 1) (path B v proj s)
      (fun t => -active (feature v s t) (path B v proj s t)) :=
  ogd_isRun hp (mem_closedBall_self hB.le) T (ogdRate (2*B) 1)
    (fun t w => -active (feature v s t) w)

theorem batch_feasible (hB : 0 < B) (v : Z → E)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w)) (hT : 0 < T) (s : Fin T → Z) :
    batch (play B v proj) s ∈ closedBall 0 B :=
  batch_mem (x := play B v proj) (convex_closedBall _ _) hT
    (fun t r => (run hB hp v r).mem t.val t.isLt.le) s

theorem regret (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w))
    {u : E} (hu : u ∈ closedBall 0 B) (s : Fin T → Z) :
    ∑ t, (loss v (play B v proj t s) (s t) - loss v u (s t)) ≤ 3 * B * √T := by
  have hd : ∀ a ∈ closedBall (0 : E) B, ∀ b ∈ closedBall (0 : E) B, ‖a - b‖ ≤ 2*B := by
    intro a ha b hb
    have ha' : ‖a‖ ≤ B := by simpa [mem_closedBall] using ha
    have hb' : ‖b‖ ≤ B := by simpa [mem_closedBall] using hb
    exact (norm_sub_le _ _).trans ((add_le_add ha' hb').trans_eq (two_mul B).symm)
  have h := (run hB hp v s).regret_le (f := fun t => hinge (feature v s t))
    (convex_closedBall _ _) (by positivity) zero_lt_one hd (by
      intro t ht
      rw [norm_neg]
      unfold active
      split
      · simp
      · simpa only [feature, dite_eq_left ht] using hv (s ⟨t,ht⟩)) (by
      intro t _ w _
      rw [inner_neg_left, ← sub_eq_add_neg]
      exact hinge_support _ _ _) hu
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [feature_at] at h
  exact h.trans_eq (by ring)

/-- Exercise 4. Excess hinge loss above ε has probability at most δ
against any fixed feasible comparator, including a risk minimizer. -/
theorem confidence [Fintype Z] (p : Law Z) (hB : 0 < B) (hv : ∀ z, ‖v z‖ ≤ 1)
    (hp : ∀ w, IsProjection (closedBall 0 B) w (proj w))
    {u : E} (hu : u ∈ closedBall 0 B) (hT : 0 < T)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hr : (6 * B / ε)^2 ≤ T) (hs : 32 * log (1/δ) / (ε / (1+B))^2 ≤ T) :
    (iid p T).prob (fun s =>
      risk p (loss v) u + ε < risk p (loss v) (batch (play B v proj) s)) ≤ δ := by
  have hm (t : Fin T) (s : Fin T → Z) : play B v proj t s ∈ closedBall 0 B :=
    (run hB hp v s).mem t.val t.isLt.le
  have hg (s : Fin T → Z) :
      ∑ t, (scaled B v (play B v proj t s) (s t) - scaled B v u (s t)) ≤
        3 * B * √T / (1+B) := by
    simp only [scaled, ← sub_div, ← sum_div]
    exact div_le_div_of_nonneg_right (regret hB hv hp hu s) (by positivity)
  have ha : 3 * B * √T / (1+B) / T ≤ ε / (1+B) / 2 := by
    have h := sqrt_le_sqrt hr
    rw [sqrt_sq (by positivity), div_le_iff₀ he] at h
    have h' := mul_le_mul_of_nonneg_right h (sqrt_nonneg (T : ℝ))
    rw [mul_right_comm _ ε, ← sq, sq_sqrt (by positivity)] at h'
    field_simp
    linarith only [h']
  have hc := online_confidence (ε := ε / (1+B)) p (scaled B v) (predictable B v proj) hm
    (scaled_convex hB v) (scaled_mem hB hv) hu hT hg (by positivity) hd ha hs
  refine le_trans (Law.prob_mono _ ?_) hc
  intro s h
  have eq (w : E) : risk p (scaled B v) w = risk p (loss v) w / (1+B) := by
    unfold risk
    change p.avg (fun z => loss v w z / (1+B)) = _
    simp only [div_eq_inv_mul, Law.avg_mul]
  rw [eq, eq, ← add_div]
  exact div_lt_div_of_pos_right h (by positivity)

/-- One pass through the sample, carrying just the current iterate and
the sum of previous iterates. Each step makes one projection call. -/
noncomputable def stream (B : ℝ) (v : Z → E) (proj : E → E) (s : Fin T → Z) :
    ℕ → E × E
  | 0 => (0, 0)
  | t + 1 =>
    let state := stream B v proj s t
    let g := -active (feature v s t) state.1
    (proj (state.1 - ogdRate (2*B) 1 t • g), state.2 + state.1)

/-- The single pass computes exactly the predictor in the statistical bound. -/
theorem stream_batch (B : ℝ) (v : Z → E) (proj : E → E) (s : Fin T → Z) :
    (T : ℝ)⁻¹ • (stream B v proj s T).2 = batch (play B v proj) s := by
  have h (n : ℕ) : stream B v proj s n =
      (path B v proj s n, ∑ t ∈ range n, path B v proj s t) := by
    induction n with
    | zero => simp only [stream, path, ogd, range_zero, sum_empty]
    | succ n ih =>
      rw [stream, ih, sum_range_succ]
      simp only [path, ogd]
  simp only [h, ← Fin.sum_univ_eq_sum_range, smul_sum, batch, play]

end LeanOCO.Chapter09.Hinge
