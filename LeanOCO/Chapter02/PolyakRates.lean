module

public import LeanOCO.Chapter02.Polyak

/-!
# Four rates for the Polyak stepsize

Hazan, *Introduction to Online Convex Optimization*, Theorem 2.3 and
Lemma 2.5. The general and smooth estimates apply to the average gap.
For strong convexity the proof bounds a best iterate using a suffix,
and for well-conditioned functions it bounds the last iterate.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {u x₀ : E} {x : ℕ → E}
variable {α β G : ℝ} {T : ℕ}

/-- A division-free form of (2.2), supplemented by monotonicity of the distance.
In particular, a zero gradient forces a zero gap. -/
structure PolyakProgress (f : E → ℝ) (g : E → E) (u : E) (x : ℕ → E) (T : ℕ) : Prop where
  optimal : ∀ z, f u ≤ f z
  monotone : ∀ t < T, ‖x (t+1) - u‖ ^ 2 ≤ ‖x t - u‖ ^ 2
  progress : ∀ t < T, (f (x t) - f u) ^ 2 ≤
    ‖g (x t)‖ ^ 2 * (‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2)

/-- The recurrence holds for every horizon of Algorithm 3. -/
theorem polyak_recurrence (h : LowerModel f g 0) (hm : ∀ z, f u ≤ f z) (x₀ : E) (T : ℕ) :
    PolyakProgress f g u (polyak f g (f u) x₀) T := by
  refine ⟨hm, fun t _ => ?_, fun t _ => ?_⟩
  · rw [polyak]
    exact (h.polyak_progress hm _).trans (sub_le_self _ (by positivity))
  · rw [polyak]
    simpa using h.polyak_descent le_rfl hm (polyak f g (f u) x₀ t)

omit [InnerProductSpace ℝ E] in
theorem PolyakProgress.bounded (hp : PolyakProgress f g u x T)
    (hg : ∀ t < T, ‖g (x t)‖ ≤ G) {t : ℕ} (ht : t < T) :
    (f (x t) - f u) ^ 2 ≤ G ^ 2 * (‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2) :=
  (hp.progress t ht).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hg t ht) 2) (sub_nonneg.mpr (hp.monotone t ht)))

omit [InnerProductSpace ℝ E] in
/-- Lemma 2.5, general convex case. -/
theorem PolyakProgress.average_le (hp : PolyakProgress f g u x T)
    (hg : ∀ t < T, ‖g (x t)‖ ≤ G) (ht : 0 < T) :
    (∑ t ∈ range T, (f (x t) - f u)) / T ≤ G * ‖x 0 - u‖ / Real.sqrt T := by
  have hn := (norm_nonneg _).trans (hg 0 ht)
  have hs : ∑ t ∈ range T, (f (x t) - f u) ^ 2 ≤ G ^ 2 * ‖x 0 - u‖ ^ 2 := by
    refine le_trans (sum_le_sum (s := range T) fun t h => hp.bounded hg (mem_range.mp h)) ?_
    rw [← mul_sum, sum_range_sub' (fun t => ‖x t - u‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  have hc := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1 : ℝ)) (fun t => f (x t) - f u)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnn : 0 ≤ ∑ t ∈ range T, (f (x t) - f u) :=
    sum_nonneg fun _ _ => sub_nonneg.mpr (hp.optimal _)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg T))) (Nat.cast_nonneg T)).trans_eq (by ring)

theorem PolyakProgress.smooth_step (hp : PolyakProgress f g u x T)
    (hs : UpperModel f g β) (hb : 0 < β) {t : ℕ} (ht : t < T) :
    f (x t) - f u ≤ 2 * β * (‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2) := by
  have hd := sub_nonneg.mpr (hp.monotone t ht)
  rcases (sub_nonneg.mpr (hp.optimal (x t))).eq_or_lt with he | he
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_left _ he
  have hm := hs.gradient_le hb hp.optimal (x t)
  rw [div_le_iff₀ (by positivity)] at hm
  linarith only [hp.progress t ht, mul_le_mul_of_nonneg_right hm hd]

/-- Lemma 2.5, smooth case. No gradient bound is necessary. -/
theorem PolyakProgress.average_le_smooth (hp : PolyakProgress f g u x T)
    (hs : UpperModel f g β) (hb : 0 < β) :
    (∑ t ∈ range T, (f (x t) - f u)) / T ≤ 2 * β * ‖x 0 - u‖ ^ 2 / T := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  refine le_trans (sum_le_sum (s := range T) fun _ h => hp.smooth_step hs hb (mem_range.mp h)) ?_
  rw [← mul_sum, sum_range_sub' (fun t => ‖x t - u‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

/-- Lemma 2.5, well-conditioned case. The geometric rate applies to the
last gap, with the factor 1/2 from Lemma 2.4 retained. -/
theorem PolyakProgress.last_le (hp : PolyakProgress f g u x T)
    (hc : LowerModel f g α) (hs : UpperModel f g β) (ha : 0 < α) (hab : α ≤ β) :
    f (x T) - f u ≤ β / 2 * ‖x 0 - u‖ ^ 2 * (1 - α / β / 4) ^ T := by
  have hb := ha.trans_le hab
  have hn : 0 ≤ 1 - α / β / 4 := by
    have := (div_le_one hb).mpr hab
    linarith
  have hdist : ∀ t ≤ T, ‖x t - u‖ ^ 2 ≤ ‖x 0 - u‖ ^ 2 * (1 - α / β / 4) ^ t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [pow_succ _ t, ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le ht)) hn)
      have hd := (hc.distance_le hp.optimal (x t)).trans (hp.smooth_step hs hb ht)
      field_simp
      linarith only [hd]
  rw [mul_assoc]
  exact (hs.gap_le_distance hb hp.optimal _).trans
    (mul_le_mul_of_nonneg_left (hdist _ le_rfl) (by positivity))

/-- If the scaled squared distance r decreases by at least r²/(2G²),
it is at most 2G²/(t+1). The argument avoids dividing by the distance. -/
private theorem distance_decay {r : ℕ → ℝ} (hn : ∀ t, 0 ≤ r t)
    (hi : r 0 ≤ 2 * G ^ 2)
    (hr : ∀ t < T, r t ^ 2 ≤ 2 * G ^ 2 * (r t - r (t+1)))
    (hm : ∀ t < T, r (t+1) ≤ r t) (k : ℕ) (hk : k ≤ T) :
    ((k : ℝ) + 1) * r k ≤ 2 * G ^ 2 := by
  induction k with
  | zero => simpa
  | succ t ih =>
    rw [Nat.cast_succ]
    rcases (hn t).eq_or_lt with he | he
    · have hz := le_antisymm ((hm t hk).trans_eq he.symm) (hn (t+1))
      rw [hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_left _ he
    linarith only [hr t hk, mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (hn (t+1)),
      mul_le_mul_of_nonneg_left (hm t hk) (hn t)]

/-- Strong convexity contributes an additional term to the Polyak
descent inequality. This term improves the constant in the suffix proof. -/
theorem LowerModel.polyak_distance_decay (hc : LowerModel f g α) (ha : 0 < α)
    (hp : PolyakProgress f g u x T) (hg : ∀ t < T, ‖g (x t)‖ ≤ G)
    (hstep : ∀ t < T, x (t+1) = polyakStep f g (f u) (x t)) (ht : 0 < T)
    (k : ℕ) (hk : k ≤ T) : ((k : ℝ) + 1) * (α ^ 2 * ‖x k - u‖ ^ 2) ≤ 2 * G ^ 2 := by
  let r : ℕ → ℝ := fun t => α ^ 2 * ‖x t - u‖ ^ 2
  have hn : ∀ t, 0 ≤ r t := fun _ => by unfold r; positivity
  have hr : ∀ t < T, r t ^ 2 ≤ 2 * G ^ 2 * (r t - r (t+1)) := by
    intro t h
    have hs := hc.polyak_descent ha.le hp.optimal (x t)
    rw [← hstep t h] at hs
    have hh := hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hg t h) 2) (sub_nonneg.mpr (hp.monotone t h)))
    have hd := mul_le_mul_of_nonneg_left (hc.distance_le hp.optimal (x t))
      (show 0 ≤ α * ‖x t - u‖ ^ 2 by positivity)
    have hq : (α * ‖x t - u‖ ^ 2) ^ 2 ≤
        2 * G ^ 2 * (‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2) := by
      linarith only [hd, hh, sq_nonneg (f (x t) - f u)]
    unfold r
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg α)]
  have hi : r 0 ≤ 2 * G ^ 2 := by
    rcases (hn 0).eq_or_lt with he | he
    · rw [← he]; positivity
    apply le_of_mul_le_mul_right _ he
    linarith only [hr 0 ht, mul_nonneg (sq_nonneg G) (hn 1)]
  exact distance_decay hn hi hr (fun t h =>
    mul_le_mul_of_nonneg_left (hp.monotone t h) (sq_nonneg α)) k hk

/-- Lemma 2.5, strong case with the additional term from the actual
Polyak update. A suffix of length at least T/2 handles both parities. -/
theorem PolyakProgress.best_le_strong (hp : PolyakProgress f g u x T)
    (hc : LowerModel f g α) (ha : 0 < α) (hg : ∀ t < T, ‖g (x t)‖ ≤ G)
    (hstep : ∀ t < T, x (t+1) = polyakStep f g (f u) (x t)) (ht : 0 < T) :
    f (bestIterate f x T) - f u ≤ 3 * G ^ 2 / (α * T) := by
  let k := T / 2
  have hk : k ≤ T := by unfold k; omega
  let m := f (bestIterate f x T) - f u
  have hm : 0 ≤ m := sub_nonneg.mpr (hp.optimal _)
  have hsum : ∑ _ ∈ range (T - k), m ^ 2 ≤ ∑ j ∈ range (T - k),
      G ^ 2 * (‖x (k+j) - u‖ ^ 2 - ‖x (k+(j+1)) - u‖ ^ 2) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hjt : k+j < T := by omega
    exact (pow_le_pow_left₀ hm (sub_le_sub (bestIterate_le f x hjt.le) le_rfl) 2).trans
      (hp.bounded hg hjt)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    sum_range_sub' (fun j => ‖x (k+j) - u‖ ^ 2), add_zero] at hsum
  have hs := hsum.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))
  have hd := hc.polyak_distance_decay ha hp hg hstep ht k hk
  have h1 : (T : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
    exact_mod_cast (show T ≤ 2 * (k + 1) by unfold k; omega)
  have h2 : (T : ℝ) ≤ 2 * ((T-k : ℕ) : ℝ) := by
    exact_mod_cast (show T ≤ 2 * (T-k) by unfold k; omega)
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg T) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  change m * (α * T) ≤ _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ α ^ 2 * m ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ ((k : ℝ) + 1) * α ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hd (sq_nonneg G), sq_nonneg (G ^ 2)]

/-- Theorem 2.3 for a convex objective with bounded subgradients at the plays. -/
theorem polyak_rate_general (hc : LowerModel f g 0) (hm : ∀ z, f u ≤ f z)
    (hg : ∀ t < T, ‖g (polyak f g (f u) x₀ t)‖ ≤ G) (ht : 0 < T) :
    f (bestIterate f (polyak f g (f u) x₀) T) - f u ≤ G * ‖x₀ - u‖ / Real.sqrt T := by
  refine (bestIterate_le_average _ _ _ ht).trans ?_
  simpa only [polyak] using (polyak_recurrence hc hm x₀ T).average_le hg ht

/-- Theorem 2.3 for a smooth convex objective. -/
theorem polyak_rate_smooth (hc : LowerModel f g 0) (hm : ∀ z, f u ≤ f z)
    (hs : UpperModel f g β) (hb : 0 < β) (ht : 0 < T) :
    f (bestIterate f (polyak f g (f u) x₀) T) - f u ≤ 2 * β * ‖x₀ - u‖ ^ 2 / T := by
  refine (bestIterate_le_average _ _ _ ht).trans ?_
  simpa only [polyak] using (polyak_recurrence hc hm x₀ T).average_le_smooth hs hb

/-- Theorem 2.3 for a strongly convex objective, without smoothness. -/
theorem polyak_rate_strong (hc : LowerModel f g α) (ha : 0 < α) (hm : ∀ z, f u ≤ f z)
    (hg : ∀ t < T, ‖g (polyak f g (f u) x₀ t)‖ ≤ G) (ht : 0 < T) :
    f (bestIterate f (polyak f g (f u) x₀) T) - f u ≤ 3 * G ^ 2 / (α * T) :=
  (polyak_recurrence (hc.support ha.le) hm x₀ T).best_le_strong hc ha hg
    (fun _ _ => by rw [polyak]) ht

/-- Theorem 2.3 for a well-conditioned objective. No gradient bound is necessary. -/
theorem polyak_last_le (hc : LowerModel f g α) (hs : UpperModel f g β)
    (ha : 0 < α) (hab : α ≤ β) (hm : ∀ z, f u ≤ f z) (x₀ : E) (T : ℕ) :
    f (polyak f g (f u) x₀ T) - f u ≤ β / 2 * ‖x₀ - u‖ ^ 2 * (1 - α / β / 4) ^ T := by
  simpa only [polyak] using
    (polyak_recurrence (hc.support ha.le) hm x₀ T).last_le hc hs ha hab

/-- Theorem 2.3 with the book's four-way minimum, for a problem
satisfying all four regimes. The individual versions above have weaker
hypotheses and use exactly the same algorithm. -/
theorem polyak_rate (hc : LowerModel f g α) (hs : UpperModel f g β)
    (ha : 0 < α) (hab : α ≤ β) (hm : ∀ z, f u ≤ f z)
    (hg : ∀ t < T, ‖g (polyak f g (f u) x₀ t)‖ ≤ G) (ht : 0 < T) :
    f (bestIterate f (polyak f g (f u) x₀) T) - f u ≤
      min (min (G * ‖x₀ - u‖ / Real.sqrt T) (2 * β * ‖x₀ - u‖ ^ 2 / T))
        (min (3 * G ^ 2 / (α * T)) (β * ‖x₀ - u‖ ^ 2 * (1 - α / β / 4) ^ T)) := by
  have hb := ha.trans_le hab
  refine le_min (le_min (polyak_rate_general (hc.support ha.le) hm hg ht)
      (polyak_rate_smooth (hc.support ha.le) hm hs hb ht))
    (le_min (polyak_rate_strong hc ha hm hg ht) ?_)
  refine (sub_le_sub (bestIterate_le _ _ le_rfl) le_rfl).trans
    ((polyak_last_le hc hs ha hab hm x₀ T).trans ?_)
  have hn : 0 ≤ 1 - α / β / 4 := by
    have := (div_le_one hb).mpr hab
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (pow_nonneg hn _)

/-- The average-gap display of Lemma 2.5 does not extend to the geometric
term in the minimum. The actual Algorithm 3, with f(x)=x²/2, α=β=G=1
and T=16, already pays 1/2 for the initial play. -/
theorem polyak_average_counterexample :
    let f : ℝ → ℝ := fun z => z ^ 2 / 2
    let x := polyak f id (f 0) 1
    LowerModel f id 1 ∧ UpperModel f id 1 ∧ PolyakProgress f id 0 x 16 ∧
      (∀ t ≤ 16, ‖x t‖ ≤ 1) ∧
      1 * ‖x 0 - 0‖ ^ 2 * (1 - 1 / 1 / 4) ^ 16 <
        (∑ t ∈ range 16, (f (x t) - f 0)) / (16 : ℝ) := by
  intro f x
  have he (v w : ℝ) : f v + inner ℝ (id v) (w - v) + 1 / 2 * ‖w - v‖ ^ 2 = f w := by
    simp only [f, id_eq, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    ring
  have hc : LowerModel f id 1 := fun v w => (he v w).le
  have hm : ∀ z, f 0 ≤ f z := by intro z; simp [f]; positivity
  have hp : PolyakProgress f id 0 x 16 := polyak_recurrence (hc.support zero_le_one) hm 1 16
  have hx : x 0 = 1 := by simp [x, polyak]
  refine ⟨hc, fun v w => (he v w).ge, hp, ?_, ?_⟩
  · intro t
    induction t with
    | zero => intro _; simp [hx]
    | succ t ih =>
      intro ht
      have hh := hp.monotone t ht
      simp only [sub_zero] at hh
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh).trans (ih (Nat.le_of_succ_le ht))
  · have hh : f (x 0) - f 0 ≤ ∑ t ∈ range 16, (f (x t) - f 0) :=
      single_le_sum (f := fun t => f (x t) - f 0)
        (fun i _ => sub_nonneg.mpr (hm (x i))) (by simp)
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    apply lt_of_lt_of_le _ hh
    norm_num [hx, f]

/-- Multiplication by the positive denominators expresses the increase
of C / q without dividing by the gradient bound. -/
private theorem reciprocal_progress {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) (hα : 0 < α) (h : α * (a * a) ≤ C * (a - b)) :
    α ≤ C / b - C / a := by
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hba ha.le) hα.le
  field_simp
  linarith only [h, hh]

/-- An alternative proof of the strong-convexity case of Lemma 2.5.
Add the best gap to the scaled squared distance, then telescope reciprocals. -/
theorem polyak_rate_strong_reciprocal (hc : LowerModel f g α) (ha : 0 < α)
    (hm : ∀ z, f u ≤ f z)
    (hg : ∀ t < T, ‖g (polyak f g (f u) x₀ t)‖ ≤ G) (ht : 0 < T) :
    f (bestIterate f (polyak f g (f u) x₀) T) - f u ≤ 3 * G ^ 2 / (α * T) := by
  let y := polyak f g (f u) x₀
  let best := f (bestIterate f y T) - f u
  change best ≤ _
  rcases (show 0 ≤ best from sub_nonneg.mpr (hm _)).eq_or_lt with hz | hbest
  · rw [← hz]
    positivity
  let q := fun t => best + α * ‖y t - u‖ ^ 2
  have hq (t : ℕ) : 0 < q t := by unfold q; positivity
  have hp := polyak_recurrence (hc.support ha.le) hm x₀ T
  have step (t : ℕ) (h : t < T) :
      α ≤ 3 * G ^ 2 / q (t+1) - 3 * G ^ 2 / q t := by
    have hmono : ‖y (t+1) - u‖ ^ 2 ≤ ‖y t - u‖ ^ 2 := hp.monotone t h
    have hstep : y (t+1) = polyakStep f g (f u) (y t) := by unfold y; rw [polyak]
    have hs := hc.polyak_descent ha.le hm (y t)
    rw [← hstep] at hs
    have hd := hs.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hg t h) 2) (sub_nonneg.mpr hmono))
    have hgap : best ≤ f (y t) - f u :=
      sub_le_sub (bestIterate_le f y h.le) le_rfl
    have h₁ : q t ≤ 3 * (f (y t) - f u) := by
      unfold q
      linarith only [hgap, hc.distance_le hm (y t)]
    have h₂ : q t ≤ f (y t) - f u + α * ‖y t - u‖ ^ 2 :=
      by unfold q; linarith only [hgap]
    have hprod := mul_le_mul h₁ h₂ (hq t).le ((hq t).le.trans h₁)
    refine reciprocal_progress (hq t) (hq (t+1)) ?_ ha ?_
    · unfold q
      linarith only [mul_le_mul_of_nonneg_left hmono ha.le]
    · unfold q at hprod ⊢
      linarith only [mul_le_mul_of_nonneg_left hprod ha.le,
        mul_le_mul_of_nonneg_left hd ha.le]
  have hsum := sum_le_sum (s := range T) fun t h => step t (mem_range.mp h)
  rw [sum_const, card_range, nsmul_eq_mul,
    sum_range_sub (fun t => 3 * G ^ 2 / q t)] at hsum
  have hlast : (T : ℝ) * α ≤ 3 * G ^ 2 / q T :=
    hsum.trans (sub_le_self _ (div_nonneg (by positivity) (hq 0).le))
  have hl : best ≤ q T := le_add_of_nonneg_right (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ (hq T)).mp hlast,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (T : ℝ) * α by positivity)]

end LeanOCO.Chapter02
