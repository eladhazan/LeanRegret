module

public import LeanOptimization.SecondOrder.OnlineRun

/-!
# Two square-loss protocols from one ridge update

Hazan and Singh, *Introduction to Online Control*, Appendix A and
Corollary 11.6. Time starts at zero. The curvature update always uses
the feature, even though the gradient includes a residual factor.

Projected ONS plays a parameter before the feature is known. VAW sees the
feature, so it can shrink the current ridge prediction by one minus the
leverage. This changes the charge in the same potential identity from
the squared residual to the squared label.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.SquareLoss

open Matrix Finset LeanOptimization.Adaptive LeanOptimization.OnlineNewton

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ℕ → ι → ℝ} {b : ℕ → ℝ} {T : ℕ} {μ Y R C D : ℝ}

/-- The precision matrix before observing feature t. -/
noncomputable def precision (μ : ℝ) (a : ℕ → ι → ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  μ • (1 : Matrix ι ι ℝ) + ∑ i ∈ range t, vecMulVec (a i) (a i)

omit [Fintype ι] in
theorem initial : precision μ a 0 = μ • (1 : Matrix ι ι ℝ) := by
  simp [precision]

omit [Fintype ι] in
theorem update (t : ℕ) : precision μ a (t+1) = precision μ a t + vecMulVec (a t) (a t) := by
  rw [precision, precision, sum_range_succ, add_assoc]

theorem positive (hμ : 0 < μ) (t : ℕ) : (precision μ a t).PosDef :=
  ons_posDef hμ initial (fun i _ => update i) t le_rfl

/-- Algorithm 12. The current feature contributes to the precision,
whereas only labels strictly before t enter the target. -/
noncomputable def vaw (μ : ℝ) (a : ℕ → ι → ℝ) (b : ℕ → ℝ) (t : ℕ) : ℝ :=
  a t ⬝ᵥ ((precision μ a (t+1))⁻¹ *ᵥ (∑ i ∈ range t, b i • a i))

/-- One step towards a label b, starting at x. -/
noncomputable def step (H : Matrix ι ι ℝ) (a x : ι → ℝ) (b : ℝ) : ι → ℝ :=
  x - (a ⬝ᵥ x - b) • (H⁻¹ *ᵥ a)

private theorem solve {H : Matrix ι ι ℝ} (h : H.PosDef) (v : ι → ℝ) :
    H *ᵥ (H⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), one_mulVec]

/-- The curvature change cancels the exact square-loss remainder. -/
theorem step_identity {H M : Matrix ι ι ℝ} {p : ι → ℝ}
    (hH : H.PosDef) (h : H = M + vecMulVec p p) (x u : ι → ℝ) (y : ℝ) :
    (p ⬝ᵥ x - y)^2 - (p ⬝ᵥ u - y)^2 + energy H (step H p x y - u) =
    energy M (x - u) + (p ⬝ᵥ x - y)^2 * (p ⬝ᵥ (H⁻¹ *ᵥ p)) := by
  have hu : energy H (x - u) = energy M (x - u) + (p ⬝ᵥ (x - u))^2 := by
    rw [h, energy_update]
  have hv : energy H (H⁻¹ *ᵥ p) = p ⬝ᵥ (H⁻¹ *ᵥ p) := by
    rw [energy, solve hH, dotProduct_comm]
  rw [step, sub_right_comm x _ u, energy_sub_smul hH.posSemidef, hu,
    solve hH, hv, dotProduct_comm (x - u), dotProduct_sub]
  ring

/-- With an unprojected step, the precision times the new point is the
old target plus the newly revealed label times its feature. -/
theorem step_ridge {H M : Matrix ι ι ℝ} {p v : ι → ℝ}
    (hH : H.PosDef) (hM : M.PosDef) (h : H = M + vecMulVec p p) (y : ℝ) :
    H⁻¹ *ᵥ (v + y • p) = step H p (M⁻¹ *ᵥ v) y := by
  apply mulVec_injective_of_det_ne_zero hH.det_pos.ne'
  have hu : H *ᵥ (M⁻¹ *ᵥ v) = v + (p ⬝ᵥ (M⁻¹ *ᵥ v)) • p := by
    rw [h, add_mulVec, solve hM, vecMulVec_mulVec]
    congr 1
    ext i
    exact mul_comm _ _
  rw [solve hH, step, mulVec_sub, mulVec_smul, solve hH, hu, sub_smul]
  abel

private theorem shrink {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (x y : ℝ) :
    (x - x * r - y)^2 - (x - y)^2 + (x - y)^2 * r ≤ y^2 * r := by
  linarith only [mul_nonneg (sq_nonneg x) (mul_nonneg hr.1 (sub_nonneg.mpr hr.2.le))]

/-- VAW and unprojected online Newton perform the same target update.
Their predictions differ since VAW already knows the new feature. -/
theorem vaw_step {H M : Matrix ι ι ℝ} {p v : ι → ℝ}
    (hH : H.PosDef) (hM : M.PosDef) (h : H = M + vecMulVec p p)
    (u : ι → ℝ) {y : ℝ} (hy : |y| ≤ Y) :
    (p ⬝ᵥ (H⁻¹ *ᵥ v) - y)^2 - (p ⬝ᵥ u - y)^2 ≤
      energy M (M⁻¹ *ᵥ v - u) - energy H (H⁻¹ *ᵥ (v + y • p) - u) +
      Y^2 * (p ⬝ᵥ (H⁻¹ *ᵥ p)) := by
  have hr := leverage_mem hM hH h
  have hx := step_ridge (v := v) hH hM h 0
  rw [zero_smul, add_zero, step, sub_zero] at hx
  have hp := congrArg (fun w => p ⬝ᵥ w) hx
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp
  rw [hp, step_ridge hH hM h]
  have hsq : y^2 ≤ Y^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  linarith only [shrink hr (p ⬝ᵥ (M⁻¹ *ᵥ v)) y,
    step_identity hH h (M⁻¹ *ᵥ v) u y, mul_le_mul_of_nonneg_right hsq hr.1]

/-- Total leverage is bounded by the normalized log determinant. -/
theorem leverage_logdet (hμ : 0 < μ) :
    (∑ t ∈ range T, leverage (precision μ a) a t) ≤
      Real.log (1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t)).det := by
  have hl := ons_leverage_telescope (A := precision μ a) (g := a) (T := T)
    hμ initial (fun i _ => update i)
  have he : 1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t) = μ⁻¹ • precision μ a T := by
    rw [precision, smul_add, inv_smul_smul₀ hμ.ne']
  rw [he, det_smul, Real.log_mul (by positivity) (positive hμ T).det_pos.ne',
    Real.log_pow, Real.log_inv]
  rw [initial, det_smul, det_one, mul_one, Real.log_pow] at hl
  unfold leverage
  linarith only [hl]

private theorem telescope {V r : ℕ → ℝ} (hn : 0 ≤ V T)
    (hs : ∀ t < T, r t ≤ V t - V (t+1) + C * leverage (precision μ a) a t) :
    (∑ t ∈ range T, r t) ≤ V 0 + C * ∑ t ∈ range T, leverage (precision μ a) a t := by
  have h := sum_le_sum (s := range T) fun i hi => hs i (mem_range.mp hi)
  rw [sum_add_distrib, sum_range_sub' V, ← mul_sum] at h
  linarith only [h, hn]

/-- The VAW estimate before controlling the sum of leverage scores.
The losses here are unscaled squares. -/
theorem vaw_potential (hμ : 0 < μ) (hb : ∀ t < T, |b t| ≤ Y) (u : ι → ℝ) :
    (∑ t ∈ range T, ((vaw μ a b t - b t)^2 - (a t ⬝ᵥ u - b t)^2)) ≤
      μ * (u ⬝ᵥ u) + Y^2 * ∑ t ∈ range T, leverage (precision μ a) a t := by
  let v (t : ℕ) := ∑ i ∈ range t, b i • a i
  let V (t : ℕ) := energy (precision μ a t) ((precision μ a t)⁻¹ *ᵥ v t - u)
  have h0 : V 0 = μ * (u ⬝ᵥ u) := by
    simp [V, v, initial, energy, smul_mulVec, dotProduct_smul]
  have hT : 0 ≤ V T := energy_nonneg (positive hμ T).posSemidef _
  rw [← h0]
  apply telescope hT
  intro t ht
  have hv : v (t+1) = v t + b t • a t := sum_range_succ _ _
  simp only [V, hv]
  exact vaw_step (v := v t) (positive hμ _) (positive hμ _) (update t) u (hb t ht)

/-- Theorem A.2, determinant bound. The comparator is arbitrary. -/
theorem vaw_regret (hμ : 0 < μ) (hb : ∀ t < T, |b t| ≤ Y) (u : ι → ℝ) :
    (∑ t ∈ range T, (vaw μ a b t - b t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u - b t)^2 / 2) ≤
      μ / 2 * (u ⬝ᵥ u) + Y^2 / 2 *
        Real.log (1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t)).det := by
  have hs := vaw_potential (a := a) hμ hb u
  have hl := mul_le_mul_of_nonneg_left (leverage_logdet (a := a) (T := T) hμ) (sq_nonneg Y)
  rw [sum_sub_distrib] at hs
  rw [← sum_div, ← sum_div]
  linarith only [hs, hl]

/-- Theorem A.2, dimension estimate, valid also for the zero comparator. -/
theorem vaw_uniform [Nonempty ι] (hμ : 0 < μ) (hb : ∀ t < T, |b t| ≤ Y)
    (ha : ∀ t < T, a t ⬝ᵥ a t ≤ R^2) (u : ι → ℝ) :
    (∑ t ∈ range T, (vaw μ a b t - b t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u - b t)^2 / 2) ≤
      μ / 2 * (u ⬝ᵥ u) + Fintype.card ι * Y^2 / 2 * Real.log (1 + T * R^2 / μ) := by
  have hs := vaw_potential (a := a) hμ hb u
  have hl := mul_le_mul_of_nonneg_left
    (ons_leverage_sum (A := precision μ a) hμ initial (fun i _ => update i) ha) (sq_nonneg Y)
  rw [sum_sub_distrib] at hs
  unfold leverage at hs
  rw [← sum_div, ← sum_div]
  linarith only [hs, hl]

/-- Theorem A.3, Algorithm 13. Only the centered labels enter the update. -/
theorem shifted_regret {z c : ℕ → ℝ} (hμ : 0 < μ)
    (hb : ∀ t < T, |z t - c t| ≤ Y) (u : ι → ℝ) :
    (∑ t ∈ range T, (vaw μ a (fun i => z i - c i) t + c t - z t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u + c t - z t)^2 / 2) ≤
      μ / 2 * (u ⬝ᵥ u) + Y^2 / 2 *
        Real.log (1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t)).det := by
  simpa only [show ∀ x y z : ℝ, x - (y - z) = x + z - y from fun _ _ _ => by ring] using
    vaw_regret (a := a) (b := fun i => z i - c i) hμ hb u

/-- Theorem A.3 with a uniform bound on the features. -/
theorem shifted_uniform [Nonempty ι] {z c : ℕ → ℝ} (hμ : 0 < μ)
    (hb : ∀ t < T, |z t - c t| ≤ Y) (ha : ∀ t < T, a t ⬝ᵥ a t ≤ R^2) (u : ι → ℝ) :
    (∑ t ∈ range T, (vaw μ a (fun i => z i - c i) t + c t - z t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u + c t - z t)^2 / 2) ≤
      μ / 2 * (u ⬝ᵥ u) + Fintype.card ι * Y^2 / 2 * Real.log (1 + T * R^2 / μ) := by
  simpa only [show ∀ x y z : ℝ, x - (y - z) = x + z - y from fun _ _ _ => by ring] using
    vaw_uniform (b := fun i => z i - c i) hμ hb ha u

section Projected

variable {K : Set (ι → ℝ)} {x : ℕ → ι → ℝ}

/-- Algorithm 11. The residual scales the gradient, while the feature
alone enters the precision matrix. -/
structure Projected (μ : ℝ) (K : Set (ι → ℝ)) (T : ℕ)
    (a : ℕ → ι → ℝ) (b : ℕ → ℝ) (x : ℕ → ι → ℝ) : Prop where
  start : x 0 ∈ K
  project : ∀ t < T, IsWeightedProjection K (precision μ a (t+1))
    (x t - (precision μ a (t+1))⁻¹ *ᵥ ((a t ⬝ᵥ x t - b t) • a t)) (x (t+1))

/-- The regularizer pays only for the initial comparator distance. -/
theorem Projected.potential (run : Projected μ K T a b x) (hμ : 0 < μ)
    (hK : Convex ℝ K) (hc : ∀ t < T, (a t ⬝ᵥ x t - b t)^2 / 2 ≤ C)
    (hd : ∀ p ∈ K, ∀ q ∈ K, (p - q) ⬝ᵥ (p - q) ≤ D^2) {u : ι → ℝ} (hu : u ∈ K) :
    (∑ t ∈ range T, ((a t ⬝ᵥ x t - b t)^2 - (a t ⬝ᵥ u - b t)^2)) ≤
      μ * D^2 + (2 * C) * ∑ t ∈ range T, leverage (precision μ a) a t := by
  let V (t : ℕ) := energy (precision μ a t) (x t - u)
  have h0 : V 0 ≤ μ * D^2 := by
    unfold V
    rw [initial, energy, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd _ run.start _ hu) hμ.le
  have hT : 0 ≤ V T := energy_nonneg (positive hμ T).posSemidef _
  refine le_trans ?_ (add_le_add h0 le_rfl)
  apply telescope hT
  intro t ht
  have hm := positive (a := a) hμ (t+1)
  have hp := run.project t ht
  rw [mulVec_smul] at hp
  have he := (le_add_of_nonneg_left (energy_nonneg hm.posSemidef _)).trans
    (hp.pythagorean hK hm.posSemidef hu)
  have hi := step_identity hm (update t) (x t) u (b t)
  have hv : (a t ⬝ᵥ x t - b t)^2 ≤ 2 * C := by linarith only [hc t ht]
  have hl := mul_le_mul_of_nonneg_right hv
    (leverage_mem (positive hμ t) hm (update t)).1
  unfold V leverage
  unfold step at hi
  linarith only [he, hi, hl]

/-- Theorem A.1, determinant bound with the learner's realized loss cap. -/
theorem Projected.regret (run : Projected μ K T a b x) (hμ : 0 < μ)
    (hK : Convex ℝ K) (hC : 0 ≤ C) (hc : ∀ t < T, (a t ⬝ᵥ x t - b t)^2 / 2 ≤ C)
    (hd : ∀ p ∈ K, ∀ q ∈ K, (p - q) ⬝ᵥ (p - q) ≤ D^2) {u : ι → ℝ} (hu : u ∈ K) :
    (∑ t ∈ range T, (a t ⬝ᵥ x t - b t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u - b t)^2 / 2) ≤
      μ / 2 * D^2 + C * Real.log (1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t)).det := by
  have hs := run.potential hμ hK hc hd hu
  have hl := mul_le_mul_of_nonneg_left (leverage_logdet (a := a) (T := T) hμ) hC
  rw [sum_sub_distrib] at hs
  rw [← sum_div, ← sum_div]
  linarith only [hs, hl]

/-- Theorem A.1 with bounded features. -/
theorem Projected.uniform [Nonempty ι] (run : Projected μ K T a b x) (hμ : 0 < μ)
    (hK : Convex ℝ K) (hC : 0 ≤ C) (hc : ∀ t < T, (a t ⬝ᵥ x t - b t)^2 / 2 ≤ C)
    (hd : ∀ p ∈ K, ∀ q ∈ K, (p - q) ⬝ᵥ (p - q) ≤ D^2) {u : ι → ℝ} (hu : u ∈ K)
    (ha : ∀ t < T, a t ⬝ᵥ a t ≤ R^2) :
    (∑ t ∈ range T, (a t ⬝ᵥ x t - b t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u - b t)^2 / 2) ≤
      μ / 2 * D^2 + Fintype.card ι * C * Real.log (1 + T * R^2 / μ) := by
  have hs := run.potential hμ hK hc hd hu
  have hl := mul_le_mul_of_nonneg_left
    (ons_leverage_sum (A := precision μ a) hμ initial (fun i _ => update i) ha) hC
  rw [sum_sub_distrib] at hs
  unfold leverage at hs
  rw [← sum_div, ← sum_div]
  linarith only [hs, hl]

/-- The final simplification of A.1. It suffices that T, R, D are at
least two and the product d C is at least one. -/
private theorem simplify_rate {d t : ℝ} (ht : 2 ≤ t) (hr : 2 ≤ R)
    (hd : 2 ≤ D) (hc : 1 ≤ d * C) :
    1 / D^2 / 2 * D^2 + d * C * Real.log (1 + t * R^2 / (1 / D^2)) ≤
      4 * d * C * Real.log (t * R * D) := by
  have hd' : 0 < D := by linarith
  have ht' : 0 < t := by linarith
  have hr' : 0 < R := by linarith
  have htr : 2 ≤ t * R * D := by
    calc
      (2 : ℝ) ≤ 2 * 2 * 2 := by norm_num
      _ ≤ _ := by gcongr
  have hlog : 1 / 2 ≤ Real.log (t * R * D) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) htr)
    exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ)⁻¹)
      (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
  have hscale : 1 ≤ (t * (t - 1)) * R^2 * D^2 := by
    calc
      (1 : ℝ) ≤ 2 * 1 * 2^2 * 2^2 := by norm_num
      _ ≤ _ := by
        have : 1 ≤ t - 1 := by linarith
        gcongr
  have hquad : 1 + t * R^2 / (1 / D^2) ≤ (t * R * D)^2 := by
    rw [div_eq_mul_inv (t * R^2), one_div, inv_inv]
    linarith only [hscale]
  have he := Real.log_le_log (by positivity) hquad
  rw [Real.log_pow, Nat.cast_ofNat] at he
  rw [show 1 / D^2 / 2 * D^2 = 1 / 2 by field_simp]
  have haux := mul_le_mul hc hlog (by norm_num) (by linarith only [hc])
  linarith only [haux, mul_le_mul_of_nonneg_left he (le_trans zero_le_one hc)]

/-- Theorem A.1 with the choice μ = D⁻². -/
theorem Projected.tuned [Nonempty ι] (run : Projected (1 / D^2) K T a b x)
    (hK : Convex ℝ K) (hC : 2 < C) (hc : ∀ t < T, (a t ⬝ᵥ x t - b t)^2 / 2 ≤ C)
    (hd : ∀ p ∈ K, ∀ q ∈ K, (p - q) ⬝ᵥ (p - q) ≤ D^2) {u : ι → ℝ} (hu : u ∈ K)
    (ha : ∀ t < T, a t ⬝ᵥ a t ≤ R^2) (hT : 2 < T) (hR : 2 < R) (hD : 2 < D) :
    (∑ t ∈ range T, (a t ⬝ᵥ x t - b t)^2 / 2) -
      (∑ t ∈ range T, (a t ⬝ᵥ u - b t)^2 / 2) ≤
      4 * Fintype.card ι * C * Real.log (T * R * D) := by
  have hD' : 0 < D := by linarith
  refine (run.uniform (by positivity) hK (by linarith) hc hd hu ha).trans
    (simplify_rate (by exact_mod_cast hT.le) hR.le hD.le ?_)
  have hdim : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  exact one_le_mul_of_one_le_of_one_le hdim (by linarith)

end Projected

/-- The last simplification in Theorem A.2 fails for a nonzero small comparator.
Take d = T = R = Y = 3, μ = 100, and comparator (1/10,0,0), with zeros
for all features and labels. Regret equals zero while the claimed bound is negative. -/
theorem small_comparator :
    let a : ℕ → Fin 3 → ℝ := fun _ _ => 0
    let b : ℕ → ℝ := fun _ => 0
    let u : Fin 3 → ℝ := fun i => if i = 0 then 1 / 10 else 0
    (u ⬝ᵥ u) = (1 / 10 : ℝ)^2 ∧ 100 = 1 / (u ⬝ᵥ u) ∧
      4 * 3 * 3^2 * Real.log (3 * 3 * Real.sqrt (u ⬝ᵥ u)) <
      (∑ t ∈ range 3, (vaw 100 a b t - b t)^2 / 2) -
        (∑ t ∈ range 3, (a t ⬝ᵥ u - b t)^2 / 2) := by
  intro a b u
  have hu : u ⬝ᵥ u = (1 / 10 : ℝ)^2 := by norm_num [u, dotProduct, Fin.sum_univ_succ]
  refine ⟨hu, by rw [hu]; norm_num, ?_⟩
  rw [hu, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hneg : Real.log (3 * 3 * ((1 : ℝ) / 10)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have he (t : ℕ) : vaw 100 a b t = 0 := by simp [vaw, a]
  have ha (t : ℕ) : a t ⬝ᵥ u = 0 := zero_dotProduct u
  simp only [he, ha, sub_self]
  exact mul_neg_of_pos_of_neg (by norm_num) hneg

section Spectral

variable {Θ : Set (ι → ℝ)} {B : ℝ}

/-- Corollary 11.6, determinant form, for arbitrary features. The infimum
avoids assuming that a minimizing parameter exists. -/
theorem spectral_regret (hμ : 0 < μ) (hb : ∀ t < T, |b t| ≤ Y)
    (hne : Θ.Nonempty) (hd : ∀ u ∈ Θ, u ⬝ᵥ u ≤ B^2) :
    (∑ t ∈ range T, (b t - vaw μ a b t)^2) -
      (⨅ u : Θ, ∑ t ∈ range T, (b t - a t ⬝ᵥ u.val)^2) ≤
      μ * B^2 + Y^2 * Real.log (1 + μ⁻¹ • ∑ t ∈ range T, vecMulVec (a t) (a t)).det := by
  let _ : Nonempty Θ := hne.to_subtype
  apply sub_le_comm.mp
  apply le_ciInf
  intro u
  apply sub_le_comm.mp
  have hs := vaw_potential (a := a) hμ hb u.val
  have hp (t : ℕ) : (b t - vaw μ a b t)^2 = (vaw μ a b t - b t)^2 := by ring
  have hq (t : ℕ) : (b t - a t ⬝ᵥ u.val)^2 = (a t ⬝ᵥ u.val - b t)^2 := by ring
  simp only [hp, hq]
  rw [sum_sub_distrib] at hs
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left (hd _ u.property) hμ.le)
    (mul_le_mul_of_nonneg_left (leverage_logdet hμ) (sq_nonneg Y)))

/-- Bessel's inequality in the matrix convention of Algorithm 8. -/
theorem feature_bound (P : Matrix (Fin T) ι ℝ) (hP : Pᵀ * P = 1)
    (w : Fin T → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    (Pᵀ *ᵥ w) ⬝ᵥ (Pᵀ *ᵥ w) ≤ (T : ℝ) := by
  let v := Pᵀ *ᵥ w
  have he : w ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ v := (dotProduct_transpose_mulVec P v w).symm
  have hh : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ v := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hP, one_mulVec]
  have hn : 0 ≤ (w - P *ᵥ v) ⬝ᵥ (w - P *ᵥ v) := sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ v) w, he, hh] at hn
  have ht : w ⬝ᵥ w ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin T, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [← sq]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      _ = _ := by simp
  change v ⬝ᵥ v ≤ _
  linarith only [hn, ht]

/-- The padded history excludes the current input. -/
def history (T : ℕ) (s : ℕ → ℝ) (t : ℕ) (i : Fin T) : ℝ :=
  if i.val < t then s (t - 1 - i.val) else 0

/-- Corollary 11.6, tuned form for Algorithm 8. Only orthonormality of the
columns is needed, so this applies also to any other orthonormal filters. -/
theorem spectral_tuned [Nonempty ι] (P : Matrix (Fin T) ι ℝ) (hP : Pᵀ * P = 1)
    {s : ℕ → ℝ} (hs : ∀ t < T, |s t| ≤ 1) (hb : ∀ t < T, |b t| ≤ Y)
    (hne : Θ.Nonempty) (hB : 0 < B) (hd : ∀ u ∈ Θ, u ⬝ᵥ u ≤ B^2) :
    let f := fun t => Pᵀ *ᵥ history T s t
    (∑ t ∈ range T, (b t - vaw (1 / B^2) f b t)^2) -
      (⨅ u : Θ, ∑ t ∈ range T, (b t - f t ⬝ᵥ u.val)^2) ≤
      1 + Fintype.card ι * Y^2 * Real.log (1 + B^2 * (T : ℝ)^2) := by
  intro f
  let _ : Nonempty Θ := hne.to_subtype
  apply sub_le_comm.mp
  apply le_ciInf
  intro u
  apply sub_le_comm.mp
  have ha (t : ℕ) (ht : t < T) : f t ⬝ᵥ f t ≤ (Real.sqrt T)^2 := by
    rw [Real.sq_sqrt (by positivity)]
    apply feature_bound P hP
    intro i
    unfold history
    split
    · exact hs _ (by omega)
    · simp
  have hr := vaw_uniform (μ := 1 / B^2) (by positivity) hb ha u.val
  rw [← sum_div, ← sum_div, Real.sq_sqrt (by positivity),
    show (T : ℝ) * T / (1 / B^2) = B^2 * (T : ℝ)^2 by rw [one_div, div_eq_mul_inv, inv_inv]; ring] at hr
  have hp (t : ℕ) : (b t - vaw (1 / B^2) f b t)^2 = (vaw (1 / B^2) f b t - b t)^2 := by ring
  have hq (t : ℕ) : (b t - f t ⬝ᵥ u.val)^2 = (f t ⬝ᵥ u.val - b t)^2 := by ring
  simp only [hp, hq]
  have hfirst := mul_le_mul_of_nonneg_left (hd _ u.property) (by positivity : 0 ≤ 1 / B^2)
  rw [one_div_mul_cancel (by positivity : B^2 ≠ 0)] at hfirst
  linarith only [hr, hfirst]

end Spectral

end LeanOptimization.OnlineControl.SquareLoss

