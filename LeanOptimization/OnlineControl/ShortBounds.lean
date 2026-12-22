module

public import LeanOptimization.OnlineControl.ChapterSeven
public import LeanOptimization.OnlineControl.ChapterEight
public import LeanOptimization.OnlineControl.DRCCorrections
public import LeanOptimization.OnlineControl.DeterminantRegret

/-!
# Simplified bounds for control and prediction

For both gradient controllers, enlarge the Lipschitz bound in the exact
estimate so that its update uses exactly the step size in the book.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.ShortBounds

open Finset Matrix SquareLoss

private theorem scale {L b γ : ℝ} (hl : 0 ≤ L) (hb : 1 ≤ b) (hg : 1 ≤ γ) :
    ∃ l : ℝ, L ≤ l ∧ l * (1 + γ * b^2) = 2 * L * γ * b^2 := by
  have hs : 1 ≤ γ * b^2 := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hb)
  have hp : 0 < 1 + γ * b^2 := by linarith
  refine ⟨2 * L * γ * b^2 / (1 + γ * b^2), (le_div_iff₀ hp).mpr ?_,
    div_mul_cancel₀ _ hp.ne'⟩
  linarith only [mul_le_mul_of_nonneg_left hs hl]

private theorem total {γ G D : ℝ} (T : ℕ) (hg : 1 ≤ γ) (hp : 0 < G) (hd : 0 < D) :
    (1 + γ) * G * D * Real.sqrt T ≤ 2 * γ * G * D * Real.sqrt T :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 1 + γ ≤ 2 * γ) hp.le) hd.le)
    (Real.sqrt_nonneg _)

variable {S U E Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {T h : ℕ} {L b γ D G : ℝ} {K : Set E} {x g : ℕ → E}

/-- Theorem 7.2 and Lemma 7.4 for the simplified step size. -/
theorem gpc_bound {p : GPC.Plant S U E h} (a : p.Conditions T L b γ)
    (hg : 1 ≤ γ) (hD : 0 < D) (cv : Convex ℝ K)
    (diam : ∀ m ∈ K, ∀ n ∈ K, ‖m-n‖ ≤ D)
    (hG : G = 2 * L * γ * b^2 * h)
    (update : IsProjectedRun K T (fun _ => D / (G * Real.sqrt T)) x g)
    (support : ∀ t < T, ∀ y, p.loss t (x t) + inner ℝ (g t) (y - x t) ≤ p.loss t y) :
    (∀ t < T, (∀ m n, |p.loss t m - p.loss t n| ≤ G * ‖m - n‖) ∧
      |p.loss t (x t) - p.cost x t| ≤ γ * G * D / Real.sqrt T) ∧
    (∑ t ∈ range T, p.cost x t) - (⨅ m : K, ∑ t ∈ range T, p.loss t m) ≤
      2 * γ * G * D * Real.sqrt T := by
  obtain ⟨l, hl, eq⟩ := scale a.cost_pos.le a.bound hg
  have cond : p.Conditions T l b γ :=
    { a with cost_pos := a.cost_pos.trans_le hl
             lip := fun t ht u v => (a.lip t ht u v).trans
               (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) }
  have he : G = GPC.Plant.G h l b γ := by
    rw [hG, ← eq]
    unfold GPC.Plant.G
    ring
  rw [he] at update ⊢
  have r : p.Run T l b γ D K x g := ⟨update, support⟩
  exact ⟨fun t ht => ⟨cond.lip_loss t ht, r.memory_gap cond cv hD t ht⟩,
    (r.regret cond cv hD diam).trans (total T hg cond.pos hD)⟩

/-- Theorem 15.1 and Lemma 15.3. The window includes the current observation. -/
theorem grc_bound {A : ℕ → S →ₗ[ℝ] S} {B : ℕ → U →ₗ[ℝ] S} {C : ℕ → S →ₗ[ℝ] Y}
    {M : Fin (h+1) → E →ₗ[ℝ] Y →ₗ[ℝ] U} {y : ℕ → Y} {c : ℕ → Y × U → ℝ}
    (hg : 1 ≤ γ) (hb : 1 ≤ b)
    (gain : HasGain (fun j => (A j).toAddMonoidHom) T γ)
    (input : ∀ j < T, ∀ v, ‖B j v‖ ≤ b * ‖v‖)
    (observe : ∀ j < T, ∀ s, ‖C j s‖ ≤ b * ‖s‖)
    (op : ∀ i m v, ‖M i m v‖ ≤ ‖m‖ * ‖v‖) (signal : ∀ j < T, ‖y j‖ ≤ b)
    (diam : ∀ m ∈ K, ∀ n ∈ K, ‖m-n‖ ≤ D)
    (hG : G = 2 * L * γ * b^3 * (h+1 : ℝ))
    (r : ReplayRun (grc A B C (history M y 0) y) c K x g T L D G) :
    let P := grc A B C (history M y 0) y
    (∀ j < T, ‖g j‖ ≤ G ∧
      |P.unary c j (x j) - P.paid c x j| ≤ γ * G * D / Real.sqrt T) ∧
    (∑ j ∈ range T, P.paid c x j) - (⨅ m : K, ∑ j ∈ range T, P.unary c j m) ≤
      2 * γ * G * D * Real.sqrt T := by
  obtain ⟨l, hl, eq⟩ := scale r.cost_nn hb hg
  have run : ReplayRun (grc A B C (history M y 0) y) c K x g T l D G :=
    { r with cost_nn := r.cost_nn.trans hl
             lip := fun t ht u v => (r.lip t ht u v).trans
               (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) }
  have he : G = l * (h+1 : ℝ) * b * (1 + γ * b^2) := by
    rw [hG]
    calc
      _ = (2 * L * γ * b^2) * b * (h+1 : ℝ) := by ring
      _ = _ := by rw [← eq]; ring
  have result := GRC.grc_guarantee (zero_le_one.trans hg) (zero_le_one.trans hb)
    gain input observe op signal diam he run
  exact ⟨result.1, result.2.trans (total T hg r.scale r.radius)⟩

/-- Theorem 8.1. Replacing the count of lags by k inside the logarithm
costs at most a factor of two in the universal sample size constant. -/
theorem lag_log {d k δ : ℝ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hp : 0 < δ) (hδ : δ ≤ 1) :
    Real.log (d * (k+1) / δ) ≤ 2 * Real.log (d * k / δ) := by
  have hd' : 0 < d := by linarith
  have hk' : 0 < k := by linarith
  have h : 2 ≤ d * k / δ := by
    apply (le_div_iff₀ hp).mpr
    linarith only [hd, hδ, mul_le_mul_of_nonneg_left hk hd'.le]
  have he : Real.log ((d * k / δ)^2) = 2 * Real.log (d * k / δ) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [← he]
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ 2 * (d * k / δ) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      linarith only [mul_le_mul_of_nonneg_left hk hd'.le]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Corollary 11.6 with the determinant ratio of Theorem A.2. -/
theorem spectral_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℕ → ι → ℝ} {y : ℕ → ℝ} {μ R B : ℝ} {Θ : Set (ι → ℝ)}
    (hμ : 0 < μ) (hb : ∀ t < T, |y t| ≤ R) (hne : Θ.Nonempty)
    (hd : ∀ u ∈ Θ, u ⬝ᵥ u ≤ B^2) :
    (∑ t ∈ range T, (y t - vaw μ a y t)^2) -
      (⨅ u : Θ, ∑ t ∈ range T, (y t - a t ⬝ᵥ u.val)^2) ≤
      μ * B^2 + R^2 * Real.log ((precision μ a T).det / (precision μ a 0).det) := by
  rw [← DeterminantRegret.ratio hμ]
  exact spectral_regret hμ hb hne hd


/-- At any prediction time at least one entry of the padded input is zero. -/
theorem padded_feature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix (Fin T) ι ℝ) (hP : Pᵀ * P = 1) (w : Fin T → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (j : Fin T) (hj : w j = 0) :
    (Pᵀ *ᵥ w) ⬝ᵥ (Pᵀ *ᵥ w) ≤ (T : ℝ) - 1 := by
  let v := Pᵀ *ᵥ w
  have he : w ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ v := (dotProduct_transpose_mulVec P v w).symm
  have hh : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ v := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hP, one_mulVec]
  have hn : 0 ≤ (w - P *ᵥ v) ⬝ᵥ (w - P *ᵥ v) := sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ v) w, he, hh] at hn
  have ht : w ⬝ᵥ w + 1 ≤ (T : ℝ) := by
    calc
      _ = ∑ i, (w i * w i + if i = j then (1 : ℝ) else 0) := by
        simp [sum_add_distrib, dotProduct]
      _ ≤ ∑ _ : Fin T, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i = j
        · simp [hi, hj]
        · rw [if_neg hi, add_zero, ← sq]
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      _ = _ := by simp
  change v ⬝ᵥ v ≤ _
  linarith only [hn, ht]

/-- The finite-horizon bound of Corollary 11.6, including a single round. -/
theorem spectral_window {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s y : ℕ → ℝ} {μ R B : ℝ} {Θ : Set (ι → ℝ)}
    (P : Matrix (Fin T) ι ℝ) (hP : Pᵀ * P = 1)
    (ht : 0 < T) (hμ : 0 < μ) (hu : μ ≤ 1) (hs : ∀ t < T, |s t| ≤ 1)
    (hb : ∀ t < T, |y t| ≤ R) (hne : Θ.Nonempty) (hd : ∀ u ∈ Θ, u ⬝ᵥ u ≤ B^2) :
    let f := fun t => Pᵀ *ᵥ SquareLoss.history T s t
    (∑ t ∈ range T, (y t - vaw μ f y t)^2) -
      (⨅ u : Θ, ∑ t ∈ range T, (y t - f t ⬝ᵥ u.val)^2) ≤
      μ * B^2 + Fintype.card ι * R^2 * Real.log ((T : ℝ)^2 / μ) := by
  intro f
  let _ : Nonempty Θ := hne.to_subtype
  apply sub_le_comm.mp
  apply le_ciInf
  intro u
  apply sub_le_comm.mp
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast ht
  have hn : 0 ≤ (T : ℝ) - 1 := sub_nonneg.mpr ht'
  have ha (t : ℕ) (h : t < T) : f t ⬝ᵥ f t ≤ (Real.sqrt ((T : ℝ) - 1))^2 := by
    rw [Real.sq_sqrt hn]
    refine padded_feature P hP (SquareLoss.history T s t) ?_ ⟨t,h⟩ ?_
    · intro i
      unfold SquareLoss.history
      split
      · exact hs _ (by omega)
      · simp
    · simp [SquareLoss.history]
  have hr := vaw_uniform hμ hb ha u.val
  rw [← sum_div, ← sum_div, Real.sq_sqrt hn] at hr
  have hl : Real.log (1 + (T : ℝ) * (T - 1 : ℝ) / μ) ≤ Real.log ((T : ℝ)^2 / μ) := by
    apply Real.log_le_log (by positivity)
    field_simp
    linarith only [hu, ht']
  have hp (t : ℕ) : (y t - vaw μ f y t)^2 = (vaw μ f y t - y t)^2 := by ring
  have hq (t : ℕ) : (y t - f t ⬝ᵥ u.val)^2 = (f t ⬝ᵥ u.val - y t)^2 := by ring
  simp only [hp, hq]
  have hfirst := mul_le_mul_of_nonneg_left (hd _ u.property) hμ.le
  have hlast := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (Fintype.card ι : ℝ) * R^2)
  linarith only [hr, hfirst, hlast]

end LeanOptimization.OnlineControl.ShortBounds
