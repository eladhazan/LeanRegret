module

public import LeanOptimization.OnlineControl.Unknown

/-!
# Fitted GPC with a finite window

Lemma 8.5 of *Introduction to Online Control*. The learner uses the last
h inferred residuals. The fixed comparator uses the last h true disturbances.
The bound is uniform both in the horizon and the fitted system. The only
model dependence of the step size is through the observed input matrix.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Identification

open Finset
noncomputable section

variable {E F P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {h T : ℕ} {γ ε r R L D : ℝ}
  {M : Fin h → P →ₗ[ℝ] E →ₗ[ℝ] F}

/-- The continuous operator on states induced by a single policy block.
For Frobenius parameters the hypothesis is the block projection bound. -/
def lagBlock (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖) (j : Fin h) (p : P) :
    E →L[ℝ] F :=
  (M j p).mkContinuous ‖p‖ (op j p)

/-- The block with index j acts at time t on time t−(j+1), if available. -/
def lagWeights (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖) :
    P →ₗ[ℝ] ℕ → ℕ → E →L[ℝ] F where
  toFun p t i := ∑ j : Fin h,
    if j.val + 1 ≤ t ∧ t - (j.val + 1) = i then lagBlock op j p else 0
  map_add' := by
    intro p q
    funext t i
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split
    · ext v
      exact congrArg (fun f : E →ₗ[ℝ] F => f v) (map_add (M j) p q)
    · simp
  map_smul' := by
    intro a p
    funext t i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro j _
    split
    · ext v
      exact congrArg (fun f : E →ₗ[ℝ] F => f v) (map_smul (M j) a p)
    · simp

theorem lagWeights_mass (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖) (p : P) (t : ℕ) :
    ∑ i ∈ range t, ‖lagWeights op p t i‖ ≤ ∑ j, ‖lagBlock op j p‖ := by
  simp only [lagWeights, LinearMap.coe_mk, AddHom.coe_mk]
  refine (sum_le_sum (fun i _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases hj : j.val + 1 ≤ t
  · have ht : t - (j.val + 1) ∈ range t := mem_range.mpr (by omega)
    simp [hj, apply_ite (fun x : E →L[ℝ] F => ‖x‖), ht]
  · simp [hj]

theorem lagWeights_dac (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖) (p : P) (z : ℕ → E)
    (t : ℕ) : dac (lagWeights op p) z t = history M z 1 t p := by
  simp only [dac, lagWeights, history, LinearMap.coe_mk, AddHom.coe_mk,
    _root_.sum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val + 1 ≤ t
  · have ht : t - (j.val + 1) ∈ range t := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem _ ht]
    · simp [delay, hj, lagBlock]
    · intro i _ hi
      simp [Ne.symm hi]
  · simp [delay, hj]

theorem lagWeights_feature (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖) (z : ℕ → E) :
    feature (lagWeights op) z = history M z 1 := by
  funext t
  exact LinearMap.ext fun p => lagWeights_dac op p z t

theorem lagWeights_growth (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖) (p : P) (t : ℕ) :
    ∑ i ∈ range t, ‖lagWeights op p t i‖ ≤ h * ‖p‖ := by
  refine (lagWeights_mass op p t).trans ?_
  calc
    _ ≤ ∑ _j : Fin h, ‖p‖ := sum_le_sum fun j _ =>
      (lagBlock op j p).opNorm_le_bound (norm_nonneg p) (op j p)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Use the doubled gradient scale of Theorem 7.2 for residuals of norm ≤ 2,
and the fitted dynamics gain 2γ. -/
def fittedScale (L : ℝ) (h : ℕ) (γ b : ℝ) : ℝ :=
  2 * (L * h * (1 + 2 * γ * b^2))

theorem fittedScale_ge {β : ℝ} (hL : 0 ≤ L) (hg : 0 ≤ γ) (h : ℕ) :
    L * (1 * (2 * γ) * (β * (2 * h)) + 2 * h) ≤ fittedScale L h γ (max 1 β) := by
  have hpow : β ≤ (max 1 β)^2 :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))
  unfold fittedScale
  linarith only [mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ L * γ * (h : ℝ) by positivity)]

variable {A Â : E →L[ℝ] E} {B B' : F →L[ℝ] E}
  {x y w X : ℕ → E} {u : ℕ → F}
  {m g : ℕ → P} {q : P} {K : Set P} {c : ℕ → E × F → ℝ}

/-- Lemma 8.5 with explicit constants. Take R = γ(2‖B‖r+1)+2r.
All coefficients on the right depend on the true system and the fixed
policy and cost bounds only. The step size uses the fitted input norm. -/
theorem fitted_dac_regret
    (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hr : 0 ≤ r) (hg : 0 ≤ γ)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : x 0 = 0) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * (‖B‖ * (r*2) + 1) + r*2 ≤ R) (small : ε * R ≤ 1)
    (stable : 2 * γ * ε ≤ 1)
    (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖)
    (budget : ∀ p ∈ K, (∑ j, ‖lagBlock op j p‖) ≤ r)
    (diam : ∀ p ∈ K, ∀ p' ∈ K, ‖p - p'‖ ≤ D)
    (act : ∀ t < T, u t = history M (residual Â B' x u) 1 t (m t))
    (base₀ : X 0 = 0) (base : ∀ t < T, X (t+1) = Â (X t) + residual Â B' x u t)
    (run : ReplayRun (gpc (fun _ => Â.toLinearMap) (fun _ => B'.toLinearMap) (fun _ => 0)
      (history M (residual Â B' x u) 1) X) c K m g T L D (fittedScale L h γ (max 1 ‖B'‖)))
    (hq : q ∈ K)
    (comp₀ : y 0 = 0) (comp : ∀ t < T, y (t+1) = A (y t) + B (history M w 1 t q) + w t) :
    let b := 1 + ‖B‖
    (∑ t ∈ range T, (c t (x t,u t) - c t (y t,history M w 1 t q))) ≤
      D * (fittedScale L h γ b + L * (2 * γ) ^ 2 * (b * (2 * h))) * Real.sqrt T +
      T * (L * (2 * γ * (2 + b * r) + r) * (ε * R)) := by
  have H := fitted_regret (W := lagWeights op) (c := c) (m := m) (g := g)
    (G := fittedScale L h γ (max 1 ‖B'‖)) (Z := h)
    hA hB hε hr (by positivity) hg gain init actual noise radius small stable
    (fun p hp t _ => (lagWeights_mass op p t).trans (budget p hp))
    (fun p t _ => lagWeights_growth op p t)
    (fun t ht => by rw [lagWeights_dac]; exact act t ht) base₀ base
    (by rw [fitted, lagWeights_feature]; exact run)
    (fittedScale_ge run.cost_nn hg h) hq (diam _ (run.run.mem 0 (by omega)) _ hq)
    comp₀ (fun t ht => by rw [lagWeights_dac]; exact comp t ht)
  simp only [lagWeights_dac, mul_one] at H
  have hL := run.cost_nn
  have hD := run.radius
  have hR : 0 ≤ R := (show 0 ≤ γ * (‖B‖ * (r*2) + 1) + r*2 by positivity).trans radius
  have hβ : ‖B'‖ ≤ 1 + ‖B‖ :=
    (norm_le_norm_sub_add B' B).trans (add_le_add_left (hB.trans hε') _)
  have hb : max 1 ‖B'‖ ≤ 1 + ‖B‖ := max_le (le_add_of_nonneg_right (norm_nonneg _)) hβ
  refine H.trans ?_
  dsimp only [fittedScale]
  gcongr

/-- The plant trajectory with a supplied input and disturbance sequence. -/
def driven (A : E →L[ℝ] E) (B : F →L[ℝ] E) (v : ℕ → F) (z : ℕ → E) : ℕ → E
  | 0 => 0
  | t+1 => A (driven A B v z t) + B (v t) + z t

/-- The fixed policy p is replayed from the start using the given model and
signal. Both the state recursion and all DAC actions use that same signal. -/
def dacLoss (A : E →L[ℝ] E) (B : F →L[ℝ] E) (M : Fin h → P →ₗ[ℝ] E →ₗ[ℝ] F)
    (c : ℕ → E × F → ℝ) (z : ℕ → E) (t : ℕ) (p : P) : ℝ :=
  let v := fun i => history M z 1 i p
  c t (driven A B v z t, v t)

theorem dacLoss_eq (z : ℕ → E) :
    (gpc (fun _ => A.toLinearMap) (fun _ => B.toLinearMap) (fun _ => 0)
      (history M z 1) (driven A B 0 z)).unary c = dacLoss A B M c z := by
  let H := gpc (fun _ => A.toLinearMap) (fun _ => B.toLinearMap) (fun _ => 0)
    (history M z 1) (driven A B 0 z)
  funext t p
  have eq : driven A B 0 z t + H.fixed p t =
      driven A B (fun i => history M z 1 i p) z t := by
    induction t with
    | zero => change (0 : E) + 0 = 0; simp
    | succ t ih =>
      rw [driven, Model.fixed_succ, driven, ← ih]
      change A (driven A B 0 z t) + B 0 + z t +
        (A (H.fixed p t) + B 0 + B (history M z 1 t p)) =
          A (driven A B 0 z t + H.fixed p t) + B (history M z 1 t p) + z t
      rw [map_add, map_zero]
      abel
  rw [Model.unary, gpc_point, LinearMap.zero_apply, zero_add, eq]
  rfl

theorem dacLoss_convex (z : ℕ → E) (t : ℕ) (hc : ConvexOn ℝ Set.univ (c t)) :
    ConvexOn ℝ Set.univ (dacLoss A B M c z t) := by
  rw [← dacLoss_eq]
  exact Model.convex_unary _ _ convex_univ hc (fun _ _ => Set.mem_univ _)

/-- Regret in Lemma 8.5. The chosen subgradient supports the fitted loss
on observed residuals. The infimum uses the true dynamics and disturbances.
For any model errors at most ε ≤ 1, εR ≤ 1 and 2γε ≤ 1, this is a bound
of order √T + εT with constants independent of the fitted matrices. -/
theorem fitted_policy_regret
    (hT : 0 < T) (hh : 0 < h) (hL : 0 < L) (hD : 0 < D)
    (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hr : 0 ≤ r) (hg : 0 ≤ γ)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : x 0 = 0) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * (‖B‖ * (r*2) + 1) + r*2 ≤ R) (small : ε * R ≤ 1)
    (stable : 2 * γ * ε ≤ 1)
    (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖)
    (budget : ∀ p ∈ K, (∑ j, ‖lagBlock op j p‖) ≤ r)
    (diam : ∀ p ∈ K, ∀ p' ∈ K, ‖p - p'‖ ≤ D) (cv : Convex ℝ K)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (act : ∀ t < T, u t = history M (residual Â B' x u) 1 t (m t))
    (update : IsProjectedRun K T
      (fun _ => D / (fittedScale L h γ (max 1 ‖B'‖) * Real.sqrt T)) m g)
    (support : ∀ t < T, ∀ p, let l := dacLoss Â B' M c (residual Â B' x u) t
      l (m t) + inner ℝ (g t) (p - m t) ≤ l p) :
    let b := 1 + ‖B‖
    (∑ t ∈ range T, c t (x t, u t)) - (⨅ p : K, ∑ t ∈ range T, dacLoss A B M c w t p) ≤
      D * (fittedScale L h γ b + L * (2 * γ) ^ 2 * (b * (2 * h))) * Real.sqrt T +
      T * (L * (2 * γ * (2 + b * r) + r) * (ε * R)) := by
  let z := residual Â B' x u
  let X := driven Â B' 0 z
  have base : ∀ t < T, X (t+1) = Â (X t) + z t := by
    intro t _
    simp [X, driven]
  have run : ReplayRun (gpc (fun _ => Â.toLinearMap) (fun _ => B'.toLinearMap) (fun _ => 0)
      (history M z 1) X) c K m g T L D (fittedScale L h γ (max 1 ‖B'‖)) := by
    refine ⟨hT, hD, ?_, hL.le, lip, cv, update, ?_⟩
    · unfold fittedScale
      positivity
    · unfold X
      rw [dacLoss_eq]
      exact support
  let _ : Nonempty K := ⟨⟨m 0, update.mem 0 (Nat.zero_le _)⟩⟩
  apply sub_le_comm.mp
  apply le_ciInf
  intro p
  apply sub_le_comm.mp
  rw [← sum_sub_distrib]
  exact fitted_dac_regret hA hB hε hε' hr hg gain init actual noise radius small stable
    op budget diam act (X := X) rfl base run p.property
    (y := driven A B (fun i => history M w 1 i p.val) w) rfl (fun _ _ => rfl)

end
end LeanOptimization.OnlineControl.Identification
