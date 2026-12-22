module

public import LeanControl.Guarantees
public import LeanControl.Identification

/-!
# Learning on a fitted plant

Lemma 8.5 for a stable plant with a bounded initial state. A strictly causal
linear policy acts on the estimated residuals. Their size is proved by
induction, so boundedness of the learner's state need not be assumed.
The result combines the fitted controller's projected updates with a
comparison on the true dynamics. No independence is needed after fitting.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset
noncomputable section

variable {E F P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {T : ℕ} {γ ε M R L Z G D : ℝ}
  {A Â : E →L[ℝ] E} {B B' : F →L[ℝ] E}
  {x y w X : ℕ → E} {u : ℕ → F}
  {W : P →ₗ[ℝ] ℕ → ℕ → E →L[ℝ] F} {m g : ℕ → P} {q : P} {K : Set P}

/-- Triangular feedback coefficients. Setting W p t i to zero for
i+h < t recovers a window of length h. -/
def feature (W : P →ₗ[ℝ] ℕ → ℕ → E →L[ℝ] F) (z : ℕ → E) (t : ℕ) : P →ₗ[ℝ] F where
  toFun p := dac (W p) z t
  map_add' := by intros; simp [dac, sum_add_distrib]
  map_smul' := by intros; simp [dac, smul_sum]

theorem feature_bound {z : ℕ → E} {t : ℕ} {p : P}
    (budget : (∑ i ∈ range t, ‖W p t i‖) ≤ M) (hz : ∀ i < t, ‖z i‖ ≤ 2) :
    ‖dac (W p) z t‖ ≤ M * 2 := by
  simpa [dac] using dac_error (z := 0) (z' := z) budget (show (0 : ℝ) ≤ 2 by norm_num)
    (by simpa using hz)

/-- An initial state can be injected as the first input to a zero-state system.
The extra input fits in the original horizon since n + 1 ≤ T. -/
theorem gain_with_initial_state
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (hR : 0 ≤ R) (init : ‖x 0‖ ≤ R) (n : ℕ) (hn : n < T)
    (bound : ∀ j < n, ‖x (j+1) - A (x j)‖ ≤ R) : ‖x n‖ ≤ γ * R := by
  let y : ℕ → E := fun i => Nat.casesOn i 0 x
  change ‖y (n+1)‖ ≤ _
  apply gain (n+1) hn R hR y rfl
  intro j hj
  cases j with
  | zero => change ‖x 0 - A 0‖ ≤ R; simpa using init
  | succ j => exact bound j (Nat.lt_of_succ_lt_succ hj)

variable {J : ℝ}

private theorem state_control
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : ‖x 0‖ ≤ J) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (hM : 0 ≤ M) (radius : γ * max J (‖B‖ * (M*2) + 1) + M*2 ≤ R)
    (t : ℕ) (ht : t < T) (action : ∀ i ≤ t, ‖u i‖ ≤ M*2) : ‖x t‖ + ‖u t‖ ≤ R := by
  refine (add_le_add ?_ (action t le_rfl)).trans radius
  apply gain_with_initial_state gain (le_max_of_le_right (by positivity))
    (init.trans (le_max_left _ _)) t ht
  intro i hi
  have ht' := hi.trans ht
  change ‖x (i+1) - A (x i)‖ ≤ _
  rw [actual i ht', add_assoc, add_sub_cancel_left]
  exact le_max_of_le_right ((norm_add_le _ _).trans (add_le_add (B.le_opNorm_of_le (action i hi.le)) (noise i ht')))

/-- The feedback loop cannot amplify modeling errors past twice the
original disturbance bound under this explicit small-error condition. -/
theorem residual_bound_of_initial_bound (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : ‖x 0‖ ≤ J) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * max J (‖B‖ * (M*2) + 1) + M*2 ≤ R) (small : ε * R ≤ 1)
    (budget : ∀ t < T, (∑ i ∈ range t, ‖W (m t) t i‖) ≤ M)
    (act : ∀ t < T, u t = dac (W (m t)) (residual Â B' x u) t)
    (t : ℕ) (ht : t < T) :
    ‖x t‖ + ‖u t‖ ≤ R ∧ ‖residual Â B' x u t‖ ≤ 2 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have b := state_control gain init actual noise hM radius t ht (by
      intro i hi
      have lt := lt_of_le_of_lt hi ht
      rw [act i lt]
      exact feature_bound (budget i lt)
        (fun j hj => (ih j (lt_of_lt_of_le hj hi) (hj.trans lt)).2))
    refine ⟨b, ?_⟩
    have a := (residual_error hA hB hε (actual t ht) b).trans small
    exact (norm_le_norm_sub_add _ (w t)).trans ((add_le_add a (noise t ht)).trans (by norm_num))

/-- Zero-start specialization of the residual estimate. -/
theorem residual_bound (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : x 0 = 0) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * (‖B‖ * (M*2) + 1) + M*2 ≤ R) (small : ε * R ≤ 1)
    (budget : ∀ t < T, (∑ i ∈ range t, ‖W (m t) t i‖) ≤ M)
    (act : ∀ t < T, u t = dac (W (m t)) (residual Â B' x u) t)
    (t : ℕ) (ht : t < T) :
    ‖x t‖ + ‖u t‖ ≤ R ∧ ‖residual Â B' x u t‖ ≤ 2 := by
  have rad : γ * max 0 (‖B‖ * (M*2) + 1) + M*2 ≤ R := by
    rw [max_eq_right (by positivity)]
    exact radius
  exact residual_bound_of_initial_bound hA hB hε hM gain (by simp [init] : ‖x 0‖ ≤ 0)
    actual noise rad small budget act t ht

def fitted (Â : E →L[ℝ] E) (B' : F →L[ℝ] E)
    (W : P →ₗ[ℝ] ℕ → ℕ → E →L[ℝ] F) (z X : ℕ → E) : Model E P (E × F) :=
  gpc (fun _ => Â.toLinearMap) (fun _ => B'.toLinearMap) (fun _ => 0) (feature W z) X

private theorem fitted_point (z X : ℕ → E) (t : ℕ) (p : P) (s : E) :
    (fitted Â B' W z X).point t p s = (X t + s, dac (W p) z t) := by
  rw [fitted, gpc_point, LinearMap.zero_apply, zero_add]
  rfl

/-- Lemma 8.5 for a common initial state of norm at most J.
The initial state enters only through the radius condition.
M bounds the mass of admissible policies. Z controls its growth
in parameter space. The learner uses no true disturbances. -/
theorem fitted_regret_of_initial_bound {c : ℕ → E × F → ℝ}
    (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hg : 0 ≤ γ)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : ‖x 0‖ ≤ J) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * max J (‖B‖ * (M*2) + 1) + M*2 ≤ R) (small : ε * R ≤ 1)
    (stable : 2 * γ * ε ≤ 1)
    (budget : ∀ p ∈ K, ∀ t < T, (∑ i ∈ range t, ‖W p t i‖) ≤ M)
    (growth : ∀ p, ∀ t < T, (∑ i ∈ range t, ‖W p t i‖) ≤ Z * ‖p‖)
    (act : ∀ t < T, u t = dac (W (m t)) (residual Â B' x u) t)
    (base₀ : X 0 = x 0) (base : ∀ t < T, X (t+1) = Â (X t) + residual Â B' x u t)
    (run : ReplayRun (fitted Â B' W (residual Â B' x u) X) c K m g T L D G)
    (scale : L * (1 * (2 * γ) * (‖B'‖ * (2 * Z)) + 2 * Z) ≤ G)
    (hq : q ∈ K) (start : ‖m 0 - q‖ ≤ D)
    (comp₀ : y 0 = x 0) (comp : ∀ t < T, y (t+1) = A (y t) + B (dac (W q) w t) + w t) :
    (∑ t ∈ range T, (c t (x t,u t) - c t (y t,dac (W q) w t))) ≤
      D * (G + L * 1 * (2 * γ) ^ 2 * (‖B'‖ * (2 * Z))) * Real.sqrt T +
      T * (L * (2 * γ * (2 + ‖B'‖ * M) + M) * (ε * R)) := by
  let z := residual Â B' x u
  let H := fitted Â B' W z X
  have bound := residual_bound_of_initial_bound hA hB hε hM gain init actual noise radius small
    (fun t ht => budget (m t) (run.run.mem t ht.le) t ht) act
  have fgain : HasGain (fun _ => Â.toLinearMap.toAddMonoidHom) T (2 * γ) :=
    estimated_gain gain hε (fun _ _ s => (Â - A).le_of_opNorm_le hA s) stable
  have cert : H.Bounds T (2 * γ) (‖B'‖ * (2 * Z)) 1 (2 * Z) := by
    apply gpc_bounds (by positivity) (norm_nonneg _) le_rfl (by positivity)
    · simpa only [LinearMap.comp_zero, add_zero] using fgain
    · exact fun _ _ a => B'.le_opNorm a
    · intro _ _ a
      simp
    · intro t ht p
      refine (feature_bound (growth p t ht) (z := z) (fun i hi =>
        (bound i (hi.trans ht)).2)).trans ?_
      exact le_of_eq (by ring)
  have reg := run.regret cert scale hq start
  have path (t : ℕ) (ht : t ≤ T) : X t + H.path m t = x t := by
    induction t with
    | zero =>
      change X 0 + 0 = _
      rw [base₀, add_zero]
    | succ t ih =>
      have lt : t < T := ht
      rw [base t lt, Model.path_succ]
      change Â (X t) + z t + ((Â (H.path m t) + B' (0 : F)) + B' (dac (W (m t)) z t)) = _
      have eq : u t = dac (W (m t)) z t := act t lt
      rw [map_zero, add_zero, ← eq]
      calc
        _ = Â (X t + H.path m t) + B' (u t) + z t := by rw [map_add]; abel
        _ = _ := by rw [ih lt.le]; exact (residual_exact x u t).symm
  let y' := fun t => X t + H.fixed q t
  have est (t : ℕ) (ht : t < T) :
      y' (t+1) = Â (y' t) + B' (dac (W q) z t) + z t := by
    unfold y'
    rw [base t ht, Model.fixed_succ]
    change Â (X t) + z t + ((Â (H.fixed q t) + B' (0 : F)) + B' (dac (W q) z t)) = _
    rw [map_add, map_zero]
    abel
  have hR : 0 ≤ R := le_trans (by positivity) radius
  refine transfer_regret (c := fun t a b => c t (a,b)) hA hB hε hR hM run.cost_nn
    gain stable ?_ (budget q hq) ?_ actual comp est (fun t ht => (bound t ht).1) ?_ ?_
  · intro t ht s s' v v'
    refine (le_abs_self _).trans ((run.lip t ht (s',v') (s,v)).trans ?_)
    apply mul_le_mul_of_nonneg_left _ run.cost_nn
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · change X 0 + 0 = _
    rw [base₀, comp₀, add_zero]
  · intro t ht
    refine state_control gain (comp₀.symm ▸ init : ‖y 0‖ ≤ J) comp noise hM radius t ht ?_
    intro i hi
    exact feature_bound (budget q hq i (lt_of_le_of_lt hi ht))
      (fun j hj => (noise j (hj.trans (lt_of_le_of_lt hi ht))).trans (by norm_num))
  · refine le_trans (le_of_eq ?_) reg
    apply sum_congr rfl
    intro t ht
    have lt := mem_range.mp ht
    change c t (x t,u t) - c t (y' t,dac (W q) z t) =
      c t (H.point t (m t) (H.path m t)) - c t (H.point t q (H.fixed q t))
    have hp (p : P) (s : E) : H.point t p s = (X t + s,dac (W p) z t) := fitted_point z X t p s
    rw [hp, hp, path t lt.le, show u t = dac (W (m t)) z t from act t lt]

/-- Lemma 8.5 for the zero initial state in the book. -/
theorem fitted_regret {c : ℕ → E × F → ℝ}
    (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hg : 0 ≤ γ)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : x 0 = 0) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * (‖B‖ * (M*2) + 1) + M*2 ≤ R) (small : ε * R ≤ 1)
    (stable : 2 * γ * ε ≤ 1)
    (budget : ∀ p ∈ K, ∀ t < T, (∑ i ∈ range t, ‖W p t i‖) ≤ M)
    (growth : ∀ p, ∀ t < T, (∑ i ∈ range t, ‖W p t i‖) ≤ Z * ‖p‖)
    (act : ∀ t < T, u t = dac (W (m t)) (residual Â B' x u) t)
    (base₀ : X 0 = 0) (base : ∀ t < T, X (t+1) = Â (X t) + residual Â B' x u t)
    (run : ReplayRun (fitted Â B' W (residual Â B' x u) X) c K m g T L D G)
    (scale : L * (1 * (2 * γ) * (‖B'‖ * (2 * Z)) + 2 * Z) ≤ G)
    (hq : q ∈ K) (start : ‖m 0 - q‖ ≤ D)
    (comp₀ : y 0 = 0) (comp : ∀ t < T, y (t+1) = A (y t) + B (dac (W q) w t) + w t) :
    (∑ t ∈ range T, (c t (x t,u t) - c t (y t,dac (W q) w t))) ≤
      D * (G + L * 1 * (2 * γ) ^ 2 * (‖B'‖ * (2 * Z))) * Real.sqrt T +
      T * (L * (2 * γ * (2 + ‖B'‖ * M) + M) * (ε * R)) := by
  have rad : γ * max 0 (‖B‖ * (M*2) + 1) + M*2 ≤ R := by
    rw [max_eq_right (by positivity)]
    exact radius
  exact fitted_regret_of_initial_bound hA hB hε hM hZ hg gain (by simp [init] : ‖x 0‖ ≤ 0)
    actual noise rad small stable budget growth act (base₀.trans init.symm) base run scale hq start
    (comp₀.trans init.symm) comp

end
end LeanOptimization.OnlineControl.Identification
