module

public import LeanControl.Unknown
public import LeanControl.FiniteMemory
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Warm starts in Exercises 8.1 and 8.2

The state, residual and regret arguments below adapt LeanRegret's
LeanControl/Unknown.lean (Copyright 2026 Elad Hazan, Apache-2.0).
The initial condition is now a common bounded state. The gain acts on
one extra input, giving a uniform radius that includes the initial state.
-/

@[expose] public section
namespace ControlSolutions.WarmStart
open LeanOptimization.OnlineControl LeanOptimization.OnlineControl.Identification
open Finset
noncomputable section

variable {E F P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {T : ℕ} {γ ε M R L Z G D : ℝ}
  {A Â : E →L[ℝ] E} {B B' : F →L[ℝ] E}
  {x y w X : ℕ → E} {u : ℕ → F}
  {W : P →ₗ[ℝ] ℕ → ℕ → E →L[ℝ] F} {m g : ℕ → P} {q : P} {K : Set P}


/-- An initial state can be injected as the first input to a zero-state system. -/
theorem prepend (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
    (hR : 0 ≤ R) (init : ‖x 0‖ ≤ R) (n : ℕ)
    (bound : ∀ j < n, ‖x (j+1) - A (x j)‖ ≤ R) : ‖x n‖ ≤ γ * R := by
  let y : ℕ → E := fun i => Nat.casesOn i 0 x
  change ‖y (n+1)‖ ≤ _
  apply gain (n+1) (n+1) le_rfl R hR y rfl
  intro j hj
  cases j with
  | zero => change ‖x 0 - A 0‖ ≤ R; simpa using init
  | succ j => exact bound j (Nat.lt_of_succ_lt_succ hj)

/-- Time-independent gain implies a summable geometric envelope. -/
theorem decay (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
    (hg : 1 ≤ γ) (n : ℕ) : ‖A ^ n‖ ≤ γ * (1 - 1/γ) ^ n := by
  apply FiniteMemory.decay_of_stability A hg _ n
  intro t y init h
  simpa using prepend gain zero_le_one init t h

variable {J : ℝ}

private theorem state_control
    (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
    (init : ‖x 0‖ ≤ J) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (hM : 0 ≤ M) (radius : γ * max J (‖B‖ * (M*2) + 1) + M*2 ≤ R)
    (t : ℕ) (ht : t < T) (action : ∀ i ≤ t, ‖u i‖ ≤ M*2) : ‖x t‖ + ‖u t‖ ≤ R := by
  refine (add_le_add ?_ (action t le_rfl)).trans radius
  apply prepend gain (le_max_of_le_right (by positivity)) (init.trans (le_max_left _ _)) t
  intro i hi
  have ht' := hi.trans ht
  change ‖x (i+1) - A (x i)‖ ≤ _
  rw [actual i ht', add_assoc, add_sub_cancel_left]
  exact le_max_of_le_right ((norm_add_le _ _).trans (add_le_add (B.le_opNorm_of_le (action i hi.le)) (noise i ht')))

/-- The feedback loop cannot amplify modeling errors past twice the
original disturbance bound under this explicit small-error condition. -/
theorem warm_residual (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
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

private theorem fitted_point (z X : ℕ → E) (t : ℕ) (p : P) (s : E) :
    (fitted Â B' W z X).point t p s = (X t + s, dac (W p) z t) := by
  rw [fitted, gpc_point, LinearMap.zero_apply, zero_add]
  rfl

/-- Lemma 8.5, with the controller, trajectory bounds and constants made
explicit. M bounds the mass of admissible policies. Z controls its growth
in parameter space. R is a state-plus-action bound and D a starting
parameter distance. The learner uses no true disturbances. -/
theorem warm_regret {c : ℕ → E × F → ℝ}
    (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hg : 0 ≤ γ)
    (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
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
  have bound := warm_residual hA hB hε hM gain init actual noise radius small
    (fun t ht => budget (m t) (run.run.mem t ht.le) t ht) act
  have fgain : HasGain (fun _ => Â.toLinearMap.toAddMonoidHom) T (2 * γ) :=
    estimated_gain (gain T) hε (fun _ _ s => (Â - A).le_of_opNorm_le hA s) stable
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
    (gain T) stable ?_ (budget q hq) ?_ actual comp est (fun t ht => (bound t ht).1) ?_ ?_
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

theorem geometric {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) (n : ℕ) :
    (∑ i ∈ range n, q^i) ≤ 1/(1-q) := by
  rw [le_div_iff₀ (sub_pos.mpr lt)]
  linarith only [geom_sum_mul q n, pow_nonneg hq n]

theorem sum_powers (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
    (hg : 1 ≤ γ) (times : ℕ → ℕ) (ht : ∀ n, n ≤ times n) (x : E) (n : ℕ) :
    (∑ t ∈ range n, ‖(A ^ times t) x‖) ≤ γ^2 * ‖x‖ := by
  have hp : 0 < γ := by linarith
  let q := 1-1/γ
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa))
  have lt : q < 1 := sub_lt_self _ (by positivity)
  have aux : (∑ i ∈ range n, q^i) ≤ γ := by
    simpa [q] using geometric hq lt n
  calc
    _ ≤ ∑ t ∈ range n, γ * q^t * ‖x‖ := by
      apply sum_le_sum
      intro i _
      exact ((A ^ times i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right ((decay gain hg _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq lt.le (ht i)) hp.le))
            (norm_nonneg x))
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum, sq]
      gcongr

/-- W i maps a state to its outer product with the i-th sign. -/
theorem probe_bias {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
    (hg : 1 ≤ γ) (x : E) (n k j : ℕ)
    (W : ℕ → E →L[ℝ] V) (hs : 0 ≤ R) (hw : ∀ i < n, ‖W i‖ ≤ R) :
    ‖∑ i ∈ range n, W i ((A ^ (i*(k+1)+j+1)) x)‖ ≤ R * (γ^2 * ‖x‖) := by
  have bound := sum_powers gain hg (fun i => i*(k+1)+j+1) (by
    intro i; rw [Nat.mul_add, Nat.mul_one]; omega) x n
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left bound hs))
  rw [mul_sum]
  exact sum_le_sum fun i hi => (W i).le_of_opNorm_le (hw i (mem_range.mp hi)) _

/-- Clearing the history changes a fixed DAC's actions for at most h rounds.
After that, the difference of the states evolves freely. -/
theorem reset (gain : ∀ n, HasGain (fun _ => A.toLinearMap.toAddMonoidHom) n γ)
    (hg : 1 ≤ γ) {c : ℕ → E × F → ℝ} {v : ℕ → F} (h : ℕ)
    (hL : 0 ≤ L) (lip : ∀ t a b, |c t a - c t b| ≤ L * ‖a-b‖)
    (left : ∀ i, x (i+1) = A (x i) + B (u i) + w i)
    (right : ∀ i, y (i+1) = A (y i) + B (v i) + w i)
    (agree : ∀ i, h ≤ i → u i = v i)
    (first : ∀ i < h, ‖(x i,u i) - (y i,v i)‖ ≤ R) (n : ℕ) :
    ∑ i ∈ range n, |c i (x i,u i) - c i (y i,v i)| ≤
      h * (L*R) + L*(γ^2 * ‖x h - y h‖) := by
  have tail (i : ℕ) : x (h+i) - y (h+i) = (A^i) (x h - y h) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, left, right, agree _ (by omega), add_sub_add_right_eq_sub,
        add_sub_add_right_eq_sub, ← map_sub, ih, pow_succ', mul_apply_eq_comp]
  refine (sum_le_sum_of_subset_of_nonneg
    (range_mono (show n ≤ h+n by omega)) (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · have init := sum_le_sum (s := range h) fun t ht =>
      (lip t (x t,u t) (y t,v t)).trans
        (mul_le_mul_of_nonneg_left (first t (mem_range.mp ht)) hL)
    simpa using init
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_powers gain hg id (fun _ => le_rfl) (x h - y h) n) hL)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    refine (lip _ _ _).trans ?_
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, agree _ (show h ≤ h+i by omega),
      sub_self, norm_zero, max_eq_left (norm_nonneg _), tail, id_eq]
    exact le_rfl

/-- The smallest integral number of blocks prescribed by a budget
C / ε², with ε = T^(-1/3). The constant may include the confidence term. -/
def blocksNeeded (T C : ℝ) : ℕ := ⌈C / (T ^ (-(1/3 : ℝ)))^2⌉₊

theorem block_count {t C : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ C) :
    C / (t ^ (-(1/3 : ℝ)))^2 ≤ blocksNeeded t C ∧
    (blocksNeeded t C : ℝ) ≤ (C+1) * t ^ (2/3 : ℝ) := by
  have hp : 0 < t := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have factor : C / (t ^ (-(1/3 : ℝ)))^2 = C * t ^ (2/3 : ℝ) := by
    rw [Real.rpow_neg hp.le, inv_pow, div_inv_eq_mul, ← Real.rpow_mul_natCast hp.le]
    norm_num
  unfold blocksNeeded
  rw [factor, add_mul, one_mul]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ C * t ^ (2/3 : ℝ))).le.trans
    (add_le_add le_rfl (Real.one_le_rpow ht (by norm_num)))

/-- Regret accounting for any prefix of an epoch. Use zero for absent phases.
The second premise also permits a run tuned to the entire epoch length. -/
theorem epoch {t C k P S E₀ H a b d : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ C)
    (hk : 0 ≤ k) (hp : 0 ≤ P) (hs : 0 ≤ S) (hh : 0 ≤ H)
    (probe : a ≤ P * ((k+1) * blocksNeeded t C))
    (learn : b ≤ S * Real.sqrt t + E₀ * (t * t ^ (-(1/3 : ℝ))))
    (restart : d ≤ H) :
    a + b + d ≤ (P*(k+1)*(C+1) + S + E₀ + H) * t ^ (2/3 : ℝ) := by
  have tp : 0 < t := by linarith
  have control := probe.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (block_count ht hc).2 (by positivity : 0 ≤ k+1)) hp)
  have eq : t * t ^ (-(1/3 : ℝ)) = t ^ (2/3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add tp]; norm_num
  rw [eq, Real.sqrt_eq_rpow] at learn
  have fit := learn.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1/2 : ℝ) ≤ 2/3)) hs) le_rfl)
  have init := restart.trans (le_mul_of_one_le_right hh
    (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 2/3)))
  linarith only [control, fit, init]

/-- A pointwise guarantee for all fixed comparators on the good fitting event
implies the same bound for the chance of *any* comparator violating it. -/
theorem simultaneous {Ω C : Type*} [Fintype Ω] (bad : Ω → Prop)
    [DecidablePred bad] (r : Ω → C → ℝ) {δ K : ℝ}
    (chance : (↑(#{ω : Ω | bad ω}) : ℝ) / Fintype.card Ω ≤ δ)
    (good : ∀ ω, ¬ bad ω → ∀ q, r ω q ≤ K)
    [DecidablePred (fun ω => ∃ q, K < r ω q)] :
    (↑(#{ω : Ω | ∃ q, K < r ω q}) : ℝ) / Fintype.card Ω ≤ δ := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) chance
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro ω hω
  obtain ⟨q,hq⟩ := (mem_filter.mp hω).2
  exact mem_filter.mpr ⟨mem_univ _, by_contra fun h => hq.not_ge (good ω h q)⟩

end
end ControlSolutions.WarmStart
