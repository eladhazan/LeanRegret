module

public import LeanOptimization.OnlineControl.Policies

/-!
# From plant and information pattern to regret

Theorems 7.2 and 15.1, regret part. We give explicit constants for
the maximum product norm on cost arguments. The comparison is to a
fixed parameter on the same sequence of disturbances and costs.
The gradient oracle must support the replay loss at the current iterate.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl

open Finset

variable {S U E Y Q : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

variable {T h : ℕ} {γ β d Z L R G b v : ℝ} {x g : ℕ → E} {u : E} {D : Set E}
  {A : ℕ → S →ₗ[ℝ] S} {B : ℕ → U →ₗ[ℝ] S}
  {K : ℕ → S →ₗ[ℝ] U} {C : ℕ → S →ₗ[ℝ] Y}

/-- Projected updates and access to the replay loss. No gradient norm
assumption or comparison of actual and replayed losses is needed here. -/
structure ReplayRun (P : Model S E Q) (c : ℕ → Q → ℝ)
    (D : Set E) (x g : ℕ → E) (T : ℕ) (L R G : ℝ) : Prop where
  horizon : 0 < T
  radius : 0 < R
  scale : 0 < G
  cost_nn : 0 ≤ L
  lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖
  convex : Convex ℝ D
  run : IsProjectedRun D T (fun _ => R / (G * Real.sqrt T)) x g
  support : ∀ t < T, ∀ y, P.unary c t (x t) + inner ℝ (g t) (y - x t) ≤ P.unary c t y

theorem ReplayRun.regret {P : Model S E Q} {c : ℕ → Q → ℝ}
    (r : ReplayRun P c D x g T L R G) (h : P.Bounds T γ b d v)
    (scale : L * (d * γ * b + v) ≤ G) (hu : u ∈ D) (start : ‖x 0 - u‖ ≤ R) :
    ∑ t ∈ range T, (P.paid c x t - P.unary c t u) ≤
      R * (G + L * d * γ ^ 2 * b) * Real.sqrt T :=
  h.regret r.cost_nn r.lip r.radius r.scale r.horizon r.run r.convex hu start
    (fun t ht => (h.gradient r.cost_nn r.lip t ht _ _ (r.support t ht)).trans scale)
    (fun t ht => r.support t ht u)

/-- Full observation. The h blocks see w(t-1), ..., w(t-h).
Use a common baseline X, evolving under K with no learned correction.
See gpc_trajectory and gpc_point for the actual state and action. -/
theorem gpc_regret {X w : ℕ → S} {M : Fin h → E →ₗ[ℝ] S →ₗ[ℝ] U}
    {c : ℕ → S × U → ℝ}
    (hg : 0 ≤ γ) (hb : 0 ≤ β) (hd : 1 ≤ d)
    (gain : HasGain (fun t => (A t + (B t).comp (K t)).toAddMonoidHom) T γ)
    (bnd : ∀ t < T, ∀ a, ‖B t a‖ ≤ β * ‖a‖)
    (feedback : ∀ t < T, ∀ s, ‖K t s‖ ≤ d * ‖s‖)
    (op : ∀ i m s, ‖M i m s‖ ≤ ‖m‖ * ‖s‖) (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (r : ReplayRun (gpc A B K (history M w 1) X) c D x g T L R G)
    (scale : L * (d * γ * (β * h) + h) ≤ G) (hu : u ∈ D) (start : ‖x 0 - u‖ ≤ R) :
    let P := gpc A B K (history M w 1) X
    ∑ t ∈ range T, (P.paid c x t - P.unary c t u) ≤
      R * (G + L * d * γ ^ 2 * (β * h)) * Real.sqrt T := by
  apply r.regret _ scale hu start
  apply gpc_bounds hg hb hd (by positivity) gain bnd feedback
  simpa using history_bound op zero_le_one noise 1

/-- Partial observation. The h+1 blocks see the current natural
observation and h earlier values. See grc_signal for its reconstruction. -/
theorem grc_regret {y : ℕ → Y} {M : Fin (h+1) → E →ₗ[ℝ] Y →ₗ[ℝ] U}
    {c : ℕ → Y × U → ℝ}
    (hg : 0 ≤ γ) (hb : 0 ≤ β) (hd : 0 ≤ d) (hz : 0 ≤ Z)
    (gain : HasGain (fun t => (A t).toAddMonoidHom) T γ)
    (bnd : ∀ t < T, ∀ a, ‖B t a‖ ≤ β * ‖a‖)
    (observe : ∀ t < T, ∀ s, ‖C t s‖ ≤ d * ‖s‖)
    (op : ∀ i m s, ‖M i m s‖ ≤ ‖m‖ * ‖s‖) (signal : ∀ t < T, ‖y t‖ ≤ Z)
    (r : ReplayRun (grc A B C (history M y 0) y) c D x g T L R G)
    (scale : L * (d * γ * (β * ((h+1 : ℝ) * Z)) + (h+1 : ℝ) * Z) ≤ G)
    (hu : u ∈ D) (start : ‖x 0 - u‖ ≤ R) :
    let P := grc A B C (history M y 0) y
    ∑ t ∈ range T, (P.paid c x t - P.unary c t u) ≤
      R * (G + L * d * γ ^ 2 * (β * ((h+1 : ℝ) * Z))) * Real.sqrt T := by
  apply r.regret _ scale hu start
  apply grc_bounds hg hb hd (by positivity) gain bnd observe
  simpa using history_bound op hz signal 0

/-- Lemma 14.3 with the block diagonal observation map. The first
block follows the original plant and each subsequent block copies
its predecessor with one round of delay. -/
theorem stacked_observation (C₀ : S →ₗ[ℝ] Y) (state : ℕ → S) (z : ℕ → ℕ → S)
    (first : ∀ t, z t 0 = state t) (init : ∀ i < h, z 0 (i+1) = 0)
    (shift : ∀ t i, i < h → z (t+1) (i+1) = z t i) (t i : ℕ) (hi : i ≤ h) :
    C₀ (z t i) = delay (fun k => C₀ (state k)) 0 t i := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => simp [first, delay]
    | succ i => simp [init i (by omega), delay]
  | succ t ih =>
    cases i with
    | zero => simp [first, delay]
    | succ i =>
      rw [shift t i (by omega), ih i (by omega)]
      simp [delay]

end LeanOptimization.OnlineControl
