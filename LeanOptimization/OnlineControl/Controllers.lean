module

public import LeanOptimization.OnlineControl.StableRegret
public import LeanOptimization.FirstOrder.Convex

/-!
# Linear replay, convex losses and a tuned control guarantee

Hazan and Singh, *Introduction to Online Control*, Chapters 7 and 15.
`F` is the closed-loop transition, `B` maps a parameter to its
contribution to the next state, and `D` and `V` map current response
and parameter to the argument of the cost. The baseline `a` is fixed
when a policy is replayed. It may include both initial state and noise.

Use a cost oracle that supplies a supporting gradient at the replayed
point. A scalar sample of the loss at the actual state does not suffice.
All rounds start at zero. The gain must hold for the transition sequence.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl

open Finset

/-- An affine response relative to a fixed baseline. -/
structure Model (S E Q : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  F : ℕ → S →ₗ[ℝ] S
  B : ℕ → E →ₗ[ℝ] S
  D : ℕ → S →ₗ[ℝ] Q
  V : ℕ → E →ₗ[ℝ] Q
  a : ℕ → Q

namespace Model
variable {S E Q : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {T : ℕ} {γ b d v L G R : ℝ} {c : ℕ → Q → ℝ}

section Linear
variable [NormedSpace ℝ E] (P : Model S E Q)

/-- The additive map used by the gain estimate. -/
def transition (t : ℕ) : S →+ S := (P.F t).toAddMonoidHom

/-- Injection into the next state. -/
def drive (t : ℕ) (m : E) : S := P.B t m

/-- The state response to one fixed controller. -/
def fixed (m : E) (t : ℕ) : S := replay P.transition P.drive m t

/-- The state response to the actual sequence. -/
def path (x : ℕ → E) (t : ℕ) : S := response P.transition P.drive x t

/-- The argument of the stage cost, including any direct effect of the play. -/
def point (t : ℕ) (m : E) (s : S) : Q := P.a t + P.D t s + P.V t m

/-- True loss at t on the trajectory chosen by x. -/
def paid (c : ℕ → Q → ℝ) (x : ℕ → E) (t : ℕ) : ℝ := c t (P.point t (x t) (P.path x t))

/-- Counterfactual loss for a constant policy. -/
def unary (c : ℕ → Q → ℝ) (t : ℕ) (m : E) : ℝ := c t (P.point t m (P.fixed m t))

theorem fixed_succ (x : E) (t : ℕ) :
    P.fixed x (t+1) = P.F t (P.fixed x t) + P.B t x := by
  simp only [fixed, replay, response]
  rfl

theorem path_succ (x : ℕ → E) (t : ℕ) :
    P.path x (t+1) = P.F t (P.path x t) + P.B t (x t) := by
  simp only [path, response]
  rfl

/-- The replay response is linear in the policy parameter. -/
theorem fixed_mix (x y : E) (r s : ℝ) (t : ℕ) :
    P.fixed (r • x + s • y) t = r • P.fixed x t + s • P.fixed y t := by
  induction t with
  | zero => simp [fixed, replay, response]
  | succ t ih =>
    simp only [fixed_succ, ih, map_add, map_smul, smul_add]
    abel

/-- Lemmas 7.3 and 15.2. The nonzero initial condition contributes the
same affine offset to both trajectories. Only convexity on the reachable
cost domain is needed. -/
theorem convex_unary {K : Set E} {W : Set Q} (t : ℕ) (hK : Convex ℝ K)
    (hc : ConvexOn ℝ W (c t))
    (domain : ∀ m ∈ K, P.point t m (P.fixed m t) ∈ W) :
    ConvexOn ℝ K (P.unary c t) := by
  refine ⟨hK, ?_⟩
  intro x hx y hy r s hr hs h
  have mix : P.point t (r • x + s • y) (P.fixed (r • x + s • y) t) =
      r • P.point t x (P.fixed x t) + s • P.point t y (P.fixed y t) := by
    have a : r • P.a t + s • P.a t = P.a t := by rw [← add_smul, h, one_smul]
    simp only [point, fixed_mix, map_add, map_smul, smul_add]
    nth_rw 1 [← a]
    abel
  unfold unary
  rw [mix]
  exact hc.2 (domain x hx) (domain y hy) hr hs h

/-- Norm assumptions on the three maps and on the response gain. -/
structure Bounds (T : ℕ) (γ b d v : ℝ) : Prop where
  gain : HasGain P.transition T γ
  gain_nn : 0 ≤ γ
  drive_nn : 0 ≤ b
  state_nn : 0 ≤ d
  direct_nn : 0 ≤ v
  drive : ∀ t < T, ∀ m, ‖P.B t m‖ ≤ b * ‖m‖
  state : ∀ t < T, ∀ s, ‖P.D t s‖ ≤ d * ‖s‖
  direct : ∀ t < T, ∀ m, ‖P.V t m‖ ≤ v * ‖m‖

variable {P}

theorem Bounds.diff (h : P.Bounds T γ b d v) (t : ℕ) (ht : t < T) (x y : E) :
    ‖P.drive t x - P.drive t y‖ ≤ b * ‖x - y‖ := by
  simpa only [Model.drive, map_sub] using h.drive t ht (x-y)

/-- Derive the Lipschitz bound in parameter space from the physical cost. -/
theorem Bounds.unary_lip (h : P.Bounds T γ b d v) (hL : 0 ≤ L)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (t : ℕ) (ht : t < T) (x y : E) :
    |P.unary c t x - P.unary c t y| ≤ L * (d * γ * b + v) * ‖x-y‖ := by
  have e : ‖P.fixed x t - P.fixed y t‖ ≤ γ * (b * ‖x-y‖) :=
    replay_le h.gain h.drive_nn h.diff x y ht.le
  unfold unary point
  refine (lip t ht _ _).trans ?_
  rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
  calc
    _ ≤ L * (d * (γ * (b * ‖x-y‖)) + v * ‖x-y‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((h.state t ht _).trans (mul_le_mul_of_nonneg_left e h.state_nn))
          (h.direct t ht _))) hL
    _ = _ := by ring

/-- Sensitivity to a change of state with the parameter held fixed. -/
theorem Bounds.state_lip (h : P.Bounds T γ b d v) (hL : 0 ≤ L)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (x : ℕ → E) (t : ℕ) (ht : t < T) :
    |P.paid c x t - P.unary c t (x t)| ≤
      L * d * ‖P.path x t - P.fixed (x t) t‖ := by
  unfold paid unary point
  refine (lip t ht _ _).trans ?_
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.state t ht _) hL
end Linear

section Projected
variable [InnerProductSpace ℝ E] {P : Model S E Q}
  {K : Set E} {x g : ℕ → E} {u : E} {η : ℝ}

/-- A global supporting functional for a Lipschitz replay loss is bounded.
This argument tests the support in the direction of the gradient. -/
theorem Bounds.gradient (h : P.Bounds T γ b d v) (hL : 0 ≤ L)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (t : ℕ) (ht : t < T) (m g : E)
    (support : ∀ y, P.unary c t m + inner ℝ g (y - m) ≤ P.unary c t y) :
    ‖g‖ ≤ L * (d * γ * b + v) := by
  rcases (norm_nonneg g).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hL (add_nonneg
      (mul_nonneg (mul_nonneg h.state_nn h.gain_nn) h.drive_nn) h.direct_nn)
  apply le_of_mul_le_mul_right _ hp
  have a := support (g + m)
  have z := (le_abs_self _).trans (h.unary_lip hL lip t ht (g + m) m)
  rw [add_sub_cancel_right, real_inner_self_eq_norm_mul_norm] at a
  rw [add_sub_cancel_right] at z
  linarith only [a,z]

/-- Lemmas 7.4 and 15.3 before setting the learning rate. The norm of
the feedback K in GPC is accounted for inside d. -/
theorem Bounds.gap (h : P.Bounds T γ b d v) (hL : 0 ≤ L)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (run : IsProjectedRun K T (fun _ => η) x g) (hK : Convex ℝ K)
    (hη : 0 < η) (hG : 0 ≤ G) (grad : ∀ t < T, ‖g t‖ ≤ G) (t : ℕ) (ht : t < T) :
    |P.unary c t (x t) - P.paid c x t| ≤ L * d * γ ^ 2 * b * (η * G) := by
  have e := tracking_le h.gain h.gain_nn h.drive_nn h.diff (mul_nonneg hη.le hG)
    (fun _ hi => projected_move run hK hη grad (Nat.lt_trans (Nat.lt_succ_self _) hi)) ht
  rw [abs_sub_comm]
  refine (h.state_lip hL lip x t ht).trans ?_
  exact (mul_le_mul_of_nonneg_left e (mul_nonneg hL h.state_nn)).trans (by apply le_of_eq; ring)

/-- The cancellation that gives the square-root dependence. -/
private theorem tune (H : ℝ) (hR : 0 < R) (hG : 0 < G) (hT : 0 < T) :
    let s := R / (G * Real.sqrt T)
    R^2 / (2*s) + T * (s / 2 * G^2) + T * (H * (s * G)) =
      R * (G + H) * Real.sqrt T := by
  have hs : 0 < Real.sqrt T := by positivity
  dsimp
  have ht : (T : ℝ) = Real.sqrt T ^ 2 := (Real.sq_sqrt (by positivity)).symm
  conv_lhs =>
    arg 1
    arg 2
    lhs
    rw [ht]
  conv_lhs =>
    arg 2
    lhs
    rw [ht]
  field_simp
  ring

/-- The common regret statement of Chapters 7 and 15. Here G bounds
the gradients in parameter space and R bounds just the starting distance.
No maximum or minimum needs to be attained. -/
theorem Bounds.regret (h : P.Bounds T γ b d v) (hL : 0 ≤ L)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (hR : 0 < R) (hG : 0 < G) (hT : 0 < T)
    (run : IsProjectedRun K T (fun _ => R / (G * Real.sqrt T)) x g)
    (hK : Convex ℝ K) (hu : u ∈ K) (start : ‖x 0 - u‖ ≤ R)
    (grad : ∀ t < T, ‖g t‖ ≤ G)
    (support : ∀ t < T, P.unary c t (x t) + inner ℝ (g t) (u - x t) ≤ P.unary c t u) :
    (∑ t ∈ range T, (P.paid c x t - P.unary c t u)) ≤
      R * (G + L * d * γ ^ 2 * b) * Real.sqrt T := by
  let s := R / (G * Real.sqrt T)
  have hs : 0 < s := by unfold s; positivity
  have hreg := projected_control_regret (c := fun t m z => c t (P.point t m z))
    h.gain h.gain_nn h.drive_nn h.diff (mul_nonneg hL h.state_nn)
    (fun t ht => (le_abs_self _).trans (h.state_lip hL lip x t ht))
    run hK hs hu hG.le grad support
  refine hreg.trans ?_
  rw [← tune (L * d * γ ^ 2 * b) hR hG hT]
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) start 2)
      (mul_nonneg (by norm_num) hs.le)) le_rfl) le_rfl

end Projected

end Model
end LeanOptimization.OnlineControl
