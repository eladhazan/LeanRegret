module

public import LeanOptimization.OnlineControl.Controllers

/-!
# Disturbance action and disturbance response policies

The same linear map H t evaluates a finite list of blocks on the information
available before the action. For GPC use the past disturbances. For GRC use
the current and past observations under zero input. The functions below
spell out the feedback and observation maps, the baseline, and the induced
costs. All estimates are deterministic, for each disturbance history.

In Algorithm 4 the baseline feedback is fixed across comparators. In
Algorithm 9 the initial uncontrolled observation is available at round zero.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl

open Finset
variable {S U E Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {T h : ℕ} {γ β d Z : ℝ}

section Windows

/-- The discrete delay avoids evaluating a future signal at negative indices.
Use offset 1 for disturbances and 0 for natural outputs. -/
def delay {X : Type*} [Zero X] (z : ℕ → X) (offset t i : ℕ) : X :=
  if i + offset ≤ t then z (t - (i + offset)) else 0

/-- Policy evaluation is linear in the block parameters. -/
noncomputable def history (M : Fin h → E →ₗ[ℝ] Y →ₗ[ℝ] U)
    (z : ℕ → Y) (offset t : ℕ) : E →ₗ[ℝ] U where
  toFun m := ∑ i, M i m (delay z offset t i)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

/-- Bounding each block by the norm of the entire parameter gives a
simple h Z bound. No inverse stability margin is implicit here. -/
theorem history_bound {M : Fin h → E →ₗ[ℝ] Y →ₗ[ℝ] U} {z : ℕ → Y}
    (op : ∀ i m y, ‖M i m y‖ ≤ ‖m‖ * ‖y‖)
    (hZ : 0 ≤ Z) (hz : ∀ i < T, ‖z i‖ ≤ Z)
    (offset t : ℕ) (ht : t < T) (m : E) :
    ‖history M z offset t m‖ ≤ (h * Z) * ‖m‖ := by
  change ‖∑ i, M i m (delay z offset t i)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin h, ‖m‖ * Z := by
      apply sum_le_sum
      intro i _
      refine (op i m _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg m))
      unfold delay
      split
      · exact hz _ (lt_of_le_of_lt (Nat.sub_le _ _) ht)
      · rwa [norm_zero]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Agreement on the information available by round t is sufficient. -/
theorem history_causal {M : Fin h → E →ₗ[ℝ] Y →ₗ[ℝ] U} {z z' : ℕ → Y}
    {offset t : ℕ} (agree : ∀ i, i + offset ≤ t → z i = z' i) :
    history M z offset t = history M z' offset t := by
  apply LinearMap.ext
  intro m
  change (∑ i, M i m (delay z offset t i)) = ∑ i, M i m (delay z' offset t i)
  apply sum_congr rfl
  intro i _
  unfold delay
  split
  · rw [agree _ (by omega)]
  · rfl

end Windows

variable (A : ℕ → S →ₗ[ℝ] S) (B : ℕ → U →ₗ[ℝ] S)
  (K : ℕ → S →ₗ[ℝ] U) (C : ℕ → S →ₗ[ℝ] Y) (H : ℕ → E →ₗ[ℝ] U)

/-- Algorithm 4 with baseline X, the state driven by K alone. -/
noncomputable def gpc (X : ℕ → S) : Model S E (S × U) where
  F t := A t + (B t).comp (K t)
  B t := (B t).comp (H t)
  D t := LinearMap.prod LinearMap.id (K t)
  V t := LinearMap.prod 0 (H t)
  a t := (X t, K t (X t))

/-- Algorithm 9 with the pre-action signal Y₀, the output under zero input. -/
noncomputable def grc (Y₀ : ℕ → Y) : Model S E (Y × U) where
  F := A
  B t := (B t).comp (H t)
  D t := LinearMap.prod (C t) 0
  V t := LinearMap.prod 0 (H t)
  a t := (Y₀ t, 0)

/-- The model generates the state of the original plant with feedback K,
including the response to the changing controller. -/
theorem gpc_trajectory (X w : ℕ → S) (x : ℕ → E)
    (base : ∀ t < T, X (t+1) = A t (X t) + B t (K t (X t)) + w t)
    (t : ℕ) (ht : t < T) :
    let P := gpc A B K H X
    let state := fun n => X n + P.path x n
    state (t+1) = A t (state t) + B t (K t (state t) + H t (x t)) + w t := by
  dsimp only
  rw [base t ht, Model.path_succ]
  simp only [gpc, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  abel

theorem gpc_point (X : ℕ → S) (t : ℕ) (m : E) (r : S) :
    (gpc A B K H X).point t m r = (X t + r, K t (X t + r) + H t m) := by
  ext <;> simp [Model.point, gpc, map_add]

/-- The natural observation can be recovered before the next action,
with the most recent past input entering without an extra power of A. -/
theorem grc_signal (actual baseline : ℕ → S) (noise : ℕ → Y)
    (w : ℕ → S) (x : ℕ → E) (init : actual 0 = baseline 0)
    (ha : ∀ t < T, actual (t+1) = A t (actual t) + B t (H t (x t)) + w t)
    (hz : ∀ t < T, baseline (t+1) = A t (baseline t) + w t)
    (t : ℕ) (ht : t ≤ T) :
    C t (actual t) + noise t -
      C t ((grc A B C H (fun n => C n (baseline n) + noise n)).path x t) =
      C t (baseline t) + noise t := by
  exact remove_inputs (F := fun n => (A n).toAddMonoidHom) (b := fun n m => B n (H n m))
    (x := x) (fun n => (C n).toAddMonoidHom) noise actual baseline w init ha hz ht

theorem grc_point (Y₀ : ℕ → Y) (t : ℕ) (m : E) (r : S) :
    (grc A B C H Y₀).point t m r = (Y₀ t + C t r, H t m) := by
  ext <;> simp [Model.point, grc]

variable {A B C K H}

theorem gpc_bounds {X : ℕ → S} (hg : 0 ≤ γ) (hb : 0 ≤ β) (hd : 1 ≤ d) (hz : 0 ≤ Z)
    (gain : HasGain (fun t => (A t + (B t).comp (K t)).toAddMonoidHom) T γ)
    (bnd : ∀ t < T, ∀ v, ‖B t v‖ ≤ β * ‖v‖)
    (feedback : ∀ t < T, ∀ r, ‖K t r‖ ≤ d * ‖r‖)
    (feature : ∀ t < T, ∀ m, ‖H t m‖ ≤ Z * ‖m‖) :
    (gpc A B K H X).Bounds T γ (β * Z) d Z := by
  refine ⟨gain, hg, mul_nonneg hb hz, zero_le_one.trans hd, hz, ?_, ?_, ?_⟩
  · intro t ht m
    rw [mul_assoc]
    exact (bnd t ht _).trans (mul_le_mul_of_nonneg_left (feature t ht m) hb)
  · intro t ht s
    change ‖(s,K t s)‖ ≤ _
    rw [Prod.norm_mk]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) hd) (feedback t ht s)
  · intro t ht m
    change ‖((0 : S),H t m)‖ ≤ _
    simpa [Prod.norm_mk] using feature t ht m

theorem grc_bounds {Y₀ : ℕ → Y} (hg : 0 ≤ γ) (hb : 0 ≤ β) (hd : 0 ≤ d) (hz : 0 ≤ Z)
    (gain : HasGain (fun t => (A t).toAddMonoidHom) T γ)
    (bnd : ∀ t < T, ∀ v, ‖B t v‖ ≤ β * ‖v‖)
    (observe : ∀ t < T, ∀ r, ‖C t r‖ ≤ d * ‖r‖)
    (feature : ∀ t < T, ∀ m, ‖H t m‖ ≤ Z * ‖m‖) :
    (grc A B C H Y₀).Bounds T γ (β * Z) d Z := by
  refine ⟨gain, hg, mul_nonneg hb hz, hd, hz, ?_, ?_, ?_⟩
  · intro t ht m
    rw [mul_assoc]
    exact (bnd t ht _).trans (mul_le_mul_of_nonneg_left (feature t ht m) hb)
  · intro t ht s
    change ‖(C t s,(0 : U))‖ ≤ _
    simpa [Prod.norm_mk] using observe t ht s
  · intro t ht m
    change ‖((0 : Y),H t m)‖ ≤ _
    simpa [Prod.norm_mk] using feature t ht m

end LeanOptimization.OnlineControl
