module

public import LeanOptimization.OnlineControl.Policies

/-!
# Algorithm 1: replaying a fixed policy

Time starts at zero. The dynamics may be nonlinear, but the disturbance
enters additively. At round t we can reconstruct the comparator's cost
from the revealed cost function and the disturbances strictly before t.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Introduction

noncomputable section

variable {S U E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h T t : ℕ} (f : S → U → S) (M : Fin h → E →ₗ[ℝ] S →ₗ[ℝ] U)

/-- Each lag contributes zero until its first disturbance is observed. -/
theorem control (w : ℕ → S) (m : E) (t : ℕ) :
    history M w 1 t m = ∑ i : Fin h, if i.val < t then M i m (w (t - (i.val+1))) else 0 := by
  change (∑ i, M i m (delay w 1 t i)) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold delay
  split <;> simp_all only [Nat.lt_iff_add_one_le, ite_true, ite_false, map_zero]

theorem first_control (w : ℕ → S) (m : E) : history M w 1 0 m = 0 := by
  simp [control]

/-- The state of the comparator, with a single parameter for its entire trajectory. -/
def state (s : S) (w : ℕ → S) (m : E) : ℕ → S
  | 0 => s
  | i+1 => f (state s w m i) (history M w 1 i m) + w i

def loss (s : S) (w : ℕ → S) (c : S × U → ℝ) (t : ℕ) (m : E) :=
  c (state f M s w m t, history M w 1 t m)

theorem causal (s : S) {w z : ℕ → S} (past : ∀ i < t, w i = z i)
    (c : S × U → ℝ) : loss f M s w c t = loss f M s z c t := by
  funext m
  have same (i : ℕ) (hi : i ≤ t) : state f M s w m i = state f M s z m i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [state, state, ih (by omega), past i hi,
        history_causal (M := M) (z := w) (z' := z) (offset := 1) (t := i)
          (fun j hj => past j (by omega))]
  unfold loss
  rw [same t le_rfl, history_causal (M := M) (z := w) (z' := z) (offset := 1) (t := t) past]

def residual (x : ℕ → S) (u : ℕ → U) (i : ℕ) := x (i+1) - f (x i) (u i)

variable {f M} {x y w : ℕ → S} {u v : ℕ → U}

omit [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem recover (dyn : x (t+1) = f (x t) (u t) + w t) :
    residual f x u t = w t := by
  rw [residual, dyn, add_sub_cancel_left]

/-- Replay itself is a trajectory of the controller using its own observations. -/
theorem trajectory (f : S → U → S) (M : Fin h → E →ₗ[ℝ] S →ₗ[ℝ] U)
    (s : S) (w : ℕ → S) (m : E) :
    let x := state f M s w m
    let u := fun i => history M w 1 i m
    x 0 = s ∧ ∀ i, x (i+1) = f (x i) (u i) + w i ∧
      u i = history M (residual f x u) 1 i m := by
  intro x u
  have dyn (i : ℕ) : x (i+1) = f (x i) (u i) + w i := rfl
  have exact_noise : residual f x u = w := funext fun i => recover (dyn i)
  exact ⟨rfl, fun i => ⟨dyn i, by rw [exact_noise]⟩⟩

/-- The comparison uses the policy's own states, actions and residuals.
The actual run may have used arbitrary controls, including changing parameters. -/
theorem counterfactual (m : E) (c : S × U → ℝ)
    (init : x 0 = y 0)
    (actual : ∀ i < T, x (i+1) = f (x i) (u i) + w i)
    (other : ∀ i < T, y (i+1) = f (y i) (v i) + w i)
    (fixed : ∀ i < T, v i = history M (residual f y v) 1 i m)
    (ht : t < T) :
    loss f M (x 0) (residual f x u) c t m = c (y t, v t) := by
  have agree (i : ℕ) (hi : i < t) : residual f x u i = residual f y v i :=
    (recover (actual i (hi.trans ht))).trans (recover (other i (hi.trans ht))).symm
  rw [init, causal f M _ agree c]
  have same (i : ℕ) (hi : i ≤ t) : state f M (y 0) (residual f y v) m i = y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < T := lt_trans hi ht
      rw [state, ih (by omega), ← fixed i hi', recover (other i hi'), ← other i hi']
  rw [loss, same t le_rfl, ← fixed t ht]

end
end LeanOptimization.OnlineControl.Introduction
