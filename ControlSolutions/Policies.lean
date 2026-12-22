module

public import LeanControl.ShortBounds
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Exercises 7.1, 7.2, 7.4, 7.5. Convexity, smoothness, replay, and feedback. -/

@[expose] public section
namespace ControlSolutions.Policies

open LeanOptimization LeanOptimization.OnlineControl GPC
noncomputable section
variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem affine (A : S →ₗ[ℝ] U) (c : U) {l : U → ℝ} (h : ConvexOn ℝ Set.univ l) :
    ConvexOn ℝ Set.univ (fun x => l (A x + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have e : A (a • x + b • y) + c = a • (A x + c) + b • (A y + c) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm (a • A x),
      ← add_smul, hab, one_smul]
  dsimp only
  rw [e]
  exact h.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Use the dual norm of the derivative, equal to gradient norm in Euclidean space. -/
theorem smooth (A : S →L[ℝ] U) {β : ℝ} (hb : 0 ≤ β) {l : U → ℝ}
    {g : U → U →L[ℝ] ℝ} (hg : ∀ x, HasFDerivAt l (g x) x)
    (lip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x-y‖) :
    (∀ x, HasFDerivAt (l ∘ A) ((g (A x)).comp A) x) ∧
    ∀ x y, ‖(g (A x)).comp A - (g (A y)).comp A‖ ≤ β * ‖A‖^2 * ‖x-y‖ := by
  refine ⟨fun x => (hg (A x)).comp x A.hasFDerivAt, fun x y => ?_⟩
  rw [← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h := lip (A x) (A y)
  rw [← map_sub] at h
  exact (mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) hb)) (norm_nonneg A)).trans_eq
    (by ring)

theorem collapse :
    StrongConvexOn Set.univ 1 (fun x : ℝ => x^2 / 2) ∧
    ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ
      (fun x : ℝ => ((0 : ℝ →ₗ[ℝ] ℝ) x)^2 / 2) := by
  constructor
  · rw [strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ)) using 1
    funext x
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  · intro μ h h'
    have hs := h'.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num at hs
    linarith

section Nonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (f : ℕ → S → U → S) (base : ℕ → S → U) (H : ℕ → E → U)
  (w : ℕ → S) (initial : S)

/-- Replay a single parameter on the recovered disturbances. H t m is the
correction from the observed disturbance window. -/
def replay (m : E) : ℕ → S
  | 0 => initial
  | t+1 => let x := replay m t
           f t x (base t x + H t m) + w t

def loss (c : ℕ → S → U → ℝ) (t : ℕ) (m : E) :=
  let x := replay f base H w initial m t
  c t x (base t x + H t m)

def update (c : ℕ → S → U → ℝ) (project : E → E)
    (grad : (E → ℝ) → E → E) (η : ℝ) (t : ℕ) (m : E) :=
  project (m - η • grad (loss f base H w initial c t) m)

omit [NormedSpace ℝ S] [NormedSpace ℝ U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- With a fixed parameter, nonlinear replay on the observed residuals
recovers the realized loss, without any linearity assumption on the plant. -/
theorem exact_replay (c : ℕ → S → U → ℝ)
    (x : ℕ → S) (u : ℕ → U) (m : E) (act : ∀ t, u t = base t (x t) + H t m) (t : ℕ) :
    loss f base H (fun i => x (i+1) - f i (x i) (u i)) (x 0) c t m = c t (x t) (u t) := by
  have state (n : ℕ) :
      replay f base H (fun i => x (i+1) - f i (x i) (u i)) (x 0) m n = x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [replay]; rw [ih, ← act]; abel
  unfold loss
  dsimp only
  rw [state, act t]

end Nonlinear

section Feedback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℕ} (p : Plant S U E h)

/-- The new input is the correction alone. -/
def reduced : Plant S U E h :=
  { p with A := fun t => p.A t + (p.B t).comp (p.K t)
           K := fun _ => 0
           c := fun t z => p.c t (z.1, p.K t z.1 + z.2) }

theorem same (m : ℕ → E) (t : ℕ) : (reduced p).state m t = p.state m t := by
  induction t with
  | zero => rw [Plant.start, Plant.start]; rfl
  | succ t ih =>
    rw [Plant.step, Plant.step, Plant.action, Plant.action, ih]
    simp only [reduced, Plant.H, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, zero_add, map_add, add_assoc]

/-- Equality holds even when parameters change at each round. -/
theorem same_cost (m : ℕ → E) (t : ℕ) : (reduced p).cost m t = p.cost m t := by
  rw [Plant.cost, Plant.cost, Plant.action, Plant.action, same]
  simp only [reduced, Plant.H, LinearMap.zero_apply, zero_add]

theorem same_regret (m : ℕ → E) (C : Set E) (T : ℕ) :
    (∑ t ∈ Finset.range T, (reduced p).cost m t) -
        (⨅ q : C, ∑ t ∈ Finset.range T, (reduced p).loss t q) =
    (∑ t ∈ Finset.range T, p.cost m t) -
        (⨅ q : C, ∑ t ∈ Finset.range T, p.loss t q) := by
  simp only [Plant.loss, same_cost]

theorem transformed_conditions {T : ℕ} {L b γ : ℝ} (a : p.Conditions T L b γ) :
    (reduced p).Conditions T (L * (1+b)) b γ := by
  have hb := a.bound
  have hL := a.cost_pos
  have hb' : 0 ≤ b := by linarith
  refine ⟨a.horizon, a.memory, by positivity, hb, a.gain_nn, ?_, a.input,
      ?_, a.blocks, a.noise, ?_, ?_⟩
  · simpa only [reduced, LinearMap.comp_zero, add_zero] using a.gain
  · intro t ht x
    simp only [reduced, LinearMap.zero_apply, norm_zero]
    positivity
  · intro t ht x y
    rw [mul_assoc]
    refine (a.lip t ht (x.1, p.K t x.1 + x.2) (y.1, p.K t y.1 + y.2)).trans
       (mul_le_mul_of_nonneg_left ?_ hL.le)
    have hx : ‖x.1-y.1‖ ≤ ‖x-y‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hy : ‖x.2-y.2‖ ≤ ‖x-y‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    refine max_le (hx.trans (by nlinarith [norm_nonneg (x-y)])) ?_
    rw [add_sub_add_comm, ← map_sub]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add ((a.feedback t ht _).trans
      (mul_le_mul_of_nonneg_left hx hb')) hy).trans_eq (by ring)
  · intro t ht
    let J : S × U →ₗ[ℝ] S × U :=
      { toFun := fun z => (z.1, p.K t z.1 + z.2)
        map_add' := by intros; simp; abel
        map_smul' := by intros; simp [smul_add] }
    simpa only [add_zero] using! affine J 0 (a.convex t ht)

/-- Transport the zero-feedback guarantee, with a step tuned to the transformed
cost Lipschitz bound. This proves the square-root rate for fixed system bounds. -/
theorem reduction_bound {T : ℕ} {L b γ D : ℝ} {C : Set E} {m g : ℕ → E}
    (a : p.Conditions T L b γ) (run : (reduced p).Run T (L*(1+b)) b γ D C m g)
    (cv : Convex ℝ C) (hd : 0 < D) (diam : ∀ x ∈ C, ∀ y ∈ C, ‖x-y‖ ≤ D) :
    (∑ t ∈ Finset.range T, p.cost m t) - (⨅ q : C, ∑ t ∈ Finset.range T, p.loss t q) ≤
      (1 + γ) * Plant.G h (L*(1+b)) b γ * D * Real.sqrt T := by
  rw [← same_regret p]
  exact run.regret (transformed_conditions p a) cv hd diam

/-- The printed step size also works for the reduced learner. Transfer its
subgradients back exactly, so there is no change of step size. -/
theorem printed_bound {T : ℕ} {L b γ D G : ℝ} {C : Set E} {m g : ℕ → E}
    (a : p.Conditions T L b γ) (hg : 1 ≤ γ) (hd : 0 < D)
    (cv : Convex ℝ C) (diam : ∀ x ∈ C, ∀ y ∈ C, ‖x-y‖ ≤ D)
    (scale : G = 2 * L * γ * b^2 * h)
    (updates : IsProjectedRun C T (fun _ => D / (G * Real.sqrt T)) m g)
    (support : ∀ t < T, ∀ y, (reduced p).loss t (m t) +
      inner ℝ (g t) (y - m t) ≤ (reduced p).loss t y) :
    (∑ t ∈ Finset.range T, (reduced p).cost m t) -
        (⨅ q : C, ∑ t ∈ Finset.range T, (reduced p).loss t q) ≤
      2 * γ * G * D * Real.sqrt T := by
  rw [same_regret]
  have supp : ∀ t < T, ∀ y, p.loss t (m t) + inner ℝ (g t) (y - m t) ≤ p.loss t y := by
    simpa only [Plant.loss, same_cost] using support
  exact (ShortBounds.gpc_bound a hg hd cv diam scale updates supp).2

end Feedback
end
end ControlSolutions.Policies
