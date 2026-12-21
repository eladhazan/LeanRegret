module

public import LeanOptimization.OnlineControl.Guarantees
public import LeanOptimization.OnlineControl.ChapterSix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The Gradient Perturbation Controller

Theorem 7.2 and Lemmas 7.3–7.4 of *Introduction to Online Control*.
All times here begin at zero. The controller and each comparator start
from the same state, and each runs on its own trajectory. The disturbance
sequence and costs can be any realized sequence obeying the bounds.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.GPC
open Finset
noncomputable section

variable {E S U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {T h : ℕ} {L b γ D : ℝ}

/-- Separate the point on the graph from the strict epigraph. This
provides a global subgradient without assuming a differentiable loss. -/
theorem support_exists [CompleteSpace E] {f : E → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hf : Continuous f) (x : E) :
    ∃ g : E, ∀ y, f x + inner ℝ g (y - x) ≤ f y := by
  have hE : Convex ℝ {p : E × ℝ | f p.1 < p.2} := by
    simpa only [Set.mem_univ, true_and] using hc.convex_strict_epigraph
  have ho : IsOpen {p : E × ℝ | f p.1 < p.2} :=
    isOpen_lt (hf.comp continuous_fst) continuous_snd
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open hE ho
    (show (x, f x) ∉ {p : E × ℝ | f p.1 < p.2} from lt_irrefl (f x))
  let a := l (0,1)
  let q := l.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have split (y : E) (r : ℝ) : l (y,r) = q y + r * a := by
    have eq : (y,r) = ((y,0) : E × ℝ) + r • ((0,1) : E × ℝ) := by ext <;> simp
    rw [eq, map_add, map_smul]
    rfl
  have ha : 0 < a := by
    have z := hl (x, f x + 1) (show f x < f x + 1 by linarith)
    rw [split, split] at z
    linarith
  refine ⟨(-a⁻¹) • (InnerProductSpace.toDual ℝ E).symm q, fun y => ?_⟩
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, map_sub]
  by_contra! h
  have z := hl (y, f x + -a⁻¹ * (q y - q x)) h
  rw [split, split] at z
  have eq : q y + (f x + -a⁻¹ * (q y - q x)) * a = q x + f x * a := by
    field_simp
    ring
  exact (ne_of_lt z) eq.symm

section Frobenius
variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype I]

/-- The Euclidean stack of all rows in all h policy matrices. -/
abbrev Parameters (h : ℕ) (I X : Type*) := PiLp 2 (fun _ : Fin h => PiLp 2 (fun _ : I => X))

/-- Apply the i-th block to a state by taking inner products with its rows. -/
def block (i : Fin h) : Parameters h I X →ₗ[ℝ] X →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun m :=
    { toFun := fun s => WithLp.toLp 2 (fun j => inner ℝ (m i j) s)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro j
        exact inner_add_right _ _ _
      map_smul' := by
        intro r x
        apply PiLp.ext
        intro j
        exact real_inner_smul_right _ _ _ }
  map_add' := by
    intro m n
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro j
    exact inner_add_left _ _ _
  map_smul' := by
    intro r m
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro j
    exact real_inner_smul_left _ _ _

theorem block_bound (i : Fin h) (m : Parameters h I X) (s : X) :
    ‖block i m s‖ ≤ ‖m‖ * ‖s‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le m i) (norm_nonneg s))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ (m i), Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (m i j) s) 2

/-- The diameter bound in the linear-controller comparison does not depend
on the memory. Bound the norm of each row by the block operator norm. -/
theorem parameter_radius {m : Parameters h I X} {r : ℝ}
    (mass : ∃ ρ : Fin h → ℝ, (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i ≤ r ∧
      ∀ i s, ‖block i m s‖ ≤ ρ i * ‖s‖) :
    ‖m‖ ≤ Real.sqrt (Fintype.card I) * r := by
  obtain ⟨ρ,nn,cap,bound⟩ := mass
  have hsum := sum_nonneg (s := univ) (fun i _ => nn i)
  have hr := hsum.trans cap
  have row (i : Fin h) (j : I) : ‖m i j‖ ≤ ρ i := by
    rcases (norm_nonneg (m i j)).eq_or_lt with he | hp
    · exact he.symm.le.trans (nn i)
    apply le_of_mul_le_mul_right _ hp
    have z := (PiLp.norm_apply_le (block i m (m i j)) j).trans (bound i (m i j))
    change ‖inner ℝ (m i j) (m i j)‖ ≤ _ at z
    rwa [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i, (Fintype.card I : ℝ) * (ρ i)^2 := by
      apply sum_le_sum
      intro i _
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum (s := univ) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (row i j) 2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_sq_le_sq_sum_of_nonneg (fun i _ => nn i)).trans
          (pow_le_pow_left₀ hsum cap 2)) (by positivity)

end Frobenius

/-- The plant, realized external data, and block coordinates. In Euclidean
spaces one may take `M := block` and use `block_bound` below. -/
structure Plant (S U E : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℕ) where
  A : ℕ → S →ₗ[ℝ] S
  B : ℕ → U →ₗ[ℝ] S
  K : ℕ → S →ₗ[ℝ] U
  M : Fin h → E →ₗ[ℝ] S →ₗ[ℝ] U
  w : ℕ → S
  c : ℕ → S × U → ℝ
  initial : S

namespace Plant

variable (p : Plant S U E h)
def baseline : ℕ → S
  | 0 => p.initial
  | t+1 => p.A t (baseline t) + p.B t (p.K t (baseline t)) + p.w t

def H := history p.M p.w 1
def model := gpc p.A p.B p.K p.H p.baseline
def state (x : ℕ → E) (t : ℕ) := p.baseline t + p.model.path x t
def action (x : ℕ → E) (t : ℕ) := p.K t (p.state x t) + p.H t (x t)
def cost (x : ℕ → E) (t : ℕ) := p.c t (p.state x t, p.action x t)
def loss (t : ℕ) (m : E) := p.cost (fun _ => m) t

theorem start (x : ℕ → E) : p.state x 0 = p.initial := by
  change p.baseline 0 + 0 = _
  rw [baseline, add_zero]

theorem step (x : ℕ → E) (t : ℕ) :
    p.state x (t+1) = p.A t (p.state x t) + p.B t (p.action x t) + p.w t :=
  gpc_trajectory p.A p.B p.K p.H p.baseline p.w x
    (fun n _ => by rw [baseline]) t (Nat.lt_succ_self t)

theorem residual (x : ℕ → E) (t : ℕ) :
    p.state x (t+1) - p.A t (p.state x t) - p.B t (p.action x t) = p.w t := by
  rw [p.step]
  abel

theorem paid_eq : p.model.paid p.c = p.cost := by
  funext x t
  unfold Model.paid model
  rw [gpc_point]
  rfl

theorem unary_eq : p.model.unary p.c = p.loss := by
  funext t m
  exact congrFun (congrFun p.paid_eq (fun _ => m)) t

/-- The coefficient for a single lag maps *one* policy matrix to the
corresponding state contribution. Each update uses the previous map at
this same lag and one delayed disturbance, with no sum over other lags. -/
def coefficient (i : Fin h) : ℕ → (S →ₗ[ℝ] U) →ₗ[ℝ] S
  | 0 => 0
  | t+1 =>
    { toFun := fun W =>
        (p.A t + (p.B t).comp (p.K t)) (coefficient i t W) +
        p.B t (W (delay p.w 1 t i))
      map_add' := by intros; simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }

theorem coefficient_succ (i : Fin h) (t : ℕ) (W : S →ₗ[ℝ] U) :
    p.coefficient i (t+1) W =
      (p.A t + (p.B t).comp (p.K t)) (p.coefficient i t W) + p.B t (W (delay p.w 1 t i)) := by
  rw [coefficient]
  rfl

/-- There are h independently updated maps of fixed dimension. Their
sum and the common baseline give the entire affine state in (7.2). -/
theorem affine_state (m : E) (t : ℕ) :
    p.state (fun _ => m) t = p.baseline t + ∑ i, p.coefficient i t (p.M i m) := by
  induction t with
  | zero => simp [start, baseline, coefficient]
  | succ t ih =>
    rw [p.step, action, ih, baseline]
    have hu : p.H t m = ∑ i, p.M i m (delay p.w 1 t i) := rfl
    rw [hu]
    simp only [coefficient_succ, LinearMap.add_apply, LinearMap.comp_apply, sum_add_distrib,
      map_add, map_sum]
    abel

/-- The data assumptions of Theorem 7.2. Only the condition on the block
coordinates depends on the representation of the parameter space. -/
structure Conditions (T : ℕ) (L b γ : ℝ) : Prop where
  horizon : 0 < T
  memory : 0 < h
  cost_pos : 0 < L
  bound : 1 ≤ b
  gain_nn : 0 ≤ γ
  gain : HasGain (fun t => (p.A t + (p.B t).comp (p.K t)).toAddMonoidHom) T γ
  input : ∀ t < T, ∀ v, ‖p.B t v‖ ≤ b * ‖v‖
  feedback : ∀ t < T, ∀ z, ‖p.K t z‖ ≤ b * ‖z‖
  blocks : ∀ i m z, ‖p.M i m z‖ ≤ ‖m‖ * ‖z‖
  noise : ∀ t < T, ‖p.w t‖ ≤ 1
  lip : ∀ t < T, ∀ a z, |p.c t a - p.c t z| ≤ L * ‖a - z‖
  convex : ∀ t < T, ConvexOn ℝ Set.univ (p.c t)

variable {p} {C : Set E} {x g : ℕ → E}

def G (h : ℕ) (L b γ : ℝ) := L * h * (1 + γ * b^2)

theorem Conditions.pos (a : p.Conditions T L b γ) : 0 < G h L b γ := by
  have := a.cost_pos
  have := a.memory
  have := a.gain_nn
  unfold G
  positivity

theorem Conditions.bounds (a : p.Conditions T L b γ) :
    p.model.Bounds T γ (b * h) b h := by
  apply gpc_bounds a.gain_nn (zero_le_one.trans a.bound) a.bound
    (by positivity) a.gain a.input a.feedback
  simpa only [mul_one, H] using history_bound a.blocks zero_le_one a.noise 1

/-- Lemma 7.3. Convexity is global, as needed to control all subgradients. -/
theorem Conditions.convex_loss (a : p.Conditions T L b γ) (t : ℕ) (ht : t < T) :
    ConvexOn ℝ Set.univ (p.loss t) := by
  rw [← p.unary_eq]
  exact p.model.convex_unary _ (convex_univ) (a.convex t ht) (fun _ _ => Set.mem_univ _)

/-- First assertion of Lemma 7.4, with the book's constant. -/
theorem Conditions.lip_loss (a : p.Conditions T L b γ) (t : ℕ) (ht : t < T) (m n : E) :
    |p.loss t m - p.loss t n| ≤ G h L b γ * ‖m - n‖ := by
  rw [← p.unary_eq]
  refine (a.bounds.unary_lip a.cost_pos.le a.lip t ht m n).trans_eq ?_
  unfold G
  ring

/-- Algorithm 4. The only choices are the initial feasible parameter,
a subgradient at each current parameter, and the Euclidean projection. -/
structure Run (p : Plant S U E h) (T : ℕ) (L b γ D : ℝ) (C : Set E)
    (x g : ℕ → E) : Prop where
  update : IsProjectedRun C T (fun _ => D / (G h L b γ * Real.sqrt T)) x g
  support : ∀ t < T, ∀ y, p.loss t (x t) + inner ℝ (g t) (y - x t) ≤ p.loss t y

theorem Conditions.exists_run [CompleteSpace E] (a : p.Conditions T L b γ)
    {m : E} (hm : m ∈ C) (cl : IsClosed C) (cv : Convex ℝ C) (D : ℝ) :
    ∃ x g, x 0 = m ∧ p.Run T L b γ D C x g := by
  have ex (t : ℕ) (z : E) :
      ∃ v : E, t < T → ∀ y, p.loss t z + inner ℝ v (y - z) ≤ p.loss t y := by
    by_cases ht : t < T
    · have lc : LipschitzWith ⟨G h L b γ, a.pos.le⟩ (p.loss t) := by
        apply lipschitzWith_iff_norm_sub_le.mpr
        intro u v
        rw [Real.norm_eq_abs]
        exact a.lip_loss t ht u v
      obtain ⟨v,hv⟩ := support_exists (a.convex_loss t ht) lc.continuous z
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  choose oracle spec using ex
  obtain ⟨y,hy,upd⟩ := exists_projected_run hm cl.isComplete cv T
    (fun _ => D / (G h L b γ * Real.sqrt T)) oracle
  exact ⟨y, fun t => oracle t (y t), hy, upd, fun t ht => spec t (y t) ht⟩

theorem Run.gradient (r : p.Run T L b γ D C x g) (a : p.Conditions T L b γ)
    (t : ℕ) (ht : t < T) : ‖g t‖ ≤ G h L b γ := by
  refine (a.bounds.gradient a.cost_pos.le a.lip t ht (x t) (g t) ?_).trans_eq ?_
  · rw [p.unary_eq]
    exact r.support t ht
  · unfold G
    ring

/-- Second assertion of Lemma 7.4. The memory penalty compares the
actual trajectory to the one obtained by replaying today's parameter. -/
theorem Run.memory_gap (r : p.Run T L b γ D C x g) (a : p.Conditions T L b γ)
    (cv : Convex ℝ C) (hD : 0 < D) (t : ℕ) (ht : t < T) :
    |p.loss t (x t) - p.cost x t| ≤ γ * G h L b γ * D / Real.sqrt T := by
  have hp := a.pos
  have ht' := a.horizon
  have hn := a.gain_nn
  have hl := a.cost_pos
  have hsq : 0 < Real.sqrt T := by positivity
  rw [← p.unary_eq, ← p.paid_eq]
  refine (a.bounds.gap a.cost_pos.le a.lip r.update cv (by positivity)
      hp.le (r.gradient a) t ht).trans ?_
  calc
    _ = L * b * γ ^ 2 * (b * h) * D / Real.sqrt T := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hsq.le
      unfold G
      linarith only [show 0 ≤ γ * L * h * D by positivity]

/-- Pathwise regret against a single fixed controller. -/
theorem Run.compare (r : p.Run T L b γ D C x g) (a : p.Conditions T L b γ)
    (cv : Convex ℝ C) (hD : 0 < D) (diam : ∀ m ∈ C, ∀ n ∈ C, ‖m-n‖ ≤ D) (m : C) :
    (∑ t ∈ range T, (p.cost x t - p.loss t m)) ≤
      (1 + γ) * G h L b γ * D * Real.sqrt T := by
  have hx := r.update.mem 0 (Nat.zero_le _)
  rw [← p.paid_eq, ← p.unary_eq]
  have hs : ∀ t < T, p.model.unary p.c t (x t) + inner ℝ (g t) (m.val - x t) ≤
      p.model.unary p.c t m := by
    rw [p.unary_eq]
    exact fun t ht => r.support t ht _
  refine (a.bounds.regret a.cost_pos.le a.lip hD a.pos a.horizon r.update cv m.property
    (diam _ hx _ m.property) (r.gradient a) hs).trans ?_
  have hn := a.gain_nn
  have hl := a.cost_pos
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold G
  linarith only [show 0 ≤ γ * L * h * D by positivity]

/-- Theorem 7.2 for any realization of Algorithm 4. The left side uses
the actual costs and the infimum of the cumulative fixed-policy costs. -/
theorem Run.regret (r : p.Run T L b γ D C x g) (a : p.Conditions T L b γ)
    (cv : Convex ℝ C) (hD : 0 < D) (diam : ∀ m ∈ C, ∀ n ∈ C, ‖m-n‖ ≤ D) :
    (∑ t ∈ range T, p.cost x t) - (⨅ m : C, ∑ t ∈ range T, p.loss t m) ≤
      (1 + γ) * G h L b γ * D * Real.sqrt T := by
  let _ : Nonempty C := ⟨⟨x 0, r.update.mem 0 (Nat.zero_le _)⟩⟩
  apply sub_le_comm.mp
  apply le_ciInf
  intro m
  apply sub_le_comm.mp
  rw [← sum_sub_distrib]
  exact r.compare a cv hD diam m

variable {Ω : Type*} {P : Ω → Plant S U E h} {X Q : Ω → ℕ → E}

/-- Taking the worst case over any set of admissible realized histories. -/
theorem worst_case (r : ∀ ω, (P ω).Run T L b γ D C (X ω) (Q ω))
    (a : ∀ ω, (P ω).Conditions T L b γ)
    (cv : Convex ℝ C) (hD : 0 < D) (diam : ∀ m ∈ C, ∀ n ∈ C, ‖m-n‖ ≤ D) :
    ChapterSix.regret T (fun ω => (P ω).cost (X ω))
      (fun ω t (m : C) => (P ω).loss t m) ≤
      (((1 + γ) * G h L b γ * D * Real.sqrt T : ℝ) : EReal) :=
  iSup_le fun ω => iSup_le fun m => EReal.coe_le_coe_iff.mpr
    ((r ω).compare (a ω) cv hD diam m)

/-- Applying Lemma 6.3 with the cumulative approximation supplied by
Lemma 6.7 at tolerance 1/√T adds at most L√T to regret. -/
theorem compare_approximation {H : Type*} {target : Ω → ℕ → H → ℝ}
    (ht : 0 < T) (r : ∀ ω, (P ω).Run T L b γ D C (X ω) (Q ω))
    (a : ∀ ω, (P ω).Conditions T L b γ)
    (cv : Convex ℝ C) (hD : 0 < D) (diam : ∀ m ∈ C, ∀ n ∈ C, ‖m-n‖ ≤ D)
    (approx : ∀ q, ∃ m : C, ∀ ω, (∑ t ∈ range T, |(P ω).loss t m - target ω t q|) ≤
      T * (L * (1 / Real.sqrt T))) :
    ChapterSix.regret T (fun ω => (P ω).cost (X ω)) target ≤
      (((1 + γ) * G h L b γ * D * Real.sqrt T + L * Real.sqrt T : ℝ) : EReal) := by
  have hh : L * (1 / Real.sqrt T) * T = L * Real.sqrt T := by
    have hp : 0 < Real.sqrt T := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [EReal.coe_add, ← hh]
  refine le_trans (ChapterSix.transfer_regret _ (a := fun ω t (m : C) => (P ω).loss t m)
    (ε := L * (1 / Real.sqrt T)) ?_) (add_le_add (worst_case r a cv hD diam) le_rfl)
  intro q
  obtain ⟨m, hm⟩ := approx q
  exact ⟨m, fun ω => (hm ω).trans_eq (mul_comm _ _)⟩

end Plant
end
end LeanOptimization.OnlineControl.GPC
