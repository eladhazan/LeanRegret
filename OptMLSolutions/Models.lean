module

public import LeanOptML.Backprop
public import LeanOptML.MaxCut
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-!
# Exercises 2.1 and 3.A. Gradients of the models in Chapter 1

The scalar losses use real Hilbert-space gradients. For the four matrices
of observed-state dynamics the derivative is expressed by its pairing with
an arbitrary perturbation. For MAX-CUT the coordinate formula uses the
book's convention of representing each undirected edge once.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OptMLSolutions.Models
open Finset Filter Topology InnerProductSpace

section EmpiricalRisk
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

/-- Any predictor and any tie rule can be used to produce the mistake bits. -/
def errorRate (bad : E → Fin m → Bool) (x : E) : ℝ :=
  (∑ i, if bad x i then (1 : ℝ) else 0) / m

/-- At every point of continuity the empirical error is locally constant.
Consequently any gradient that exists must be zero. -/
theorem classification (bad : E → Fin m → Bool) (x : E) :
    ContinuousAt (errorRate bad) x ↔ HasGradientAt (errorRate bad) 0 x := by
  refine ⟨fun h => ?_, fun hg => hg.continuousAt⟩
  let f := errorRate bad
  let score := fun b : Fin m → Bool => (∑ i, if b i then (1 : ℝ) else 0) / m
  have hr : (Set.range f).Finite :=
    (Set.finite_range score).subset (by rintro _ ⟨y, rfl⟩; exact ⟨bad y, rfl⟩)
  have hs : (Set.range f \ {f x})ᶜ ∈ 𝓝 (f x) :=
    hr.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  apply (hasGradientAt_const x (f x)).congr_of_eventuallyEq
  filter_upwards [h.preimage_mem_nhds hs] with y hy
  by_contra hne
  exact hy ⟨⟨y,rfl⟩, hne⟩

omit [CompleteSpace E] in
/-- Away from every separating hyperplane the signs cannot change locally. -/
theorem fixed_signs (a : Fin m → E) (x : E) (hx : ∀ i, inner ℝ (a i) x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ i, (0 < inner ℝ (a i) y ↔ 0 < inner ℝ (a i) x) := by
  refine eventually_all.mpr fun i => ?_
  have hc : ContinuousAt (fun y => inner ℝ (a i) y) x := (innerSL ℝ (a i)).continuous.continuousAt
  rcases lt_or_gt_of_ne (hx i) with hn|hp
  · filter_upwards [hc.eventually_lt continuousAt_const hn] with y hy
    exact iff_of_false (not_lt.mpr hy.le) (not_lt.mpr hn.le)
  · filter_upwards [continuousAt_const.eventually_lt hc hp] with y hy
    exact iff_of_true hy hp

theorem square_loss (a x : E) (b : ℝ) :
    HasGradientAt (fun y => (inner ℝ a y - b)^2) ((2 * (inner ℝ a x - b)) • a) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  apply (((innerSL ℝ a).hasFDerivAt.sub_const b).pow 2).congr_fderiv
  ext v
  simp [toDual_apply_apply, two_smul, add_mul, two_mul]

def hinge (a : E) (b : ℝ) (x : E) : ℝ := max 0 (1 - b * inner ℝ a x)

/-- Both differentiable pieces of the hinge loss. -/
theorem hinge_gradient (a x : E) (b : ℝ) (h : b * inner ℝ a x ≠ 1) :
    HasGradientAt (hinge a b) (if b * inner ℝ a x < 1 then (-b) • a else 0) x := by
  have hd : HasFDerivAt (fun y => b * inner ℝ a y) (b • innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt.const_mul b
  rcases lt_or_gt_of_ne h with hl|hg
  · rw [ite_eq_left hl, hasGradientAt_iff_hasFDerivAt]
    refine ((hd.const_sub 1).congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [toDual_apply_apply]
    · filter_upwards [hd.continuousAt.eventually_lt continuousAt_const hl] with y hy
      exact max_eq_right (sub_nonneg.mpr hy.le)
  · rw [ite_eq_right (not_lt.mpr hg.le)]
    apply (hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hd.continuousAt hg] with y hy
    exact max_eq_left (sub_nonpos.mpr hy.le)

omit [CompleteSpace E] in
/-- At equality the two active affine functions have distinct slopes. If
the loss were differentiable, subtracting either affine function would
give a differentiable function with a minimum here. -/
theorem hinge_kink (a x : E) (b : ℝ) (heq : b * inner ℝ a x = 1) :
    ¬DifferentiableAt ℝ (hinge a b) x := by
  intro hd
  have hz : hinge a b x = 0 := by simp [hinge, heq]
  have h₀ : IsLocalMin (hinge a b) x :=
    Eventually.of_forall fun y => hz.le.trans (le_max_left _ _)
  let l := fun y => 1 - b * inner ℝ a y
  have hl : HasFDerivAt l (-(b • innerSL ℝ a)) x :=
    ((innerSL ℝ a).hasFDerivAt.const_mul b).const_sub 1
  have h₁ : IsLocalMin (hinge a b - l) x := by
    refine Eventually.of_forall fun y => ?_
    change hinge a b x - (1 - b * inner ℝ a x) ≤ hinge a b y - l y
    rw [hz, heq, sub_self, sub_zero]
    exact sub_nonneg.mpr (le_max_right _ _)
  have hh := h₁.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub hl)
  rw [h₀.fderiv_eq_zero, sub_neg_eq_add, zero_add] at hh
  have hh' := DFunLike.congr_fun hh x
  simp [heq] at hh'

omit [CompleteSpace E] in
/-- At the kink the complete segment joining the two slopes supports the loss. -/
theorem hinge_support (a x y : E) (b θ : ℝ) (heq : b * inner ℝ a x = 1)
    (ht : θ ∈ Set.Icc (0 : ℝ) 1) :
    hinge a b x + inner ℝ ((-θ*b) • a) (y-x) ≤ hinge a b y := by
  rw [hinge, heq, sub_self, max_self, zero_add, real_inner_smul_left, inner_sub_right, hinge]
  have h := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1 - b * inner ℝ a y)) ht.1
  have k := mul_le_mul_of_nonneg_right ht.2 (le_max_left (0 : ℝ) (1 - b * inner ℝ a y))
  linarith only [h, k, congrArg (fun z => θ * z) heq]

/-- The empirical mean of differentiable sample losses has the averaged gradient. -/
theorem mean_gradient (f : Fin m → E → ℝ) (g : Fin m → E) (x : E)
    (h : ∀ i, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun y => (∑ i, f i y) / m) ((m : ℝ)⁻¹ • ∑ i, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [div_eq_mul_inv]
  apply ((HasFDerivAt.fun_sum (u := univ) (A := f) (A' := fun i => toDual ℝ E (g i))
    (fun i _ => (h i).hasFDerivAt)).mul_const _).congr_fderiv
  ext v
  simp [toDual_apply_apply]

theorem add_penalty (f : E → ℝ) (g x : E) (c : ℝ) (h : HasGradientAt f g x) :
    HasGradientAt (fun y => f y + (c/2) * ‖y‖^2) (g + c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  apply (h.hasFDerivAt.fun_add ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul (c/2))).congr_fderiv
  ext v
  simp [toDual_apply_apply, two_smul]
  ring

/-- The training label of example i is held fixed in its scalar loss. -/
theorem network_gradient (predict : Fin m → E → ℝ) (loss : Fin m → ℝ → ℝ)
    (g : Fin m → E) (d : Fin m → ℝ) (x : E)
    (hp : ∀ i, HasGradientAt (predict i) (g i) x)
    (hl : ∀ i, HasDerivAt (loss i) (d i) (predict i x)) :
    HasGradientAt (fun y => (∑ i, loss i (predict i y)) / m)
      ((m : ℝ)⁻¹ • ∑ i, d i • g i) x := by
  refine mean_gradient (fun i => loss i ∘ predict i) (fun i => d i • g i) x fun i => ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  apply ((hl i).comp_hasFDerivAt x (hp i).hasFDerivAt).congr_fderiv
  ext v
  simp [toDual_apply_apply]

end EmpiricalRisk

section Backpropagation
open LeanOptML.Chapter03.Backprop
variable {R : Type*} [DecidableEq R] [Fintype R]

/-- Exercise 3.A. One reverse pass returns all weight partials.
The count includes the visits in both directions, including the loss. -/
theorem reverse_pass (ns : List (Neuron R)) (out : R) (loss : ℝ → ℝ) (x : R → ℝ)
    (hr : regular (network ns out loss) x) :
    (∀ w, HasDerivAt (fun z => run (network ns out loss) (bump x w z) out)
      ((pass (network ns out loss) x (seed out)).1 w) 0) ∧
    (pass (network ns out loss) x (seed out)).2 ≤ 4 * edges ns + 2 :=
  backpropagation ns out loss x hr

/-- Exercise 3.A. The derivative of the mean and the total visit count. -/
theorem empirical_pass {m : ℕ} (ns : List (Neuron R)) (out : R)
    (loss : Fin m → ℝ → ℝ) (x : Fin m → R → ℝ)
    (hr : ∀ i, regular (network ns out (loss i)) (x i)) :
    (∀ w, HasDerivAt (fun z =>
      (∑ i, run (network ns out (loss i)) (bump (x i) w z) out) / (m : ℝ))
      ((∑ i, (pass (network ns out (loss i)) (x i) (seed out)).1 w) / (m : ℝ)) 0) ∧
    (∑ i, (pass (network ns out (loss i)) (x i) (seed out)).2) ≤
      m * (4 * edges ns + 2) :=
  empirical_gradient ns out loss x hr

end Backpropagation

section Cut
open LeanOptML.Chapter01

/-- Coordinate i of the gradient of the uncut fraction. Each ordered edge
represents one undirected edge, and contributes its opposite endpoint. -/
theorem maxcut_partial {V : Type*} [DecidableEq V] (edges : Finset (V × V))
    (x : V → ℝ) (i : V) :
    HasDerivAt (fun z : ℝ => uncut edges (fun j => x j + if j = i then z else 0))
      ((∑ e ∈ edges, ((if e.1 = i then x e.2 else 0) +
                      (if e.2 = i then x e.1 else 0))) / (2 * (edges.card : ℝ))) 0 := by
  let y (j : V) (z : ℝ) := x j + if j = i then z else 0
  have hd (j : V) : HasDerivAt (y j) (if j = i then 1 else 0) 0 := by
    by_cases hji : j = i
    · simpa only [y, ite_eq_left hji] using (hasDerivAt_id' (0 : ℝ)).const_add (x j)
    · simpa only [y, ite_eq_right hji, add_zero] using hasDerivAt_const (0 : ℝ) (x j)
  unfold uncut
  rw [← div_div, sum_div]
  refine (HasDerivAt.fun_sum (u := edges)
    (A := fun e z => (1 + y e.1 z * y e.2 z)/2)
    (A' := fun e => ((if e.1 = i then x e.2 else 0) +
      (if e.2 = i then x e.1 else 0))/2) ?_).div_const _
  intro e _
  apply ((((hd e.1).fun_mul (hd e.2)).const_add 1).div_const 2).congr_deriv
  simp [y, ite_mul, mul_ite]

end Cut


section Dynamics

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- One row of a matrix-vector product. -/
def row (A : I → J → ℝ) (x : J → ℝ) (i : I) := ∑ j, A i j * x j

/-- Frobenius pairing of the outer product r xᵀ with an arbitrary perturbation P. -/
def outerPair (r : I → ℝ) (x : J → ℝ) (P : I → J → ℝ) :=
  ∑ i, ∑ j, (r i * x j) * P i j

abbrev Block (I J K : Type*) := (I → J → ℝ) × (I → K → ℝ)

def residual (p : Block I J K) (x : J → ℝ) (u : K → ℝ) (v : I → ℝ) (i : I) :=
  row p.1 x i + row p.2 u i - v i

def blockLoss (p : Block I J K) (x : J → ℝ) (u : K → ℝ) (v : I → ℝ) :=
  ∑ i, (residual p x u v i)^2

omit [Fintype I] in
private theorem row_deriv (A P : I → J → ℝ) (x : J → ℝ) (i : I) :
    HasDerivAt (fun z : ℝ => row (A + z • P) x i) (row P x i) 0 := by
  refine HasDerivAt.fun_sum (u := univ)
    (A := fun j (z : ℝ) => (A i j + z * P i j) * x j)
    (A' := fun j => P i j * x j) ?_
  intro j _
  simpa only [one_mul] using
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (P i j)).const_add (A i j)).mul_const (x j))

/-- One residual vector contributes 2 r xᵀ and 2 r uᵀ to its two blocks. -/
theorem block_deriv (p q : Block I J K) (x : J → ℝ) (u : K → ℝ) (v : I → ℝ) :
    HasDerivAt (fun z : ℝ => blockLoss (p + z • q) x u v)
      (2 * (outerPair (residual p x u v) x q.1 + outerPair (residual p x u v) u q.2)) 0 := by
  have hr (i : I) :
      HasDerivAt (fun z : ℝ => residual (p + z • q) x u v i)
        (row q.1 x i + row q.2 u i) 0 :=
    ((row_deriv p.1 q.1 x i).fun_add (row_deriv p.2 q.2 u i)).sub_const (v i)
  have hs (i : I) :
      HasDerivAt (fun z : ℝ => (residual (p + z • q) x u v i)^2)
        (2 * residual p x u v i * (row q.1 x i + row q.2 u i)) 0 := by
    simpa using (hr i).fun_pow 2
  refine (HasDerivAt.fun_sum (u := univ)
    (A := fun i (z : ℝ) => (residual (p + z • q) x u v i)^2)
    (A' := fun i => 2 * residual p x u v i * (row q.1 x i + row q.2 u i))
    (fun i _ => hs i)).congr_deriv ?_
  rw [outerPair, outerPair, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [row, mul_add, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

abbrev Parameters (I J K : Type*) := Block I I K × Block J I K

/-- Observed states x, inputs u, measurements y. The two residuals use
x(t) and x(t+1) respectively. No predicted states replace the data. -/
def dynamicsLoss (T : ℕ) (x : ℕ → I → ℝ) (u : ℕ → K → ℝ) (y : ℕ → J → ℝ)
    (p : Parameters I J K) :=
  ∑ t ∈ range T, (blockLoss p.1 (x t) (u t) (x (t+1)) +
    blockLoss p.2 (x (t+1)) (u t) (y (t+1)))

/-- The four gradients in Frobenius dual form. Pairing them with an arbitrary
tuple q identifies every entry, including the two input-matrix gradients. -/
theorem dynamics_gradient (T : ℕ) (x : ℕ → I → ℝ) (u : ℕ → K → ℝ) (y : ℕ → J → ℝ)
    (p q : Parameters I J K) :
    fderiv ℝ (dynamicsLoss T x u y) p q =
    ∑ t ∈ range T,
      let r := residual p.1 (x t) (u t) (x (t+1))
      let s := residual p.2 (x (t+1)) (u t) (y (t+1))
      2 * (outerPair r (x t) q.1.1 + outerPair r (u t) q.1.2) +
      2 * (outerPair s (x (t+1)) q.2.1 + outerPair s (u t) q.2.2) := by
  have hd : DifferentiableAt ℝ (dynamicsLoss T x u y) p := by
    unfold dynamicsLoss blockLoss residual row
    fun_prop
  have hz : HasDerivAt (fun z : ℝ => p + z • q) q 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hz (by simp)
  apply hc.unique
  exact HasDerivAt.fun_sum (u := range T)
    (A := fun t (z : ℝ) =>
      blockLoss (p.1 + z • q.1) (x t) (u t) (x (t+1)) +
      blockLoss (p.2 + z • q.2) (x (t+1)) (u t) (y (t+1)))
    (fun t _ => (block_deriv p.1 q.1 (x t) (u t) (x (t+1))).fun_add
      (block_deriv p.2 q.2 (x (t+1)) (u t) (y (t+1))))

end Dynamics
end OptMLSolutions.Models
end
