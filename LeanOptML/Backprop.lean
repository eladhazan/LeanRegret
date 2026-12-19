module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

/-!
# Lemma 3.1 · Backpropagation

A feedforward network is a list of neurons in topological order. Registers
hold the example, the weights, and one initially zero accumulator per
neuron. Incoming edges add weighted signals to that accumulator. A unary
instruction applies an activation or the loss with the example's label
fixed. Arbitrary fan-out and reuse of weights are allowed.

In the unit-cost register model, a visit to a weighted edge or a unary
instruction takes constant work, including evaluation of a scalar derivative.
The second component of the reverse pass counts both forward and reverse
visits. All derivatives are required only at the actual inputs of the gates.
-/

@[expose] public section
noncomputable section

namespace LeanOptML.Chapter03.Backprop

open Finset

variable {R : Type*}

/-- An edge uses a source register and a weight register. -/
inductive Op (R : Type*) where
  | edge (dst src weight : R)
  | unary (dst : R) (φ : ℝ → ℝ)

variable [DecidableEq R]

/-- Add to a single register. -/
def bump (x : R → ℝ) (i : R) (c : ℝ) : R → ℝ :=
  fun j => x j + if j = i then c else 0

def Op.forward (op : Op R) (x : R → ℝ) : R → ℝ :=
  match op with
  | .edge d u w => bump x d (x u * x w)
  | .unary d φ => bump x d (φ (x d) - x d)

def Op.regular (op : Op R) (x : R → ℝ) : Prop :=
  match op with
  | .edge .. => True
  | .unary d φ => DifferentiableAt ℝ φ (x d)

/-- Forward action of the local derivative on a perturbation. -/
def Op.tangent (op : Op R) (x h : R → ℝ) : R → ℝ :=
  match op with
  | .edge d u w => bump h d (h u * x w + x u * h w)
  | .unary d φ => bump h d (deriv φ (x d) * h d - h d)

/-- Reverse action. Contributions to a shared register accumulate. -/
def Op.pull (op : Op R) (x b : R → ℝ) : R → ℝ :=
  match op with
  | .edge d u w => bump (bump b u (b d * x w)) w (b d * x u)
  | .unary d φ => bump b d (b d * deriv φ (x d) - b d)

private theorem bump_derivative {x : ℝ → R → ℝ} {h : R → ℝ} {r : ℝ → ℝ} {v : ℝ}
    (i : R) (hx : ∀ j, HasDerivAt (fun z => x z j) (h j) 0) (hr : HasDerivAt r v 0) :
    ∀ j, HasDerivAt (fun z => bump (x z) i (r z) j) (bump h i v j) 0 := by
  intro j
  by_cases hj : j = i
  · simp only [bump, ite_eq_left hj]
    exact (hx j).add hr
  · simp only [bump, ite_eq_right hj, add_zero]
    exact hx j

theorem Op.forward_derivative (op : Op R) {x : ℝ → R → ℝ} {h : R → ℝ}
    (hx : ∀ i, HasDerivAt (fun z => x z i) (h i) 0) (hr : op.regular (x 0)) :
    ∀ i, HasDerivAt (fun z => op.forward (x z) i) (op.tangent (x 0) h i) 0 := by
  cases op with
  | edge d u w => exact bump_derivative d hx ((hx u).mul (hx w))
  | unary d φ =>
    have hd : DifferentiableAt ℝ φ (x 0 d) := hr
    exact bump_derivative d hx ((hd.hasDerivAt.comp 0 (hx d)).sub (hx d))

def run : List (Op R) → (R → ℝ) → (R → ℝ)
  | [], x => x
  | op :: ops, x => run ops (op.forward x)

def regular : List (Op R) → (R → ℝ) → Prop
  | [], _ => True
  | op :: ops, x => op.regular x ∧ regular ops (op.forward x)

/-- One recursion down the list computes the values. Unwinding the same
recursion accumulates the adjoints, using the saved forward values. -/
def pass : List (Op R) → (R → ℝ) → (R → ℝ) → (R → ℝ) × ℕ
  | [], _, b => (b, 0)
  | op :: ops, x, b =>
    let p := pass ops (op.forward x) b
    (op.pull x p.1, p.2 + 2)

theorem visits (ops : List (Op R)) (x b : R → ℝ) :
    (pass ops x b).2 = 2 * ops.length := by
  induction ops generalizing x with
  | nil => simp [pass]
  | cons op ops ih =>
    simp only [pass, ih, List.length_cons]
    ring

variable [Fintype R]

def pairing (a b : R → ℝ) : ℝ := ∑ i, a i * b i

private theorem bump_left (a b : R → ℝ) (i : R) (c : ℝ) :
    pairing (bump a i c) b = pairing a b + c * b i := by
  simp [pairing, bump, add_mul, sum_add_distrib, ite_mul]

private theorem bump_right (a b : R → ℝ) (i : R) (c : ℝ) :
    pairing a (bump b i c) = pairing a b + a i * c := by
  simp [pairing, bump, mul_add, sum_add_distrib, mul_ite]

/-- Local chain rule in dual form, also valid when registers coincide. -/
theorem Op.duality (op : Op R) (x h b : R → ℝ) :
    pairing h (op.pull x b) = pairing (op.tangent x h) b := by
  cases op <;> simp only [Op.pull, Op.tangent, bump_right, bump_left] <;> ring

/-- Pairing the output of the forward computation with a fixed seed has
directional derivative given by the reversed computation. -/
theorem pass_correct (ops : List (Op R)) (x : ℝ → R → ℝ) (h b : R → ℝ)
    (hx : ∀ i, HasDerivAt (fun z => x z i) (h i) 0) (hr : regular ops (x 0)) :
    HasDerivAt (fun z => pairing (run ops (x z)) b)
      (pairing h (pass ops (x 0) b).1) 0 := by
  induction ops generalizing x h with
  | nil =>
    exact HasDerivAt.fun_sum (u := univ) (A := fun i z => x z i * b i)
      (A' := fun i => h i * b i) (fun i _ => (hx i).mul_const (b i))
  | cons op ops ih =>
    simp only [regular] at hr
    simp only [pass, run, Op.duality]
    exact ih (fun z => op.forward (x z)) (op.tangent (x 0) h)
      (op.forward_derivative hx hr.1) hr.2

def seed (i : R) : R → ℝ := bump 0 i 1

private theorem seed_left (a : R → ℝ) (i : R) : pairing (seed i) a = a i := by
  rw [seed, bump_left]
  simp [pairing]

private theorem seed_right (a : R → ℝ) (i : R) : pairing a (seed i) = a i := by
  rw [seed, bump_right]
  simp [pairing]

/-- A single pass produces all the partial derivatives simultaneously.
The argument of the derivative changes just the selected weight. -/
theorem all_partials (ops : List (Op R)) (x : R → ℝ) (out : R)
    (hr : regular ops x) (w : R) :
    HasDerivAt (fun z => run ops (bump x w z) out) ((pass ops x (seed out)).1 w) 0 := by
  let c := fun z => bump x w z
  have hc : ∀ i, HasDerivAt (fun z => c z i) (seed w i) 0 :=
    bump_derivative (x := fun _ => x) (h := 0) w
      (fun i => hasDerivAt_const (0 : ℝ) (x i)) (hasDerivAt_id' (0 : ℝ))
  have hz : c 0 = x := by funext i; simp [c, bump]
  have h := pass_correct ops c (seed w) (seed out) hc (by rwa [hz])
  simp only [seed_right, seed_left, hz] at h
  exact h

/-- A nonempty list of incoming weighted edges followed by one activation. -/
structure Neuron (R : Type*) where
  dst : R
  src : R
  weight : R
  rest : List (R × R)
  activation : ℝ → ℝ

def edges : List (Neuron R) → ℕ
  | [] => 0
  | n :: ns => 1 + n.rest.length + edges ns

def instructions : List (Neuron R) → List (Op R)
  | [] => []
  | n :: ns =>
    Op.edge n.dst n.src n.weight ::
      (n.rest.map (fun p => Op.edge n.dst p.1 p.2) ++
        (Op.unary n.dst n.activation :: instructions ns))

def network (ns : List (Neuron R)) (out : R) (loss : ℝ → ℝ) : List (Op R) :=
  instructions ns ++ [Op.unary out loss]
omit [DecidableEq R] [Fintype R] in
private theorem instruction_count (ns : List (Neuron R)) :
    (instructions ns).length ≤ 2 * edges ns := by
  induction ns with
  | nil => simp [instructions, edges]
  | cons a ns ih =>
    simp only [instructions, edges, List.length_cons, List.length_append, List.length_map]
    omega

/-- Lemma 3.1. All weight derivatives for a single example, with at
most four visits per edge and two more for the loss. -/
theorem backpropagation (ns : List (Neuron R)) (out : R) (loss : ℝ → ℝ) (x : R → ℝ)
    (hr : regular (network ns out loss) x) :
    (∀ w, HasDerivAt (fun z => run (network ns out loss) (bump x w z) out)
      ((pass (network ns out loss) x (seed out)).1 w) 0) ∧
    (pass (network ns out loss) x (seed out)).2 ≤ 4 * edges ns + 2 := by
  refine ⟨all_partials _ x out hr, ?_⟩
  rw [visits]
  simp only [network, List.length_append, List.length_cons, List.length_nil]
  have h := instruction_count ns
  omega

/-- Lemma 3.1 for the mean loss. Each example uses its own initial data
and scalar loss. The perturbed weight is shared across all examples. -/
theorem empirical_gradient {m : ℕ} (ns : List (Neuron R)) (out : R)
    (loss : Fin m → ℝ → ℝ) (x : Fin m → R → ℝ)
    (hr : ∀ i, regular (network ns out (loss i)) (x i)) :
    (∀ w, HasDerivAt (fun z =>
      (∑ i, run (network ns out (loss i)) (bump (x i) w z) out) / (m : ℝ))
      ((∑ i, (pass (network ns out (loss i)) (x i) (seed out)).1 w) / (m : ℝ)) 0) ∧
    (∑ i, (pass (network ns out (loss i)) (x i) (seed out)).2) ≤
      m * (4 * edges ns + 2) := by
  constructor
  · intro w
    exact (HasDerivAt.fun_sum (u := univ)
      (A := fun (i : Fin m) z => run (network ns out (loss i)) (bump (x i) w z) out)
      (A' := fun i => (pass (network ns out (loss i)) (x i) (seed out)).1 w)
      (fun i _ => (backpropagation ns out (loss i) (x i) (hr i)).1 w)).div_const (m : ℝ)
  · have h := sum_le_sum (s := (univ : Finset (Fin m)))
      (fun i _ => (backpropagation ns out (loss i) (x i) (hr i)).2)
    simpa [sum_const] using h

end LeanOptML.Chapter03.Backprop

end

