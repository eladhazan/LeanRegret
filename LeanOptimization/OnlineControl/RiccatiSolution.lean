module

public import LeanOptimization.OnlineControl.InfiniteLQR

/-! # Solving the discrete algebraic Riccati equation

The largest feasible form is the unique trace maximizer. Every positive
semidefinite initialization of the iteration converges entry by entry.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Quadratic
open Finset Filter Topology

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {Q S D : Form X} {R : Form U}
  {K : X →ₗ[ℝ] U}

/-- The explicit Schur complement after substitution of the optimal gain.
The second term on the right contains AᵀSBK with K = −(R+BᵀSB)⁻¹BᵀSA. -/
theorem schur_step (Q : Form X) (hk : Stationary A B S R K) (x y : X) :
    step A B Q S R K x y = Q x y + S (A x) (A y) + S (B (K x)) (A y) := by
  change Q x y + R (K x) (K y) + S (A x + B (K x)) (A y + B (K y)) = _
  have normal := hk x (K y)
  simp only [map_add, LinearMap.add_apply] at normal ⊢
  linarith only [normal]

theorem iteration_exists [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X)
    (hq : PSD Q) (hr : PD R) (hd : PSD D) :
    ∃ P G, Iterates A B Q R P G ∧ P 0 = D := by
  let gain (p : {T : Form X // PSD T}) := (gain_exists A B p.property hr).choose
  let nextForm (p : {T : Form X // PSD T}) : {T : Form X // PSD T} :=
    ⟨step A B Q p.val R (gain p), step_psd A B (gain p) hq p.property hr.psd⟩
  let seq : ℕ → {T : Form X // PSD T} := Nat.rec ⟨D,hd⟩ (fun _ p => nextForm p)
  exact ⟨fun n => (seq n).val, fun n => gain (seq n), fun n => ⟨(seq n).property,
    (gain_exists A B (seq n).property hr).choose_spec,rfl⟩,rfl⟩

variable [FiniteDimensional ℝ X]

/-- The squeeze on values suffices for every matrix entry by polarization. -/
theorem Regulator.iteration_limit (h : Regulator A B Q R S K) {V : ℕ → Form X}
    {J : ℕ → X →ₗ[ℝ] U} (v : Iterates A B Q R V J) (x y : X) :
    Tendsto (fun n => V n x y) atTop (𝓝 (S x y)) := by
  have conv := (((h.iterate v (x+y)).sub (h.iterate v x)).sub (h.iterate v y)).div_const 2
  have id (P : Form X) (hp : PSD P) :
      (P (x+y) (x+y) - P x x - P y y) / 2 = P x y := by
    simp only [map_add, LinearMap.add_apply]
    linarith only [hp.1 x y]
  rw [id S h.psd] at conv
  exact conv.congr fun n => id _ (v n).1

/-- Evaluation in a basis gives the trace objective in the book. Equality on
the diagonal forces equality on every pair by testing sums and differences. -/
theorem Regulator.trace_unique (h : Regulator A B Q R S K) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ X) (hd : PSD D) (d : BlockFeasible A B Q R D)
    (opt : (∑ i, S (b i) (b i)) ≤ ∑ i, D (b i) (b i)) : D = S := by
  have diag (i : ι) : D (b i) (b i) = S (b i) (b i) := by
    apply le_antisymm (h.greatest d _)
    have le := single_le_sum (s := univ) (f := fun j => S (b j) (b j) - D (b j) (b j))
      (fun j _ => sub_nonneg.mpr (h.greatest d (b j))) (mem_univ i)
    rw [sum_sub_distrib] at le
    exact sub_nonpos.mp (le.trans (sub_nonpos.mpr opt))
  apply b.ext
  intro i
  apply b.ext
  intro j
  have plus := h.greatest d (b i + b j)
  have minus := h.greatest d (b i - b j)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at plus minus
  linarith only [plus, minus, diag i, diag j, h.psd.1 (b i) (b j), hd.1 (b i) (b j)]

end LeanOptimization.OnlineControl.Quadratic
