module

public import LeanOptimization.OnlineControl.StableRegret
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Finite-sample accuracy of the block probe moments

Hazan and Singh, *Introduction to Online Control*, Algorithm 5 and a
finite-sample version of Lemma 8.2. We assume fixed disturbances.
Flipping one probe coordinate at a block boundary leaves all previous
terms unchanged and reverses the new centered term. A vector exponential
potential on the finite cube gives a uniform Frobenius norm bound over
all lags, with no dependence on the state dimension.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Concentration
open Finset Matrix Real
noncomputable section

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {n : ℕ} {R ε : ℝ}

/-! ## The actual trajectory and flipped coordinate -/

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
variable {T : ℕ}

abbrev Cube (T : ℕ) (U : Type*) := Fin T → U → Bool

/-- The algorithm uses a fresh independent sign for every input and time.
The zero padding beyond the horizon has no effect on the estimates. -/
def probe (ω : Cube T U) (t : ℕ) (u : U) : ℝ :=
  if h : t < T then (if ω ⟨t,h⟩ u then 1 else -1) else 0

def flip (t : ℕ) (u : U) (ω : Cube T U) : Cube T U :=
  fun i v => if i.val = t ∧ v = u then !(ω i v) else ω i v

omit [Fintype U] in
private theorem invol (t : ℕ) (u : U) : Function.Involutive (flip (T := T) t u) := by
  intro ω
  funext i v
  unfold flip
  split <;> simp_all

omit [Fintype U] in
private theorem probe_same {t p : ℕ} (h : p ≠ t) (u : U) (ω : Cube T U) :
    probe (flip t u ω) p = probe ω p := by
  funext v
  simp [probe, flip, h]

omit [Fintype U] in
private theorem probe_neg (t : ℕ) (u : U) (ω : Cube T U) :
    probe (flip t u ω) t u = -probe ω t u := by
  unfold probe flip
  split
  · rename_i ht
    cases he : ω ⟨t,ht⟩ u <;> simp
  · simp

omit [Fintype U] in
private theorem probe_diff (t : ℕ) (u : U) (ω : Cube T U) :
    probe ω t - probe (flip t u ω) t = (2 * probe ω t u) • Pi.single u (1 : ℝ) := by
  funext v
  by_cases h : v = u
  · subst v
    simp [probe_neg, two_mul]
  · simp [probe, flip, h]

variable (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)

/-- Zero start and a disturbance sequence fixed before the draw. -/
def state (ω : Cube T U) : ℕ → X → ℝ
  | 0 => 0
  | p+1 => A *ᵥ state ω p + B *ᵥ probe ω p + w p

omit [DecidableEq X] in
private theorem before (t : ℕ) (u : U) (ω : Cube T U) (p : ℕ) (hp : p ≤ t) :
    state A B w (flip t u ω) p = state A B w ω p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [state, state, ih (by omega), probe_same (show p ≠ t by omega)]

/-- An impulse in one bit propagates via the corresponding column of A^j B. -/
theorem impulse (t j : ℕ) (u : U) (ω : Cube T U) :
    state A B w ω (t+j+1) - state A B w (flip t u ω) (t+j+1) =
      (2 * probe ω t u) • (A^j * B).col u := by
  induction j with
  | zero =>
    rw [Nat.add_zero, state, state, before _ _ _ _ _ _ _ le_rfl,
      add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub,
      probe_diff, Matrix.mulVec_smul, Matrix.mulVec_single_one, pow_zero, Matrix.one_mul]
  | succ j ih =>
    rw [state, state, probe_same (show t + (j+1) ≠ t by omega),
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub,
      show t + (j+1) = t+j+1 by omega, ih, Matrix.mulVec_smul, pow_succ', Matrix.mul_assoc,
      ← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one (A * (A ^ j * B)), mulVec_mulVec]

/-- One centered entry of one block moment at lag j. -/
def err (k j : ℕ) (x : X) (u : U) (b : ℕ) (ω : Cube T U) : ℝ :=
  state A B w ω (b*(k+1)+j+1) x * probe ω (b*(k+1)) u - (A^j * B) x u

private theorem opposite (k j : ℕ) (x : X) (u : U) (b : ℕ) (ω : Cube T U)
    (ht : b*(k+1) < T) :
    err A B w k j x u b (flip (b*(k+1)) u ω) = -err A B w k j x u b ω := by
  have h := congrFun (impulse A B w (b*(k+1)) j u ω) x
  change state A B w ω (b*(k+1)+j+1) x -
    state A B w (flip (b*(k+1)) u ω) (b*(k+1)+j+1) x =
    2 * probe ω (b*(k+1)) u * (A^j * B) x u at h
  have hh : probe ω (b*(k+1)) u ^ 2 = 1 := by
    simp only [probe, dite_eq_left ht]
    split <;> norm_num
  unfold err
  rw [probe_neg]
  linear_combination probe ω (b*(k+1)) u * h + 2 * (A^j * B) x u * hh

variable {k : ℕ}

/-- The j-th block cross moment from Algorithm 5. -/
def estimate (n k j : ℕ) (ω : Cube (n*(k+1)) U) : Matrix X U ℝ :=
  Matrix.of fun x u => (∑ b ∈ range n,
    state A B w ω (b*(k+1)+j+1) x * probe ω (b*(k+1)) u) / n

omit [DecidableEq U] in
theorem centered (hn : 0 < n) (j : ℕ) (x : X) (u : U) (ω : Cube (n*(k+1)) U) :
    ∑ b ∈ range n, err A B w k j x u b ω =
      (n : ℝ) * (estimate A B w n k j ω x u - (A^j * B) x u) := by
  rw [estimate, Matrix.of_apply, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  simp only [err, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]

/-! ## Vector concentration without the state dimension factor -/

/-- The squared Euclidean norm, written explicitly to avoid using the
sup norm on functions. -/
def energy (y : X → ℝ) := ∑ i, y i ^ 2

omit [DecidableEq X] in
private theorem energy_add (x y : X → ℝ) :
    energy (x + y) = energy x + energy y + 2 * ∑ i, x i * y i := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

omit [DecidableEq X] in
private theorem vector_pair (x y : X → ℝ) (h : energy y ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    exp (s * energy (x+y)) + exp (s * energy (x + -y)) ≤
      2 * exp ((s + 2*s^2*R) * energy x) * exp (s*R) := by
  let u := ∑ i, x i * y i
  have hx : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _
  have hxy : u^2 ≤ energy x * R := (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul_of_nonneg_left h hx)
  have hneg : energy (-y) = energy y := by simp [energy]
  have heq : ∑ i, x i * (-y) i = -u := by simp [u]
  rw [energy_add, energy_add, hneg, heq]
  change exp (s * (energy x + energy y + 2 * u)) + exp (s * (energy x + energy y + 2 * -u)) ≤ _
  calc
    _ = 2 * exp (s * (energy x + energy y)) * cosh (s * (2*u)) := by
      rw [mul_add s _ (2*u), mul_add s _ (2 * -u), mul_neg, mul_neg, exp_add, exp_add, cosh_eq]
      ring
    _ ≤ 2 * exp (s * (energy x + energy y)) * exp ((s*(2*u))^2/2) :=
      mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc (2 : ℝ) (exp ((s + 2*s^2*R) * energy x)), ← exp_add, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_left hxy (sq_nonneg s)]

omit [DecidableEq X] in
/-- A squared-norm potential. Working backwards one step costs sR in
the exponent and changes the potential parameter to s + 2s²R, where
R bounds the squared norm of one centered increment. -/
theorem vector_mgf (f : ℕ → Ω → X → ℝ)
    (symm : ∀ t < n, ∃ e : Equiv.Perm Ω, (∀ ω, f t (e ω) = -f t ω) ∧
      ∀ i < t, ∀ ω, f i (e ω) = f i ω)
    (hR : 0 ≤ R) (bound : ∀ t < n, ∀ ω, energy (f t ω) ≤ R)
    {s : ℝ} (hs : 0 ≤ s) (cap : 4 * n * s * R ≤ 1) :
    (∑ ω, exp (s * energy (∑ t ∈ range n, f t ω))) ≤
      Fintype.card Ω * exp (2 * n * s * R) := by
  induction n generalizing s with
  | zero => simp [energy]
  | succ n ih =>
    rw [Nat.cast_succ] at cap ⊢
    obtain ⟨e,he,hprev⟩ := symm n (Nat.lt_succ_self _)
    let a := s + 2*s^2*R
    have budget : 2 * n * a * R + s * R ≤ 2 * (n+1 : ℝ) * s * R := by
      unfold a
      have cap' : 4 * n * s * R ≤ 1 := by linarith only [cap, mul_nonneg hs hR]
      linarith only [mul_le_mul_of_nonneg_right cap' (mul_nonneg hs hR)]
    have prior := ih (fun i hi => symm i (Nat.lt_succ_of_lt hi))
      (fun i hi => bound i (Nat.lt_succ_of_lt hi)) (s := a)
      (by unfold a; positivity) (by linarith only [budget,cap,mul_nonneg hs hR])
    let g (ω : Ω) := exp (s * energy (∑ t ∈ range (n+1), f t ω))
    have paired (ω : Ω) : g ω + g (e ω) ≤
        2 * exp (a * energy (∑ t ∈ range n, f t ω)) * exp (s*R) := by
      simp only [g, sum_range_succ, he]
      rw [sum_congr rfl (fun i hi => hprev i (mem_range.mp hi) ω)]
      exact vector_pair _ _ (bound n (Nat.lt_succ_self n) ω) hs
    have pairs := sum_le_sum (s := univ) (fun ω _ => paired ω)
    rw [sum_add_distrib, Equiv.sum_comp e g, ← sum_mul, ← mul_sum] at pairs
    have hp := mul_le_mul_of_nonneg_right prior (exp_pos (s*R)).le
    rw [mul_assoc, ← exp_add] at hp
    have last := hp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr budget) (Nat.cast_nonneg _))
    change ∑ ω, g ω ≤ _
    linarith only [pairs,last]

omit [DecidableEq X] in
theorem vector_tail [Nonempty Ω] (f : I → ℕ → Ω → X → ℝ)
    (symm : ∀ j, ∀ t < n, ∃ e : Equiv.Perm Ω, (∀ ω, f j t (e ω) = -f j t ω) ∧
      ∀ i < t, ∀ ω, f j i (e ω) = f j i ω)
    (hR : 0 < R) (bound : ∀ j, ∀ t < n, ∀ ω, energy (f j t ω) ≤ R)
    (hn : 0 < n) (D : ℝ) (bad : Finset Ω)
    (witness : ∀ ω ∈ bad, ∃ j, D ≤ energy (∑ t ∈ range n, f j t ω)) :
    (bad.card : ℝ) / Fintype.card Ω ≤
      Fintype.card I * exp (1/2 - D / (4 * n * R)) := by
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  let s : ℝ := 1 / (4 * n * R)
  have hs : 0 < s := by unfold s; positivity
  have cap : 4 * n * s * R = 1 := by unfold s; field_simp
  let g (i : I) (ω : Ω) := exp (s * energy (∑ t ∈ range n, f i t ω))
  have hit (ω : Ω) (hω : ω ∈ bad) : exp (s * D) ≤ ∑ i, g i ω := by
    obtain ⟨i,hi⟩ := witness ω hω
    have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hs.le)
    exact hh.trans (single_le_sum (f := fun j => g j ω) (fun j _ => (exp_pos _).le) (mem_univ i))
  have total := calc
    (bad.card : ℝ) * exp (s * D) = ∑ _ω ∈ bad, exp (s * D) := by simp
    _ ≤ ∑ ω ∈ bad, ∑ i, g i ω := sum_le_sum hit
    _ ≤ ∑ ω, ∑ i, g i ω := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun ω _ _ => sum_nonneg fun i _ => (exp_pos _).le)
    _ = ∑ i, ∑ ω, g i ω := sum_comm
    _ ≤ ∑ _i : I, Fintype.card Ω * exp (2 * n * s * R) :=
      sum_le_sum fun i _ => vector_mgf _ (symm i) hR.le (bound i) hs.le cap.le
  rw [sum_const, card_univ, nsmul_eq_mul] at total
  have pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ pos, ← mul_le_mul_iff_left₀ (exp_pos (s * D))]
  refine total.trans_eq ?_
  have id : 2 * n * s * R = 1/2 - D / (4 * n * R) + s * D := by
    rw [show 2 * n * s * R = 1/2 by linarith only [cap]]
    unfold s
    ring
  rw [id, exp_add]
  ring

def column (k j : ℕ) (u : U) (b : ℕ) (ω : Cube T U) (x : X) : ℝ :=
  err A B w k j x u b ω

private theorem reflected_col (j : Fin (k+1)) (u : U) (b : ℕ) (hb : b < n) :
    ∃ e : Equiv.Perm (Cube (n*(k+1)) U),
      (∀ ω, column A B w k j.val u b (e ω) = -column A B w k j.val u b ω) ∧
      ∀ i < b, ∀ ω, column A B w k j.val u i (e ω) = column A B w k j.val u i ω := by
  refine ⟨(invol (b*(k+1)) u).toPerm _, ?_, ?_⟩
  · exact fun ω => funext fun x =>
      opposite A B w k j.val x u b ω (Nat.mul_lt_mul_of_pos_right hb (by omega))
  · intro a ha ω
    have h : (a+1)*(k+1) ≤ b*(k+1) := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, one_mul] at h
    change column A B w k j.val u a (flip (b*(k+1)) u ω) = _
    funext x
    unfold column err
    rw [before _ _ _ _ _ _ _ (by omega), probe_same (show a*(k+1) ≠ b*(k+1) by omega)]

private theorem bound_col
    (h : ∀ ω : Cube (n*(k+1)) U, ∀ p ≤ n*(k+1), energy (state A B w ω p) ≤ R)
    (j : Fin (k+1)) (u : U) (b : ℕ) (hb : b < n) (ω : Cube (n*(k+1)) U) :
    energy (column A B w k j.val u b ω) ≤ R := by
  have htime : (b+1)*(k+1) ≤ n*(k+1) := Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, one_mul] at htime
  have ht : b*(k+1) < n*(k+1) := by omega
  let z := flip (b*(k+1)) u ω
  let p := b*(k+1)+j.val+1
  have hp : p ≤ n*(k+1) := by unfold p; omega
  have aux (x : X) : 2 * (column A B w k j.val u b ω x)^2 ≤
      (state A B w ω p x)^2 + (state A B w z p x)^2 := by
    have eq := opposite A B w k j.val x u b ω ht
    unfold err at eq
    rw [probe_neg] at eq
    change state A B w z p x * -probe ω (b*(k+1)) u - (A^j.val * B) x u =
      -(state A B w ω p x * probe ω (b*(k+1)) u - (A^j.val * B) x u) at eq
    have hs : probe ω (b*(k+1)) u ^ 2 = 1 := by
      simp only [probe, dite_eq_left ht]
      split <;> norm_num
    have identity : column A B w k j.val u b ω x =
        (state A B w ω p x + state A B w z p x) / 2 * probe ω (b*(k+1)) u := by
      change state A B w ω p x * probe ω (b*(k+1)) u - (A^j.val * B) x u = _
      linarith only [eq]
    rw [identity, mul_pow, hs, mul_one]
    linarith only [sq_nonneg (state A B w ω p x - state A B w z p x)]
  have hh := sum_le_sum (s := univ) fun x _ => aux x
  rw [← mul_sum, sum_add_distrib] at hh
  have hw := h ω p hp
  have hz := h z p hp
  unfold energy at hw hz ⊢
  linarith only [hw,hz,hh]

theorem unbiased (hn : 0 < n) (j : Fin (k+1)) (x : X) (u : U) :
    (∑ ω, estimate A B w n k j.val ω x u) / Fintype.card (Cube (n*(k+1)) U) =
      (A^j.val * B) x u := by
  have hz (b : ℕ) (hb : b ∈ range n) :
      ∑ ω : Cube (n*(k+1)) U, err A B w k j.val x u b ω = 0 := by
    obtain ⟨e,h,_⟩ := reflected_col A B w j u b (mem_range.mp hb)
    have h' (ω : Cube (n*(k+1)) U) :
        err A B w k j.val x u b (e ω) = -err A B w k j.val x u b ω := congrFun (h ω) x
    have aux := Equiv.sum_comp e (err A B w k j.val x u b)
    simp only [h', sum_neg_distrib] at aux
    linarith only [aux]
  have he := sum_eq_zero hz
  rw [sum_comm] at he
  simp only [centered A B w hn, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul] at he
  have pos : 0 < (Fintype.card (Cube (n*(k+1)) U) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_iff pos.ne', mul_comm ((A^j.val * B) x u)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))

open scoped Matrix.Norms.Frobenius

omit [DecidableEq X] [DecidableEq U] in
theorem norm_sq (M : Matrix X U ℝ) : ‖M‖^2 = ∑ u, ∑ x, M x u ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact sum_comm

omit [DecidableEq U] in
theorem column_energy (hn : 0 < n) (j : ℕ) (ω : Cube (n*(k+1)) U) :
    ∑ u, energy (∑ b ∈ range n, column A B w k j u b ω) =
      (n : ℝ)^2 * ‖estimate A B w n k j ω - A^j * B‖^2 := by
  rw [norm_sq, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [energy, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_apply, column, centered A B w hn, mul_pow, Matrix.sub_apply]

/-- Lemma 8.2 in Frobenius norm under fixed disturbances. R bounds the
squared Euclidean state norm. In particular R = 4 d γ² yields an exponent
1/2 - n ε² / (16 d² γ²), where d is the input dimension. -/
theorem moment_tail [Nonempty U] (hn : 0 < n) (hR : 0 < R) (hε : 0 < ε)
    (h : ∀ ω : Cube (n*(k+1)) U, ∀ p ≤ n*(k+1), energy (state A B w ω p) ≤ R) :
    (↑(#{ω : Cube (n*(k+1)) U | ∃ j : Fin (k+1),
      ε < ‖estimate A B w n k j.val ω - A^j.val * B‖}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤
        Fintype.card (Fin (k+1) × U) * exp (1/2 - n * ε^2 / (4 * Fintype.card U * R)) := by
  have hd : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpn : 0 < (n : ℝ) := by exact_mod_cast hn
  let D := (n : ℝ)^2 * ε^2 / Fintype.card U
  have hex : n * ε^2 / (4 * Fintype.card U * R) = D / (4 * n * R) := by
    unfold D
    field_simp
  rw [hex]
  refine vector_tail (fun i : Fin (k+1) × U => column A B w k i.1.val i.2)
    (fun i => reflected_col A B w i.1 i.2) hR (fun i => bound_col A B w h i.1 i.2) hn D _ ?_
  intro ω hω
  obtain ⟨j,hj⟩ := (mem_filter.mp hω).2
  by_contra! small
  have hs := sum_le_sum (s := univ) fun u _ => (small (j,u)).le
  change (∑ u, energy (∑ b ∈ range n, column A B w k j.val u b ω)) ≤ ∑ _u : U, D at hs
  rw [column_energy A B w hn, sum_const, card_univ, nsmul_eq_mul] at hs
  unfold D at hs
  rw [mul_div_cancel₀ _ hd.ne'] at hs
  exact (not_lt.mpr hs) (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hj hε.le (by decide))
    (pow_pos hpn _))

omit [DecidableEq U] in
theorem probe_norm (ω : Cube T U) (t : ℕ) (ht : t < T) :
    ‖WithLp.toLp 2 (probe ω t)‖ = √(Fintype.card U : ℝ) := by
  have sq (u : U) : (probe ω t u)^2 = 1 := by
    simp only [probe, dite_eq_left ht]
    split <;> norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  change ∑ u, (probe ω t u)^2 = _
  simp [sq]

/-- The Euclidean gain hypothesis used by the book supplies the energy
bound in moment_tail. The input map is nonexpansive and noise has norm
at most one at every step. -/
theorem state_energy [Nonempty U] {γ : ℝ}
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < T, ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (ω : Cube T U) (p : ℕ) (hp : p ≤ T) :
    energy (state A B w ω p) ≤ 4 * Fintype.card U * γ^2 := by
  let y (t : ℕ) := WithLp.toLp 2 (state A B w ω t)
  have hstep (t : ℕ) (ht : t < p) :
      ‖y (t+1) - A.toEuclideanLin (y t)‖ ≤ 2 * √(Fintype.card U : ℝ) := by
    have eq : y (t+1) - A.toEuclideanLin (y t) =
        B.toEuclideanLin (WithLp.toLp 2 (probe ω t)) + WithLp.toLp 2 (w t) := by
      change WithLp.toLp 2 (state A B w ω (t+1)) -
          WithLp.toLp 2 (A *ᵥ state A B w ω t) =
        WithLp.toLp 2 (B *ᵥ probe ω t) + WithLp.toLp 2 (w t)
      rw [state, WithLp.toLp_add, WithLp.toLp_add, add_assoc, add_sub_cancel_left]
    rw [eq, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hb _).trans
      (probe_norm ω t (ht.trans_le hp)).le) ((hw t (ht.trans_le hp)).trans ?_))
    rw [Real.one_le_sqrt]
    exact_mod_cast (Fintype.card_pos (α := U))
  have bound := gain p hp _ (by positivity) y (WithLp.toLp_zero 2) hstep
  have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  exact sq.trans_eq (by ring)

theorem stable_moment_tail [Nonempty U] {γ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hε : 0 < ε)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1) :
    (↑(#{ω : Cube (n*(k+1)) U | ∃ j : Fin (k+1),
      ε < ‖estimate A B w n k j.val ω - A^j.val * B‖}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤
        Fintype.card (Fin (k+1) × U) * exp (1/2 - n * ε^2 / (16 * (Fintype.card U : ℝ)^2 * γ^2)) := by
  have hd : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := moment_tail A B w hn (R := 4 * Fintype.card U * γ^2) (by positivity) hε
    (state_energy A B w gain hb hw)
  rwa [show 16 * (Fintype.card U : ℝ)^2 * γ^2 =
    4 * Fintype.card U * (4 * Fintype.card U * γ^2) by ring]

/-- Explicit sample size for the simultaneous moment guarantee. Here n
is the block count. The experiment uses n(k+1) controls. -/
theorem moment_accuracy [Nonempty U] {γ δ : ℝ}
    (hn : 0 < n) (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (budget : 16 * (Fintype.card U : ℝ)^2 * γ^2 / ε^2 *
      (1/2 + log (((k : ℝ)+1) * Fintype.card U / δ)) ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ∃ j : Fin (k+1),
      ε < ‖estimate A B w n k j.val ω - A^j.val * B‖}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤ δ := by
  have hd : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (stable_moment_tail A B w hn hγ hε gain hb hw).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_succ]
  have aux : 1/2 + log (((k : ℝ)+1) * Fintype.card U / δ) ≤
      n * ε^2 / (16 * (Fintype.card U : ℝ)^2 * γ^2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at budget
    exact (mul_comm _ _).le.trans budget
  rw [← le_div_iff₀' (by positivity), ← Real.le_log_iff_exp_le (by positivity),
    ← inv_div (((k : ℝ)+1) * Fintype.card U) δ, Real.log_inv]
  linarith only [aux]

end

end LeanOptimization.OnlineControl.Concentration
