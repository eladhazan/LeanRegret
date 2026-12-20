module

public import LeanOptimization.FirstOrder.Projected
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Matrix Azuma on a finite probability space

Hazan and Singh, *Introduction to Online Control*, Theorem 8.3.
The proof compares the eigenbases before and after an increment. A scalar
exponential bound applied to squared overlaps controls the trace remainder
without any commutation assumption.

For a partial sum H, let F(H) = tr exp(θH), and put v = θ²σ².
The trace comparison bounds (2 − v) F(H+X) by (2 + v) F(H) plus a term
linear in X. This term cancels on each atom of the previous information
partition. For v ≤ 1 the conditional growth factor is at most exp(2v).
The choice θ = ε/(4σ²) gives the stated constant 8.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.MatrixAzuma

open Finset Real
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

private theorem exp_secant {a b : ℝ} (hab : b ≤ a) :
    2 * (exp a - exp b) ≤ (a - b) * (exp a + exp b) := by
  by_cases h : a - b < 2
  · have aux := exp_le_two_add_div_two_sub (sub_nonneg.mpr hab) h
    rw [exp_sub, div_le_div_iff₀ (exp_pos _) (sub_pos.mpr h)] at aux
    linarith only [aux]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (show 0 ≤ exp a + exp b by positivity), exp_pos b]

private theorem exp_taylor (a b : ℝ) :
    2 * exp a ≤ 2 * exp b + 2 * (a - b) * exp b + (a - b) ^ 2 * (exp a + exp b) := by
  have aux : 2 * (a - b) * (exp a - exp b) ≤ (a - b) ^ 2 * (exp a + exp b) := by
    rcases le_total b a with h|h
    · linarith only [mul_le_mul_of_nonneg_left (exp_secant h) (sub_nonneg.mpr h)]
    · linarith only [mul_le_mul_of_nonneg_left (exp_secant h) (sub_nonneg.mpr h)]
  have tangent := add_one_le_exp (b - a)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at tangent
  linarith only [tangent, aux]

/-- The trace of the exponential of a symmetric operator at scale `θ`. -/
def potential {A : E →ₗ[ℝ] E} (h : A.IsSymmetric) (θ : ℝ) :=
  ∑ i, exp (θ * h.eigenvalues rfl i)

/-- Linear term of the trace expansion along `X`. -/
def linearTerm {A : E →ₗ[ℝ] E} (h : A.IsSymmetric) (θ : ℝ) (X : E →ₗ[ℝ] E) :=
  ∑ i, exp (θ * h.eigenvalues rfl i) * ⟪h.eigenvectorBasis rfl i, X (h.eigenvectorBasis rfl i)⟫

variable {A B : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
private theorem pair_bound (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (θ a b : ℝ) (u v : E) (hau : A u = a • u) (hbv : B v = b • v) :
    2 * exp (θ*a) * ⟪u,v⟫ ^ 2 ≤
      2 * exp (θ*b) * ⟪u,v⟫ ^ 2 +
      2 * θ * exp (θ*b) * (⟪v,u⟫ * ⟪u,(A-B) v⟫) +
      θ ^ 2 * exp (θ*a) * ⟪(A-B) u,v⟫ ^ 2 +
      θ ^ 2 * exp (θ*b) * ⟪u,(A-B) v⟫ ^ 2 := by
  rw [(hA.sub hB) u v, real_inner_comm u v]
  have eq : ⟪u,(A-B) v⟫ = (a-b) * ⟪u,v⟫ := by
    rw [LinearMap.sub_apply, inner_sub_right, ← hA u v, hau, hbv,
      real_inner_smul_left, real_inner_smul_right, sub_mul]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right (exp_taylor (θ*a) (θ*b)) (sq_nonneg ⟪u,v⟫)]


/-- Deterministic trace estimate for a bounded, possibly noncommuting increment. -/
theorem trace_step (hA : A.IsSymmetric) (hB : B.IsSymmetric) (θ σ : ℝ)
    (bound : ∀ x : E, ‖x‖ = 1 → ‖(A-B) x‖ ^ 2 ≤ σ ^ 2) :
    (2 - θ ^ 2 * σ ^ 2) * potential hA θ ≤
      (2 + θ ^ 2 * σ ^ 2) * potential hB θ + 2 * θ * linearTerm hB θ (A-B) := by
  let e := hA.eigenvectorBasis rfl
  let f := hB.eigenvectorBasis rfl
  let a := hA.eigenvalues rfl
  let b := hB.eigenvalues rfl
  have raw := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) fun j _ =>
    pair_bound hA hB θ (a i) (b j) (e i) (f j)
      (hA.apply_eigenvectorBasis rfl i) (hB.apply_eigenvectorBasis rfl j))
  simp only [sum_add_distrib] at raw
  have left : (∑ i, ∑ j, 2 * exp (θ * a i) * ⟪e i, f j⟫ ^ 2) = 2 * potential hA θ := by
    simp only [← mul_sum, f.sum_sq_inner_left, e.norm_eq_one, one_pow, mul_one]
    rfl
  have right : (∑ i, ∑ j, 2 * exp (θ * b j) * ⟪e i, f j⟫ ^ 2) = 2 * potential hB θ := by
    rw [sum_comm]
    simp only [← mul_sum, e.sum_sq_inner_right, f.norm_eq_one, one_pow, mul_one]
    rfl
  have mid : (∑ i, ∑ j, 2 * θ * exp (θ * b j) * (⟪f j,e i⟫ * ⟪e i,(A-B) (f j)⟫)) =
      2 * θ * linearTerm hB θ (A-B) := by
    rw [sum_comm]
    simp only [← mul_sum, e.sum_inner_mul_inner]
    simp only [mul_assoc, ← mul_sum]
    rfl
  have qa : (∑ i, ∑ j, θ ^ 2 * exp (θ * a i) * ⟪(A-B) (e i), f j⟫ ^ 2) ≤
      θ ^ 2 * σ ^ 2 * potential hA θ := by
    simp only [← mul_sum, f.sum_sq_inner_left]
    rw [potential, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hb := bound (e i) (e.norm_eq_one _)
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ θ ^ 2 * exp (θ * a i) by positivity)).trans_eq
      (by change _ = θ ^ 2 * σ ^ 2 * exp (θ * a i); ring)
  have qb : (∑ i, ∑ j, θ ^ 2 * exp (θ * b j) * ⟪e i,(A-B) (f j)⟫ ^ 2) ≤
      θ ^ 2 * σ ^ 2 * potential hB θ := by
    rw [sum_comm]
    simp only [← mul_sum, e.sum_sq_inner_right]
    rw [potential, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hb := bound (f j) (f.norm_eq_one _)
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ θ ^ 2 * exp (θ * b j) by positivity)).trans_eq
      (by change _ = θ ^ 2 * σ ^ 2 * exp (θ * b j); ring)
  rw [left, right, mid] at raw
  linarith only [raw, qa, qb]

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

omit [Fintype Ω] in
private theorem sum_linearTerm (h : A.IsSymmetric) (θ : ℝ) (p : Ω → ℝ)
    (X : Ω → E →ₗ[ℝ] E) (s : Finset Ω) :
    ∑ ω ∈ s, p ω * linearTerm h θ (X ω) =
      linearTerm h θ (∑ ω ∈ s, p ω • X ω) := by
  simp only [linearTerm, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun ω _ => ?_))
  ring

private theorem term_congr (h : A.IsSymmetric) (g : B.IsSymmetric) (eq : A = B)
    (θ : ℝ) (X : E →ₗ[ℝ] E) : linearTerm h θ X = linearTerm g θ X := by
  subst B
  rfl

/-- The conditional expectation of the linear part vanishes. The function
`label` names the atoms of the information available before the increment. -/
theorem centered_linearTerm (θ : ℝ) (p : Ω → ℝ) (S X : Ω → E →ₗ[ℝ] E)
    (h : ∀ ω, (S ω).IsSymmetric) (label : Ω → ι)
    (known : ∀ ω ω', label ω = label ω' → S ω = S ω')
    (center : ∀ j, ∑ ω with label ω = j, p ω • X ω = 0) :
    ∑ ω, p ω * linearTerm (h ω) θ (X ω) = 0 := by
  rw [← sum_fiberwise univ label]
  refine sum_eq_zero fun j _ => ?_
  by_cases existsω : ∃ ω, label ω = j
  · obtain ⟨a, ha⟩ := existsω
    calc
      _ = ∑ ω with label ω = j, p ω * linearTerm (h a) θ (X ω) := by
        refine sum_congr rfl fun ω hω => congrArg (p ω * ·) ?_
        exact term_congr _ _ (known _ _ ((mem_filter.mp hω).2.trans ha.symm)) _ _
      _ = 0 := by rw [sum_linearTerm, center]; simp [linearTerm]
  · exact sum_eq_zero fun ω hω => False.elim <| existsω ⟨ω, (mem_filter.mp hω).2⟩

/-- A finite-space matrix martingale with initial value zero. Any indexing of the
partition atoms at each time suffices. Nestedness of the partitions is unnecessary.
The squared-increment bound is the quadratic-form version of `X² ≤ σ² I`. -/
structure Walk (K : ℕ) (σ : ℝ) (p : Ω → ℝ) (label : ℕ → Ω → ι)
    (S : ℕ → Ω → E →ₗ[ℝ] E) : Prop where
  mass : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1
  start : ∀ ω, S 0 ω = 0
  symm : ∀ t ω, (S t ω).IsSymmetric
  known : ∀ t < K, ∀ ω ω', label t ω = label t ω' → S t ω = S t ω'
  center : ∀ t < K, ∀ j, ∑ ω with label t ω = j, p ω • (S (t+1) ω - S t ω) = 0
  bound : ∀ t < K, ∀ ω, 0 < p ω → ∀ x : E, ‖x‖ = 1 →
    ‖(S (t+1) ω - S t ω) x‖ ^ 2 ≤ σ ^ 2

variable {K : ℕ} {σ : ℝ} {p : Ω → ℝ} {label : ℕ → Ω → ι}
    {S : ℕ → Ω → E →ₗ[ℝ] E}

theorem initial_potential (h : A.IsSymmetric) (hA : A = 0) (θ : ℝ) :
    potential h θ = (Module.finrank ℝ E : ℝ) := by
  have zero (i : Fin (Module.finrank ℝ E)) : h.eigenvalues rfl i = 0 := by
    have e := h.apply_eigenvectorBasis rfl i
    have aux : A (h.eigenvectorBasis rfl i) = 0 :=
      congrArg (fun M : E →ₗ[ℝ] E => M (h.eigenvectorBasis rfl i)) hA
    have z : h.eigenvalues rfl i • h.eigenvectorBasis rfl i = 0 := e.symm.trans aux
    exact (smul_eq_zero.mp z).resolve_right (by
      intro he
      have hn := (h.eigenvectorBasis rfl).norm_eq_one i
      rw [he, norm_zero] at hn
      exact zero_ne_one hn)
  simp [potential, zero]

theorem scalar_step {v x y : ℝ} (hn : 0 ≤ v) (hv : v ≤ 1) (hy : 0 ≤ y)
    (h : (2-v) * x ≤ (2+v) * y) : x ≤ exp (2*v) * y := by
  have hpos : 0 < 2-v := by linarith
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hy)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (2*v)) hpos.le)
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hv)]

/-- Exponential moment of the terminal sum. -/
theorem Walk.moment (w : Walk K σ p label S) (θ : ℝ) (small : θ ^ 2 * σ ^ 2 ≤ 1) :
    ∑ ω, p ω * potential (w.symm K ω) θ ≤
      exp ((K : ℝ) * (2 * (θ ^ 2 * σ ^ 2))) * (Module.finrank ℝ E : ℝ) := by
  let v := θ ^ 2 * σ ^ 2
  let m (t : ℕ) := ∑ ω, p ω * potential (w.symm t ω) θ
  have step (t : ℕ) (ht : t < K) : m (t + 1) ≤ exp (2*v) * m t := by
    have center := centered_linearTerm θ p (S t) (fun ω => S (t+1) ω - S t ω)
      (w.symm t) (label t) (w.known t ht) (w.center t ht)
    have nonneg : 0 ≤ m t := by
      exact sum_nonneg fun ω _ => mul_nonneg (w.mass ω) (sum_nonneg fun _ _ => (exp_pos _).le)
    apply scalar_step (v := v) (by unfold v; positivity) small nonneg
    calc
      _ ≤ (2+v) * m t + (2*θ) * ∑ ω, p ω *
          linearTerm (w.symm t ω) θ (S (t+1) ω - S t ω) := by
        simp only [m, mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro ω _
        rcases (w.mass ω).eq_or_lt with hω|hω
        · simp [← hω]
        have pt := trace_step (w.symm (t+1) ω) (w.symm t ω) θ σ (w.bound t ht ω hω)
        unfold v
        linarith only [mul_le_mul_of_nonneg_left pt hω.le]
      _ = _ := by rw [center]; ring
  suffices goal : ∀ t ≤ K, m t ≤ exp ((t : ℝ) * (2*v)) * (Module.finrank ℝ E : ℝ) from
    goal K le_rfl
  intro t ht
  induction t with
  | zero =>
    simp only [m, fun ω => initial_potential (w.symm 0 ω) (w.start ω) θ, ← sum_mul, w.total,
      Nat.cast_zero, zero_mul, exp_zero, one_mul, le_refl]
  | succ t ih =>
    refine (step t ht).trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht))
      (exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← exp_add, Nat.cast_succ, add_mul, one_mul, add_comm (2 * v)]

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem Walk.displacement (w : Walk K σ p label S) (hσ : 0 < σ)
    (ω : Ω) (hω : 0 < p ω) (u : E) (hu : ‖u‖ = 1) :
    ‖S K ω u‖ ≤ (K : ℝ) * σ := by
  have telescopes := sum_range_sub (fun n => S n ω u) K
  rw [w.start, LinearMap.zero_apply, sub_zero] at telescopes
  rw [← telescopes]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ range K, σ := by
      apply sum_le_sum
      intro t ht
      have h := w.bound t (mem_range.mp ht) ω hω u hu
      rw [LinearMap.sub_apply] at h
      nlinarith only [h, hσ]
    _ = _ := by simp

/-- At least one real eigenvalue reaches the threshold. For a symmetric
operator in positive dimension this is the upper-tail event for `λ_max`. -/
def Reaches (A : E →ₗ[ℝ] E) (r : ℝ) : Prop :=
  ∃ a : ℝ, Module.End.HasEigenvalue A a ∧ r ≤ a

theorem reaches_iff (h : A.IsSymmetric) (r : ℝ) :
    Reaches A r ↔ ∃ i, r ≤ h.eigenvalues rfl i := by
  constructor
  · rintro ⟨a, ha, hle⟩
    obtain ⟨i, hi⟩ := h.exists_eigenvalues_eq rfl ha
    exact ⟨i, hle.trans_eq hi.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, h.hasEigenvalue_eigenvalues rfl i, hi⟩

omit [Fintype ι] in
private theorem Walk.threshold (w : Walk K σ p label S) (hK : 0 < K) (hσ : 0 < σ)
    {ε : ℝ} {ω : Ω} (hω : 0 < p ω) (hit : Reaches (S K ω) (K * ε)) : ε ≤ σ := by
  obtain ⟨i, hi⟩ := (reaches_iff (w.symm K ω) _).mp hit
  let h := w.symm K ω
  have hv := w.displacement hσ ω hω _ ((h.eigenvectorBasis rfl).norm_eq_one i)
  rw [h.apply_eigenvectorBasis rfl i, norm_smul, OrthonormalBasis.norm_eq_one, mul_one] at hv
  apply (mul_le_mul_iff_right₀ (show 0 < (K : ℝ) by exact_mod_cast hK)).mp
  exact hi.trans ((le_abs_self _).trans hv)

omit [Fintype ι] in
private theorem exponential_markov (w : Walk K σ p label S) (r θ : ℝ)
    (hθ : 0 ≤ θ) (s : Finset Ω) (hs : ∀ ω ∈ s, Reaches (S K ω) r) :
    (∑ ω ∈ s, p ω) * exp (θ * r) ≤ ∑ ω, p ω * potential (w.symm K ω) θ := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun ω _ _ => mul_nonneg (w.mass ω) (sum_nonneg fun _ _ => (exp_pos _).le)))
  refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (w.mass ω)
  obtain ⟨i, hi⟩ := (reaches_iff (w.symm K ω) _).mp (hs ω hω)
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hθ)).trans
    (single_le_sum (f := fun j => exp (θ * (w.symm K ω).eigenvalues rfl j))
      (fun _ _ => (exp_pos _).le) (mem_univ i))

open scoped Classical in
/-- Theorem 8.3 on finite probability spaces. `S K` is the terminal sum,
so the threshold on the average is exactly `ε`. -/
theorem matrix_azuma (w : Walk K σ p label S) (hK : 0 < K) (hσ : 0 < σ)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ ω with Reaches (S K ω) (K * ε), p ω) ≤
      (Module.finrank ℝ E : ℝ) * exp (-(K : ℝ) * ε ^ 2 / (8 * σ ^ 2)) := by
  by_cases h : ε ≤ σ
  · let θ := ε / (4 * σ ^ 2)
    have small : θ ^ 2 * σ ^ 2 ≤ 1 := by
      calc
        _ = ε ^ 2 / (16 * σ ^ 2) := by unfold θ; field_simp; ring
        _ ≤ 1 := by
          rw [div_le_iff₀ (by positivity : 0 < 16 * σ ^ 2)]
          nlinarith [sq_nonneg σ]
    have prob := exponential_markov w (K * ε) θ (by unfold θ; positivity)
      (univ.filter fun ω => Reaches (S K ω) (K * ε)) (fun _ ha => (mem_filter.mp ha).2)
    apply le_of_mul_le_mul_right _ (exp_pos (θ * (K * ε)))
    refine (prob.trans (w.moment θ small)).trans_eq ?_
    rw [mul_assoc, ← exp_add, mul_comm (exp _)]
    congr 2
    unfold θ
    field_simp
    ring
  · have zero : (∑ ω with Reaches (S K ω) (K * ε), p ω) = 0 := by
      refine sum_eq_zero fun ω hω => le_antisymm (le_of_not_gt ?_) (w.mass ω)
      exact fun hpos => h (w.threshold hK hσ hpos (mem_filter.mp hω).2)
    rw [zero]
    positivity

end

end LeanOptimization.OnlineControl.MatrixAzuma
