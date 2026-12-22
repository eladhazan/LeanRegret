module

public import LeanOptimization.FirstOrder.Projected
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The finite-horizon regulator and its estimation dual

Hazan and Singh, *Introduction to Online Control*, Chapters 5 and 10.
Matrices are represented by linear maps and bilinear forms. Time is indexed
by the number of stages left. The noise is drawn afresh from the same law at
each transition. Costs are evaluated by iterated integration.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Quadratic

/-- Section 5.3.1. Clearing the scalar denominator is reversible for S ≥ 0.
    The quadratic coefficient is B², so the equation is linear if B = 0. -/
theorem scalar_dare (A B Q R S : ℝ)
    (hr : 0 < R) (hs : 0 ≤ S) :
    S = Q + A^2*S - (A*B*S)^2 / (R+B^2*S) ↔
      B^2*S^2 + (R*(1-A^2)-B^2*Q)*S - Q*R = 0 := by
  have h : 0 < R+B^2*S := add_pos_of_pos_of_nonneg hr (mul_nonneg (sq_nonneg B) hs)
  rw [eq_sub_iff_add_eq, add_comm S, ← eq_sub_iff_add_eq, div_eq_iff h.ne', ← sub_eq_zero]
  ring_nf

open MeasureTheory

noncomputable section

variable {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- A real bilinear form, with the first argument acted on by the matrix. -/
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] Module.Dual ℝ V

/-- Symmetric positive semidefinite. -/
def PSD (S : Form X) : Prop := (∀ x y, S x y = S y x) ∧ ∀ x, 0 ≤ S x x

/-- Symmetric positive definite. -/
def PD (R : Form U) : Prop := (∀ u v, R u v = R v u) ∧ ∀ u, u ≠ 0 → 0 < R u u

theorem PD.psd {R : Form U} (h : PD R) : PSD R := by
  refine ⟨h.1, fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  exact (h.2 u hu).le

/-- A positive definite form maps the space bijectively to its dual. -/
theorem PD.bijective [FiniteDimensional ℝ U] {R : Form U} (h : PD R) :
    Function.Bijective R := by
  have inj : Function.Injective R := by
    intro u v eq
    by_contra ne
    have pos := h.2 _ (sub_ne_zero.mpr ne)
    simp [map_sub, eq] at pos
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp inj⟩

variable {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {K : X →ₗ[ℝ] U}
variable {S Q : Form X} {R : Form U}

/-- The normal equation for the feedback gain. -/
def Stationary (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (S : Form X)
    (R : Form U) (K : X →ₗ[ℝ] U) : Prop :=
  ∀ x v, R (K x) v + S (A x + B (K x)) (B v) = 0

/-- Existence follows from positive definiteness of R + Bᵀ S B. -/
theorem gain_exists [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X)
    (B : U →ₗ[ℝ] X) (hs : PSD S) (hr : PD R) :
    ∃ K, Stationary A B S R K := by
  let H : Form U := R + S.compl₁₂ B B
  have hh : PD H := by
    constructor
    · intro u v
      change R u v + S (B u) (B v) = R v u + S (B v) (B u)
      rw [hr.1 u v, hs.1 (B u) (B v)]
    · exact fun u hu => add_pos_of_pos_of_nonneg (hr.2 u hu) (hs.2 (B u))
  let e := LinearEquiv.ofBijective H hh.bijective
  let J := -(S.compl₁₂ A B)
  let K := e.symm.toLinearMap.comp J
  refine ⟨K, fun x v => ?_⟩
  have eq : H (K x) = J x := e.apply_symm_apply (J x)
  have ev := DFunLike.congr_fun eq v
  change R (K x) v + S (B (K x)) (B v) = -S (A x) (B v) at ev
  rw [map_add, LinearMap.add_apply]
  linarith only [ev]

/-- Closed-loop evaluation of the Riccati step. -/
def step (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q S : Form X)
    (R : Form U) (K : X →ₗ[ℝ] U) : Form X :=
  Q + R.compl₁₂ K K + S.compl₁₂ (A + B.comp K) (A + B.comp K)

theorem step_psd (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (K : X →ₗ[ℝ] U)
    (hq : PSD Q) (hs : PSD S) (hr : PSD R) : PSD (step A B Q S R K) := by
  constructor
  · intro x y
    simp only [step, LinearMap.add_apply, LinearMap.compl₁₂_apply]
    rw [hq.1 x y, hr.1 (K x) (K y), hs.1]
  · intro x
    exact add_nonneg (add_nonneg (hq.2 x) (hr.2 (K x))) (hs.2 (A x + B (K x)))

/-- Completing the square for any action, including nonlinear deviations. -/
theorem complete (hq : Form X) (hs : PSD S) (hr : PSD R) (hk : Stationary A B S R K)
    (x : X) (u : U) :
    hq x x + R u u + S (A x + B u) (A x + B u) =
      step A B hq S R K x x + R (u - K x) (u - K x) +
        S (B (u - K x)) (B (u - K x)) := by
  generalize hd : u - K x = d
  have hu : u = K x + d := by rw [← hd]; abel
  rw [hu, map_add B, ← add_assoc (A x)]
  change _ = hq x x + R (K x) (K x) + S (A x + B (K x)) (A x + B (K x)) +
    R d d + S (B d) (B d)
  have cross := hk x d
  simp only [map_add, LinearMap.add_apply] at cross ⊢
  rw [hr.1 d (K x), hs.1 (B d) (A x), hs.1 (B d) (B (K x))]
  linarith only [cross]

/-- Transpose the dynamics and negate the gain in the same square.
Here A, B, L, J denote the transposes of the dynamics, sensor, Kalman gain
and competing gain. The resulting inequality is in every direction x. -/
theorem kalman_covariance_min [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X)
    (B : U →ₗ[ℝ] X) (Q : Form X) (hs : PSD S) (hr : PD R) :
    ∃ L : X →ₗ[ℝ] U,
      (∀ x v, R (L x) v = S (A x - B (L x)) (B v)) ∧
      ∀ (J : X →ₗ[ℝ] U) x,
        Q x x + R (L x) (L x) + S (A x - B (L x)) (A x - B (L x)) ≤
        Q x x + R (J x) (J x) + S (A x - B (J x)) (A x - B (J x)) := by
  obtain ⟨K, hk⟩ := gain_exists A B hs hr
  refine ⟨-K, ?_, ?_⟩
  · intro x v
    simp only [LinearMap.neg_apply, map_neg, sub_neg_eq_add]
    linarith only [hk x v]
  · intro J x
    have h := complete Q hs hr.psd hk x (-(J x))
    have aux : step A B Q S R K x x ≤
        Q x x + R (-J x) (-J x) + S (A x + B (-J x)) (A x + B (-J x)) := by
      rw [h]
      exact le_trans (le_add_of_nonneg_right (hr.psd.2 (-J x - K x)))
        (le_add_of_nonneg_right (hs.2 (B (-J x - K x))))
    simp only [LinearMap.neg_apply, map_neg, neg_neg, sub_neg_eq_add]
    change step A B Q S R K x x ≤ _
    simpa only [map_neg, LinearMap.neg_apply, neg_neg, sub_eq_add_neg] using aux

section Stochastic

variable [MeasurableSpace X] {μ : Measure X}

/-- Coordinate-free moment hypotheses. In finite dimension these say that
the noise has zero mean and finite second moments. -/
structure Centered (μ : Measure X) : Prop where
  linear : ∀ l : Module.Dual ℝ X, Integrable l μ
  mean : ∀ l : Module.Dual ℝ X, ∫ w, l w ∂μ = 0
  square : ∀ P : Form X, Integrable (fun w => P w w) μ

/-- The term ∫ w, S w w is the trace correction from the noise covariance. -/
theorem average_step [IsProbabilityMeasure μ] (h : Centered μ)
    (P : Form X) (z : X) (c : ℝ) :
    Integrable (fun w => P (z + w) (z + w) + c) μ ∧
    (∫ w, P (z + w) (z + w) + c ∂μ) = P z z + (c + ∫ w, P w w ∂μ) := by
  let l : Module.Dual ℝ X := P z + P.flip z
  have expand : (fun w => P (z + w) (z + w) + c) =
      fun w => (P z z + c) + l w + P w w := by
    funext w
    simp only [l, map_add, LinearMap.add_apply, LinearMap.flip_apply]
    ring
  rw [expand]
  have hf := integrable_const (μ := μ) (P z z + c)
  refine ⟨(hf.add (h.linear l)).add (h.square P), ?_⟩
  have hl : Integrable (fun w => P z z + c + l w) μ := hf.add (h.linear l)
  rw [integral_add hl (h.square P), integral_add hf (h.linear l),
    h.mean l, integral_const]
  simp [add_assoc]

/-- With n+1 rounds to go, the policy uses π n on the current state.
Integration is over a fresh noise draw at each Bellman step. -/
def cost (μ : Measure X) (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : Form X) (R : Form U)
    (π : ℕ → X → U) : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => Q x x + R (π n x) (π n x) +
      ∫ w, cost μ A B Q R π n (A x + B (π n x) + w) ∂μ

/-- Only the actual conditional costs of a competing policy must be integrable. -/
def Admissible (μ : Measure X) (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X)
    (Q : Form X) (R : Form U) (π : ℕ → X → U) (T : ℕ) : Prop :=
  ∀ n < T, ∀ x, Integrable (fun w => cost μ A B Q R π n (A x + B (π n x) + w)) μ

/-- Bellman lower bound at any action with equality at the linear feedback. -/
theorem bellman [IsProbabilityMeasure μ] (h : Centered μ) (Q : Form X) (hs : PSD S)
    (hr : PSD R) (hk : Stationary A B S R K) (c : ℝ) (x : X) (u : U) :
    Q x x + R u u + (∫ w, S (A x + B u + w) (A x + B u + w) + c ∂μ) =
      step A B Q S R K x x + (c + ∫ w, S w w ∂μ) +
        R (u - K x) (u - K x) + S (B (u - K x)) (B (u - K x)) := by
  rw [(average_step h S (A x + B u) c).2, ← add_assoc, complete Q hs hr hk]
  ring

omit [MeasurableSpace X] in
/-- One Riccati sequence works simultaneously for all finite horizons.
The form at horizon zero vanishes and the gain at n is used with n+1 stages left. -/
theorem riccati [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X)
    (hq : PSD Q) (hr : PD R) :
    ∃ (P : ℕ → Form X) (G : ℕ → X →ₗ[ℝ] U), P 0 = 0 ∧ ∀ n, PSD (P n) ∧
      Stationary A B (P n) R (G n) ∧ P (n+1) = step A B Q (P n) R (G n) := by
  let gain (p : {S : Form X // PSD S}) := (gain_exists A B p.property hr).choose
  let start : {S : Form X // PSD S} := ⟨0, by simp [PSD]⟩
  let nextForm (p : {S : Form X // PSD S}) : {S : Form X // PSD S} :=
    ⟨step A B Q p.val R (gain p), step_psd A B (gain p) hq p.property hr.psd⟩
  let seq : ℕ → {S : Form X // PSD S} := Nat.rec start (fun _ s => nextForm s)
  exact ⟨fun n => (seq n).val, fun n => gain (seq n), rfl, fun n => ⟨(seq n).property,
    (gain_exists A B (seq n).property hr).choose_spec, rfl⟩⟩

/-- Theorem 5.2. For a fresh centered disturbance with finite second moments,
the finite-horizon optimum is quadratic plus a constant. The same linear
feedback sequence attains it at every state against all admissible policies.
A semidefinite state cost suffices. -/
theorem finite_lqr [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] (h : Centered μ)
    (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (hq : PSD Q) (hr : PD R) :
    ∃ (P : ℕ → Form X) (c : ℕ → ℝ) (G : ℕ → X →ₗ[ℝ] U), ∀ T,
      PSD (P T) ∧ Admissible μ A B Q R (fun n => G n) T ∧
      (∀ x, cost μ A B Q R (fun n => G n) T x = P T x x + c T) ∧
      (∀ π, Admissible μ A B Q R π T → ∀ x, P T x x + c T ≤ cost μ A B Q R π T x) := by
  obtain ⟨P, G, h0, seq⟩ := riccati A B hq hr
  let c (T : ℕ) : ℝ := ∑ n ∈ Finset.range T, ∫ w, P n w w ∂μ
  have offset (n : ℕ) : c (n+1) = c n + ∫ w, P n w w ∂μ := Finset.sum_range_succ _ n
  have val (T : ℕ) (x : X) : cost μ A B Q R (fun n => G n) T x = P T x x + c T := by
    induction T generalizing x with
    | zero => simp [cost, c, h0]
    | succ n ih =>
      obtain ⟨hs, hk, hp⟩ := seq n
      simp only [cost, ih]
      rw [bellman h Q hs hr.psd hk (c n) x (G n x), hp, offset]
      simp
  refine ⟨P, c, G, fun T => ⟨(seq T).1, ?_, val T, ?_⟩⟩
  · intro n _ x
    simp only [val]
    exact (average_step h (P n) _ (c n)).1
  · intro π ok x
    induction T generalizing x with
    | zero => simp [cost, c, h0]
    | succ n ih =>
      obtain ⟨hs, hk, hp⟩ := seq n
      have prev : Admissible μ A B Q R π n := fun i hi => ok i (Nat.lt_succ_of_lt hi)
      let z := A x + B (π n x)
      have cmp := integral_mono (average_step h (P n) z (c n)).1
        (ok n (Nat.lt_succ_self n) x) (fun w => ih prev (z + w))
      rw [cost, hp, offset]
      refine le_trans ?_ (add_le_add le_rfl cmp)
      rw [bellman h Q hs hr.psd hk (c n) x (π n x)]
      exact le_trans (le_add_of_nonneg_right (hr.psd.2 (π n x - G n x)))
        (le_add_of_nonneg_right (hs.2 (B (π n x - G n x))))

end Stochastic

section Regression

/-! Use the inner product of square-integrable random variables for the
least-squares statements. A feature map Y sends coefficients to the
corresponding random variable. Matrix-valued predictions are handled by
their rows, summing squared norms over the output coordinates. -/

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup V] [Module ℝ V]

/-- Lemma 10.4 in an arbitrary real inner product space. Orthogonality of
the two feature families makes their contributions to the improvement add. -/
theorem orthogonal_regression {Y : U →ₗ[ℝ] H} {Z : V →ₗ[ℝ] H} {x : H}
    {a : U} {b : V} (orth : ∀ u v, inner ℝ (Y u) (Z v) = 0)
    (hy : ∀ u, ‖x - Y a‖ ^ 2 ≤ ‖x - Y u‖ ^ 2)
    (hz : ∀ v, ‖x - Z b‖ ^ 2 ≤ ‖x - Z v‖ ^ 2) (u : U) (v : V) :
    ‖x - Y a - Z b‖ ^ 2 ≤ ‖x - Y u - Z v‖ ^ 2 := by
  rw [norm_sub_sq_real (x - Y a), norm_sub_sq_real (x - Y u),
    inner_sub_left, inner_sub_left, orth, orth]
  have h := hz v
  rw [norm_sub_sq_real, norm_sub_sq_real] at h
  linarith only [hy u, h]

/-- The same statement summed over the output rows. -/
theorem orthogonal_regression_rows {ι : Type*} [Fintype ι]
    {Y : U →ₗ[ℝ] H} {Z : V →ₗ[ℝ] H} {x : ι → H}
    {a : ι → U} {b : ι → V} (orth : ∀ u v, inner ℝ (Y u) (Z v) = 0)
    (hy : ∀ u : ι → U, (∑ i, ‖x i - Y (a i)‖ ^ 2) ≤ ∑ i, ‖x i - Y (u i)‖ ^ 2)
    (hz : ∀ v : ι → V, (∑ i, ‖x i - Z (b i)‖ ^ 2) ≤ ∑ i, ‖x i - Z (v i)‖ ^ 2)
    (u : ι → U) (v : ι → V) :
    (∑ i, ‖x i - Y (a i) - Z (b i)‖ ^ 2) ≤ ∑ i, ‖x i - Y (u i) - Z (v i)‖ ^ 2 := by
  have split (c : ι → U) (d : ι → V) :
      (∑ i, ‖x i - Y (c i) - Z (d i)‖ ^ 2) =
      (∑ i, ‖x i - Y (c i)‖ ^ 2) + (∑ i, ‖x i - Z (d i)‖ ^ 2) - ∑ i, ‖x i‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sub_sq_real (x i - Y (c i)), inner_sub_left, orth, norm_sub_sq_real (x i) (Z _)]
    ring
  rw [split, split]
  exact sub_le_sub (add_le_add (hy u) (hz v)) le_rfl

/-- Lemma 10.5, residual orthogonality. No inverse is needed and the feature
family may be linearly dependent. -/
theorem least_squares_iff {Y : U →ₗ[ℝ] H} {x : H} {a : U} :
    (∀ u, ‖x - Y a‖ ^ 2 ≤ ‖x - Y u‖ ^ 2) ↔ ∀ v, inner ℝ (x - Y a) (Y v) = 0 := by
  constructor
  · intro best v
    by_cases h : Y v = 0
    · simp [h]
    have hn : 0 < ‖Y v‖ := norm_pos_iff.mpr h
    let r := inner ℝ (x - Y a) (Y v)
    let t := r / ‖Y v‖ ^ 2
    have cmp := best (a + t • v)
    rw [map_add, map_smul, ← sub_sub, norm_sub_sq_real (x - Y a),
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at cmp
    change r = 0
    have aux : 0 ≤ -2 * (r / ‖Y v‖ ^ 2) * r + (r / ‖Y v‖ ^ 2) ^ 2 * ‖Y v‖ ^ 2 := by
      dsimp [t, r] at cmp ⊢
      linarith only [cmp]
    field_simp at aux
    nlinarith
  · intro orth v
    rw [show x - Y v = x - Y a - Y (v - a) by rw [map_sub]; abel,
      norm_sub_sq_real (x - Y a), orth, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The second moment form of the features. -/
def gram (Y : U →ₗ[ℝ] H) : Form U := (innerₗ H).compl₁₂ Y Y

/-- Invertibility for Lemma 10.5 needs injective features. -/
theorem gram_pd_iff {Y : U →ₗ[ℝ] H} : PD (gram Y) ↔ Function.Injective Y := by
  constructor
  · intro pd a b e
    by_contra ne
    have h : 0 < inner ℝ (Y (a - b)) (Y (a - b)) := pd.2 _ (sub_ne_zero.mpr ne)
    simp [map_sub, e] at h
  · intro inj
    refine ⟨fun u v => real_inner_comm (Y v) (Y u), fun u hu => ?_⟩
    have ne : Y u ≠ 0 := fun eq => hu (inj (eq.trans (map_zero Y).symm))
    change 0 < inner ℝ (Y u) (Y u)
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr ne) 2

/-- Lemma 10.5 with the nonsingularity hypothesis made explicit. The
inverse Gram map is applied to the vector of cross moments. -/
theorem least_squares_solution [FiniteDimensional ℝ U]
    {Y : U →ₗ[ℝ] H} (inj : Function.Injective Y) (x : H) :
    let e := LinearEquiv.ofBijective (gram Y) (gram_pd_iff.mpr inj).bijective
    let a := e.symm (Y.dualMap (innerₗ H x))
    (∀ u, ‖x - Y a‖ ^ 2 ≤ ‖x - Y u‖ ^ 2) ∧
      (∀ v, inner ℝ (x - Y a) (Y v) = 0) := by
  intro e a
  have eq : gram Y a = Y.dualMap (innerₗ H x) := e.apply_symm_apply _
  have h (v : U) : inner ℝ (x - Y a) (Y v) = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact (DFunLike.congr_fun eq v).symm
  exact ⟨least_squares_iff.mpr h, h⟩

end Regression

section Robust

variable {W : Form X}

/-- The maximizing disturbance is D z, where z is the undisturbed next
state. The condition W - S ≻ 0 is strict concavity in the disturbance.
The effective continuation form P is again positive semidefinite. -/
theorem eliminate_disturbance [FiniteDimensional ℝ X] (hs : PSD S)
    (hw : PD (W - S)) :
    ∃ (D : X →ₗ[ℝ] X) (P : Form X), PSD P ∧
      (∀ z y, P z y = S (z + D z) y) ∧
      ∀ z w, S (z + w) (z + w) - W w w =
        P z z - (W - S) (w - D z) (w - D z) := by
  let e := LinearEquiv.ofBijective (W - S) hw.bijective
  let D := e.symm.toLinearMap.comp S
  let P := S + (W - S).compl₁₂ D D
  have solve (z : X) : (W - S) (D z) = S z := e.apply_symm_apply (S z)
  have normal (z y : X) : (W - S) (D z) y = S z y := DFunLike.congr_fun (solve z) y
  refine ⟨D, P, ?_, ?_, ?_⟩
  · constructor
    · intro x y
      change S x y + (W - S) (D x) (D y) = S y x + (W - S) (D y) (D x)
      rw [hs.1 x y, hw.1 (D x) (D y)]
    · exact fun x => add_nonneg (hs.2 x) (hw.psd.2 (D x))
  · intro z y
    change S z y + (W - S) (D z) (D y) = _
    rw [map_add, LinearMap.add_apply, hw.1, normal, hs.1 y (D z)]
  · intro z w
    change _ = (S z z + (W - S) (D z) (D z)) - _
    have diag : (W - S) w w = W w w - S w w := rfl
    have expand (M : Form X) : M (w - D z) (w - D z) =
        M w w - M w (D z) - (M (D z) w - M (D z) (D z)) := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [expand, diag, hw.1 w (D z), normal z w, map_add S,
      LinearMap.add_apply, map_add, map_add, hs.1 w z]
    ring

/-- A simultaneous saddle in the two actions. Even if the controller
deviates, the fixed maximizing strategy remains the comparator. -/
theorem one_stage_saddle [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]
    (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (hq : PSD Q) (hr : PD R)
    (hs : PSD S) (hw : PD (W - S)) :
    ∃ (K : X →ₗ[ℝ] U) (L : X →ₗ[ℝ] X) (P : Form X), PSD P ∧
      (∀ x w, Q x x + R (K x) (K x) - W w w +
        S (A x + B (K x) + w) (A x + B (K x) + w) ≤ P x x) ∧
      (∀ x u, P x x ≤ Q x x + R u u - W (L x) (L x) +
        S (A x + B u + L x) (A x + B u + L x)) := by
  obtain ⟨D, M, hm, hderiv, hgap⟩ := eliminate_disturbance hs hw
  obtain ⟨K, hk⟩ := gain_exists A B hm hr
  let L := D.comp (A + B.comp K)
  refine ⟨K, L, step A B Q M R K, step_psd A B K hq hm hr.psd, ?_, ?_⟩
  · intro x w
    let z := A x + B (K x)
    change Q x x + R (K x) (K x) - W w w + S (z + w) (z + w) ≤
      Q x x + R (K x) (K x) + M z z
    linarith only [hgap z w, hw.psd.2 (w - D z)]
  · intro x u
    have stat : Stationary (A + L) B S R K := by
      intro y v
      rw [LinearMap.add_apply, add_right_comm]
      have eq := hk y v
      rw [hderiv] at eq
      exact eq
    let z := A x + B (K x)
    have iden : S (z + L x) (z + L x) - W (L x) (L x) = M z z := by
      change S (z + D z) (z + D z) - W (D z) (D z) = M z z
      rw [hgap, sub_self, map_zero, sub_zero]
    have opt := complete Q hs hr.psd stat x u
    change Q x x + R u u + S (A x + L x + B u) (A x + L x + B u) =
      Q x x + R (K x) (K x) + S (A x + L x + B (K x)) (A x + L x + B (K x)) +
        R (u - K x) (u - K x) + S (B (u - K x)) (B (u - K x)) at opt
    rw [add_right_comm (A x) (L x) (B u), add_right_comm (A x) (L x) (B (K x))] at opt
    change Q x x + R (K x) (K x) + M z z ≤ _
    dsimp [z] at iden ⊢
    linarith only [iden, opt, hr.psd.2 (u - K x), hs.2 (B (u - K x))]


/-- The robust game. Index n describes the stage with n+1 rounds left.
The book takes W to be γ² times the identity form. -/
def game (A : ℕ → X →ₗ[ℝ] X) (B : ℕ → U →ₗ[ℝ] X) (Q : Form X) (R : Form U)
    (W : Form X) (π : ℕ → X → U) (ψ : ℕ → X → X) : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => Q x x + R (π n x) (π n x) - W (ψ n x) (ψ n x) +
    game A B Q R W π ψ n (A n x + B n (π n x) + ψ n x)

theorem game_congr {F : ℕ → X →ₗ[ℝ] X} {M : ℕ → U →ₗ[ℝ] X}
    {π π' : ℕ → X → U} {ψ ψ' : ℕ → X → X} {n : ℕ}
    (hu : ∀ i < n, π i = π' i) (hw : ∀ i < n, ψ i = ψ' i) (x : X) :
    game F M Q R W π ψ n x = game F M Q R W π' ψ' n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [game, game, hu n (Nat.lt_succ_self _), hw n (Nat.lt_succ_self _)]
    exact congrArg (_ + ·) (ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))
      (fun i hi => hw i (Nat.lt_succ_of_lt hi)) _)

/-- Theorem 5.3 with an explicit solvability certificate. The storage
bounds D dominate the terminal cost at zero rounds. At each stage a
feasible action keeps the penalized cost plus future storage below current
storage. Strict D < W on nonzero states ensures the maximizing steps are
finite. Neither the certificate nor competing policies need to be linear. -/
theorem robust_saddle [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]
    (F : ℕ → X →ₗ[ℝ] X) (M : ℕ → U →ₗ[ℝ] X)
    (hq : PSD Q) (hr : PD R) (symm : ∀ x y, W x y = W y x)
    (D : ℕ → X → ℝ) (T : ℕ)
    (h0 : ∀ x, 0 ≤ D 0 x)
    (strict : ∀ n < T, ∀ w, w ≠ 0 → D n w < W w w)
    (feasible : ∀ n < T, ∀ x, ∃ u, ∀ w, Q x x + R u u - W w w +
      D n (F n x + M n u + w) ≤ D (n+1) x) :
    ∃ (K : ℕ → X →ₗ[ℝ] U) (L : ℕ → X →ₗ[ℝ] X) (P : Form X), PSD P ∧
      (∀ x, P x x ≤ D T x) ∧
      (∀ (ψ : ℕ → X → X) x, game F M Q R W (fun i => K i) ψ T x ≤ P x x) ∧
      (∀ (π : ℕ → X → U) x, P x x ≤ game F M Q R W π (fun i => L i) T x) := by
  induction T with
  | zero =>
    exact ⟨fun _ => 0, fun _ => 0, 0, by simp [PSD], h0,
      fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨K, L, S, hs, bound, upper, lower⟩ :=
      ih (fun i hi => strict i (Nat.lt_succ_of_lt hi))
        (fun i hi => feasible i (Nat.lt_succ_of_lt hi))
    have hw : PD (W - S) := by
      constructor
      · intro x y
        change W x y - S x y = W y x - S y x
        rw [symm, hs.1 x y]
      · exact fun w ne => sub_pos.mpr ((bound w).trans_lt (strict n (Nat.lt_succ_self _) w ne))
    obtain ⟨k, l, P, hp, up, lo⟩ := one_stage_saddle (F n) (M n) hq hr hs hw
    let K' (i : ℕ) := if i = n then k else K i
    let L' (i : ℕ) := if i = n then l else L i
    refine ⟨K', L', P, hp, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨u, h⟩ := feasible n (Nat.lt_succ_self n) x
      exact (lo x u).trans ((add_le_add le_rfl (bound (F n x + M n u + l x))).trans (h (l x)))
    · intro ψ x
      have eq : ∀ i < n, (K' i : X → U) = K i := fun i hi => by simp [K', hi.ne]
      rw [game, show K' n = k by simp [K'], game_congr (π := fun i => K' i)
        (π' := fun i => K i) (ψ' := ψ) eq (fun _ _ => rfl)]
      exact (add_le_add le_rfl (upper ψ _)).trans (up x (ψ n x))
    · intro π x
      have eq : ∀ i < n, (L' i : X → X) = L i := fun i hi => by simp [L', hi.ne]
      rw [game, show L' n = l by simp [L'], game_congr (ψ := fun i => L' i)
        (ψ' := fun i => L i) (π' := π) (fun _ _ => rfl) eq]
      exact (lo x (π n x)).trans (add_le_add le_rfl (lower π _))

end Robust


end
end LeanOptimization.OnlineControl.Quadratic
