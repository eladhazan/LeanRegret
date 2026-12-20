module

public import LeanOptimization.FirstOrder.Projected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed

/-!
# Stabilizing feedback from open-loop trajectories

Hazan and Singh, *Introduction to Online Control*, Theorem 4.1, Fact 4.2,
and Theorem 4.3.
A finite prefix of one converging trajectory from each orthonormal basis
vector gives a strict block inequality. Its feasible points produce a
single linear feedback via a change of coordinates.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Stabilization

open Finset Filter Topology
open scoped RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]

/-- Stabilizability in the absence of disturbances. Initial states can use
completely different input sequences. -/
def Stabilizable (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] E) : Prop :=
  ∀ s : E, ∃ (x : ℕ → E) (u : ℕ → F),
    x 0 = s ∧ (∀ t, x (t + 1) = A (x t) + B (u t)) ∧ Tendsto x atTop (𝓝 0)

/-- The two matrix inequalities of Theorem 4.3 tested on arbitrary vectors. -/
structure Certificate (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] E)
    (P : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] F) : Prop where
  symm : ∀ a b, ⟪a, P b⟫ = ⟪b, P a⟫
  lower : ∀ a, ‖a‖ ^ 2 ≤ ⟪a, P a⟫
  block : ∀ a b, a ≠ 0 ∨ b ≠ 0 →
    0 < ⟪a, P a⟫ + 2 * ⟪b, A (P a) + B (L a)⟫ + ⟪b, P b⟫

variable {ι : Type*} [Fintype ι]

/-- Sum of outer products, with time and basis indices. -/
def gram (N : ℕ) (X : ℕ → ι → E) (Y : ℕ → ι → F) : E →ₗ[ℝ] F where
  toFun a := ∑ t ∈ range N, ∑ i, ⟪X t i, a⟫ • Y t i
  map_add' a b := by simp [inner_add_right, add_smul, sum_add_distrib]
  map_smul' c a := by simp [real_inner_smul_right, mul_smul, Finset.smul_sum]

theorem inner_gram (N : ℕ) (X Y : ℕ → ι → E) (a b : E) :
    ⟪b, gram N X Y a⟫ = ∑ t ∈ range N, ∑ i, ⟪X t i, a⟫ * ⟪Y t i, b⟫ := by
  simp [gram, inner_sum, real_inner_smul_right, real_inner_comm b]

variable {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] E}

/-- A finite set of trajectories with small total terminal energy is enough.
Telescoping leaves a sum of squares and the initial minus terminal energy. -/
theorem certificate_of_trajectories
    (e : OrthonormalBasis ι ℝ E) (X : ℕ → ι → E) (U : ℕ → ι → F)
    (init : ∀ i, X 0 i = e i)
    (dyn : ∀ t i, X (t + 1) i = A (X t i) + B (U t i))
    {N : ℕ} (hN : 0 < N) (small : ∑ i, ‖X N i‖ ^ 2 < 1) :
    Certificate A B (gram N X X) (gram N X U) := by
  let Q (a : E) (t : ℕ) := ∑ i, ⟪X t i, a⟫ ^ 2
  have z (a : E) : Q a 0 = ‖a‖ ^ 2 := by
    simpa only [Q, init] using e.sum_sq_inner_right a
  have valQ (a : E) : ⟪a, gram N X X a⟫ = ∑ t ∈ range N, Q a t := by
    simp only [inner_gram, Q, sq]
  have lower (a : E) : ‖a‖ ^ 2 ≤ ⟪a, gram N X X a⟫ := by
    rw [valQ, ← z a]
    exact single_le_sum (f := Q a) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (mem_range.mpr hN)
  refine ⟨fun a b => ?_, lower, fun a b hab => ?_⟩
  · simp only [inner_gram, mul_comm]
  by_cases hb : b = 0
  · subst b
    simpa using (sq_pos_of_pos (norm_pos_iff.mpr (hab.resolve_right (not_not.mpr rfl)))).trans_le
      (lower a)
  have last : Q b N < ‖b‖ ^ 2 := by
    calc
      _ ≤ ∑ i, ‖X N i‖ ^ 2 * ‖b‖ ^ 2 := by
        apply sum_le_sum
        intro i _
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
      _ < _ := by
        rw [← sum_mul]
        exact mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hb)) small
  have shifted : A (gram N X X a) + B (gram N X U a) =
      gram N X (fun t => X (t + 1)) a := by
    simp only [gram, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      ← sum_add_distrib, ← smul_add, dyn]
  rw [shifted, valQ, valQ, inner_gram]
  have hs : 0 ≤ ∑ t ∈ range N, ∑ i, (⟪X t i, a⟫ + ⟪X (t + 1) i, b⟫) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum] at hs
  have tel := sum_range_sub (Q b) N
  rw [sum_sub_distrib, z] at tel
  unfold Q at *
  linarith only [last, tel, hs]

variable [FiniteDimensional ℝ E]

/-- Construct the LMI witness directly from convergent open-loop trajectories. -/
theorem Stabilizable.certificate (h : Stabilizable A B) :
    ∃ P L, Certificate A B P L := by
  classical
  unfold Stabilizable at h
  choose x u init dyn conv using h
  let e := stdOrthonormalBasis ℝ E
  let X := fun (t : ℕ) i => x (e i) t
  let U := fun (t : ℕ) i => u (e i) t
  have limit : Tendsto (fun t => ∑ i, ‖X t i‖ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ => (conv (e i)).norm.pow 2)
  obtain ⟨N, hN, hsmall⟩ := ((eventually_gt_atTop 0).and
    (limit.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨_, _, certificate_of_trajectories e X U (fun i => init _) (fun t i => dyn _ t)
    hN hsmall⟩

/-- Power stability formulated on all initial states. -/
def PowerStable (M : E →ₗ[ℝ] E) : Prop :=
  ∀ a, Tendsto (fun n : ℕ => (M ^ n) a) atTop (𝓝 0)

/-- A strict Lyapunov decrease on every nonzero vector forces convergence.
A subsequence of the bounded trajectory has a limit. Both that point and
its successor have the same energy, so the limit must be zero. -/
theorem tendsto_zero_of_decrease (C P : E →ₗ[ℝ] E)
    (lower : ∀ a, ‖a‖ ^ 2 ≤ ⟪a, P a⟫)
    (decrease : ∀ a, a ≠ 0 → ⟪C a, P (C a)⟫ < ⟪a, P a⟫)
    (x : ℕ → E) (step : ∀ n, x (n + 1) = C (x n)) : Tendsto x atTop (𝓝 0) := by
  let Q (a : E) := ⟪a, P a⟫
  have hQ : Continuous Q := continuous_id.inner P.continuous_of_finiteDimensional
  have anti : Antitone (fun n => Q (x n)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [step]
    by_cases h : x n = 0
    · simp [h]
    exact (decrease _ h).le
  have limit := tendsto_atTop_ciInf anti
    (show BddBelow (Set.range (fun n => Q (x n))) from
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (sq_nonneg _).trans (lower (x n))⟩)
  have bound (n : ℕ) : x n ∈ Metric.closedBall (0 : E) (Q (x 0) + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn : ‖x n‖ ^ 2 ≤ Q (x 0) := (lower _).trans (anti (Nat.zero_le n))
    nlinarith [sq_nonneg (‖x n‖ - 1)]
  obtain ⟨a, _, φ, hφ, ha⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have limit₁ : Q a = ⨅ n, Q (x n) :=
    tendsto_nhds_unique ((hQ.tendsto _).comp ha) (limit.comp hφ.tendsto_atTop)
  have limit₂ : Q (C a) = ⨅ n, Q (x n) := by
    have hs := limit.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    simp only [Function.comp_def, step] at hs
    exact tendsto_nhds_unique
      (((hQ.comp C.continuous_of_finiteDimensional).tendsto _).comp ha) hs
  have hzero : a = 0 := by
    by_contra h
    exact (decrease _ h).ne (limit₂.trans limit₁.symm)
  rw [← limit₁, hzero, show Q 0 = 0 by simp [Q]] at limit
  have root : Tendsto (fun n => Real.sqrt (Q (x n))) atTop (𝓝 0) := by
    simpa using limit.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds root
    (fun _ => norm_nonneg _) fun n => ?_
  exact (Real.sqrt_sq (norm_nonneg (x n))).symm.le.trans (Real.sqrt_le_sqrt (lower _))

variable {P : E →ₗ[ℝ] E} {L : E →ₗ[ℝ] F}

/-- Every feasible state block has an inverse. -/
theorem Certificate.bijective (h : Certificate A B P L) : Function.Bijective P := by
  have inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx'
    have pos := (sq_pos_of_pos (norm_pos_iff.mpr hx')).trans_le (h.lower x)
    simp [hx] at pos
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- The synthesis part of Theorem 4.3. In coordinates given by the inverse
state block, testing the LMI at the state and its negated successor gives
a strict Lyapunov decrease. -/
theorem Certificate.synthesize (h : Certificate A B P L) :
    PowerStable (A + B.comp (L.comp (LinearEquiv.ofBijective P h.bijective).symm.toLinearMap)) := by
  let T := (LinearEquiv.ofBijective P h.bijective).symm.toLinearMap
  have inv (a : E) : P (T a) = a := (LinearEquiv.ofBijective P h.bijective).apply_symm_apply _
  let M := A + B.comp (L.comp T)
  let C := T.comp (A.comp P + B.comp L)
  have dec (a : E) (ha : a ≠ 0) : ⟪C a, P (C a)⟫ < ⟪a, P a⟫ := by
    have key : A (P a) + B (L a) = P (C a) := (inv _).symm
    have pos := h.block a (-(C a)) (Or.inl ha)
    rw [key, map_neg, inner_neg_left, inner_neg_left, inner_neg_right] at pos
    linarith only [pos]
  intro a
  let x (n : ℕ) := (M ^ n) a
  have step (n : ℕ) : T (x (n + 1)) = C (T (x n)) := by
    simp only [x, pow_succ', Module.End.mul_apply, C, LinearMap.comp_apply,
      LinearMap.add_apply, inv]
    rfl
  have conv := tendsto_zero_of_decrease C P h.lower dec (fun n => T (x n)) step
  have back := (P.continuous_of_finiteDimensional.tendsto _).comp conv
  simp only [Function.comp_def, inv, map_zero] at back
  exact back

omit [FiniteDimensional ℝ E] in
/-- A stable linear feedback gives one admissible control sequence from each state. -/
theorem stabilizable_of_powerStable {K : E →ₗ[ℝ] F}
    (h : PowerStable (A + B.comp K)) : Stabilizable A B := by
  intro a
  let x (n : ℕ) := ((A + B.comp K) ^ n) a
  refine ⟨x, fun n => K (x n), ?_, fun n => ?_, h a⟩
  · simp [x]
  · rw [show x (n + 1) = (A + B.comp K) (x n) by
          simp only [x, pow_succ', Module.End.mul_apply]]
    rfl

/-- Equivalence of open-loop stabilizability and the LMI. -/
theorem stabilizable_iff_certificate :
    Stabilizable A B ↔ ∃ P L, Certificate A B P L := by
  refine ⟨Stabilizable.certificate, ?_⟩
  rintro ⟨P, L, h⟩
  exact stabilizable_of_powerStable h.synthesize

/-- Both directions of Theorem 4.1 in terms of pointwise power stability. -/
theorem stabilizable_iff_powerStable :
    Stabilizable A B ↔ ∃ K : E →ₗ[ℝ] F, PowerStable (A + B.comp K) := by
  constructor
  · intro h
    obtain ⟨P, L, hc⟩ := h.certificate
    exact ⟨_, hc.synthesize⟩
  · rintro ⟨K, h⟩
    exact stabilizable_of_powerStable h

section SpectralRadius

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

/-- Powers dominate the corresponding powers of the spectral radius. -/
theorem radius_pow_le (M : D) {n : ℕ} (hn : 0 < n) :
    spectralRadius ℂ M ^ n ≤ ENNReal.ofReal ‖M ^ n‖ := by
  rw [ofReal_norm, enorm_eq_nnnorm]
  exact (spectrum.spectralRadius_pow_le M n hn.ne').trans (spectralRadius_le_nnnorm _)

/-- Fact 4.2, for any unital complex Banach algebra. The forward direction
uses Gelfand's formula to obtain an eventual geometric upper bound. -/
theorem radius_lt_one_iff (M : D) :
    spectralRadius ℂ M < 1 ↔ Tendsto (fun n : ℕ => M ^ n) atTop (𝓝 0) := by
  constructor
  · intro h
    have fin := (h.trans_le le_top).ne
    have lt : (spectralRadius ℂ M).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr h
    obtain ⟨c, h₁, h₂⟩ := exists_between lt
    have pos := ENNReal.toReal_nonneg.trans h₁.le
    have lim := (ENNReal.tendsto_toReal fin).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one pos h₂)
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [lim.eventually (gt_mem_nhds h₁), eventually_gt_atTop 0] with n hn hn'
    simp only [Function.comp_apply, one_div,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at hn
    have hb := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn.le n
    rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn'.ne'] at hb
  · intro h
    have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ‖M ^ n‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto _).comp h.norm
    apply ENNReal.tendsto_pow_atTop_nhds_zero_iff.mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall (fun _ => zero_le)) ((eventually_gt_atTop 0).mono
        fun _ hn => radius_pow_le M hn)

/-- The divergent case of Fact 4.2. -/
theorem norm_pow_tendsto_atTop {M : D} (h : 1 < spectralRadius ℂ M) :
    Tendsto (fun n : ℕ => ‖M ^ n‖) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  have lim := ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr h
  filter_upwards [lim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r))),
    eventually_gt_atTop 0] with n hn hn'
  exact le_of_not_gt fun bad =>
    (not_lt_of_ge ((radius_pow_le M hn').trans (ENNReal.ofReal_le_ofReal bad.le))) hn

end SpectralRadius

open scoped Matrix.Norms.Operator

variable [DecidableEq ι]

/-- A real matrix is considered over the complex numbers when computing
its spectral radius, so nonreal eigenvalues are included. -/
def rhoMatrix (M : Matrix ι ι ℝ) := spectralRadius ℂ (M.map Complex.ofRealHom)

/-- Fact 4.2 for real square matrices. -/
theorem rhoMatrix_lt_one_iff (M : Matrix ι ι ℝ) :
    rhoMatrix M < 1 ↔ Tendsto (fun n : ℕ => M ^ n) atTop (𝓝 0) := by
  unfold rhoMatrix
  rw [radius_lt_one_iff]
  simp only [← Matrix.map_pow]
  constructor
  · intro h
    have c : Continuous (fun m : Matrix ι ι ℂ => m.map Complex.re) :=
      continuous_id.matrix_map Complex.continuous_re
    simpa [Function.comp_def, Matrix.map_map, show (Complex.re ∘ Complex.ofRealHom) = id by
      ext; simp] using (c.tendsto _).comp h
  · intro h
    have c : Continuous (fun m : Matrix ι ι ℝ => m.map Complex.ofRealHom) :=
      continuous_id.matrix_map Complex.continuous_ofReal
    simpa [Function.comp_def] using! (c.tendsto _).comp h

/-- The divergent case of Fact 4.2 for real matrices in the operator norm. -/
theorem rhoMatrix_gt_one {M : Matrix ι ι ℝ} (h : 1 < rhoMatrix M) :
    Tendsto (fun n : ℕ => ‖M ^ n‖) atTop atTop := by
  unfold rhoMatrix at h
  have eq (r : ℝ) : ‖Complex.ofRealHom r‖₊ = ‖r‖₊ := Complex.nnnorm_real r
  simpa only [← Matrix.map_pow, Matrix.linfty_opNorm_def, Matrix.map_apply, eq] using!
    norm_pow_tendsto_atTop h

/-- Any other norm on the real matrix space can be represented by a linear
identification with a normed space. Even an injective linear map suffices. -/
theorem rhoMatrix_gt_one_any_norm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : Matrix ι ι ℝ} (h : 1 < rhoMatrix M)
    (f : Matrix ι ι ℝ →ₗ[ℝ] G) (hf : Function.Injective f) :
    Tendsto (fun n : ℕ => ‖f (M ^ n)‖) atTop atTop := by
  obtain ⟨_, _, lip⟩ := f.injective_iff_antilipschitz.mp hf
  exact tendsto_norm_atTop_iff_cobounded.mpr (lip.tendsto_cobounded.comp
    (tendsto_norm_atTop_iff_cobounded.mp (rhoMatrix_gt_one h)))

/-- Power stability of an endomorphism is equivalent to convergence of all
entries of its powers in any basis. -/
theorem powerStable_iff_matrix (b : Module.Basis ι ℝ E) (M : E →ₗ[ℝ] E) :
    PowerStable M ↔ Tendsto (fun n : ℕ => LinearMap.toMatrixAlgEquiv b M ^ n) atTop (𝓝 0) := by
  simp only [← map_pow]
  constructor
  · intro h
    refine tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (fun i => ?_))
    simp only [LinearMap.toMatrixAlgEquiv_apply, Matrix.zero_apply]
    simpa only [Function.comp_def, Module.Basis.coord_apply, map_zero] using
      ((b.coord j).continuous_of_finiteDimensional.tendsto _).comp (h (b i))
  · intro h
    have basis (j : ι) : Tendsto (fun n : ℕ => (M ^ n) (b j)) atTop (𝓝 0) := by
      have ht (i : ι) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
      simp only [LinearMap.toMatrixAlgEquiv_apply, Matrix.zero_apply] at ht
      simpa only [b.sum_repr, zero_smul, sum_const_zero] using
        (tendsto_finsetSum univ (fun i _ => (ht i).smul_const (b i)))
    intro a
    have sum := tendsto_finsetSum univ (fun i _ => (basis i).const_smul (b.repr a i))
    simpa only [← map_smul, ← map_sum, b.sum_repr, smul_zero, sum_const_zero] using sum

/-- Spectral radius of a linear map using the complexification of a real
orthonormal coordinate matrix. -/
def rho (M : E →ₗ[ℝ] E) :=
  rhoMatrix (LinearMap.toMatrixAlgEquiv (stdOrthonormalBasis ℝ E).toBasis M)

theorem rho_lt_one_iff (M : E →ₗ[ℝ] E) : rho M < 1 ↔ PowerStable M :=
  (rhoMatrix_lt_one_iff _).trans (powerStable_iff_matrix _ _).symm

/-- Theorem 4.1, including the necessity direction. -/
theorem stabilizable_iff :
    Stabilizable A B ↔ ∃ K : E →ₗ[ℝ] F, rho (A + B.comp K) < 1 := by
  simp only [rho_lt_one_iff, stabilizable_iff_powerStable]

/-- Theorem 4.3, equivalence of strict stability and LMI feasibility. -/
theorem feedback_iff_certificate :
    (∃ K : E →ₗ[ℝ] F, rho (A + B.comp K) < 1) ↔ ∃ P L, Certificate A B P L :=
  stabilizable_iff.symm.trans stabilizable_iff_certificate

/-- Theorem 4.3, the feedback returned by any feasible point. -/
theorem Certificate.rho_lt_one (h : Certificate A B P L) :
    rho (A + B.comp (L.comp (LinearEquiv.ofBijective P h.bijective).symm.toLinearMap)) < 1 :=
  (rho_lt_one_iff _).mpr h.synthesize

end

end LeanOptimization.OnlineControl.Stabilization
