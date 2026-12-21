module

public import LeanOptimization.OnlineControl.MatrixAzumaIntegral
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Matrix Azuma for adapted increments

Theorem 8.3. The trace potential and its linear term can be computed
in any orthonormal basis. Continuity of the exponential supplies
measurability even when there is no chosen measurable eigenbasis.
Pulling the predictable exponential through the matrix conditional
expectation kills the linear term.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.MatrixAzuma

open MeasureTheory Real Finset
open scoped RealInnerProductSpace

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : ℕ} {σ ε : ℝ}

private def trOp : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

private lemma trace_sum (A : E →L[ℝ] E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : trOp A = ∑ i, ⟪b i, A (b i)⟫ := by
  classical
  change LinearMap.trace ℝ E A.toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  apply Fintype.sum_congr
  intro i
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply]
  rfl

private lemma exp_eigen {A : E →L[ℝ] E} {x : E} {a : ℝ} (h : A x = a • x) :
    NormedSpace.exp A x = exp a • x := by
  have powers : ∀ n : ℕ, (A ^ n) x = a ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  have hA := (ContinuousLinearMap.apply ℝ E x).hasSum
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A)
  have ha := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) a).smul_const x
  rw [Real.exp_eq_exp_ℝ]
  apply hA.unique
  simpa only [NormedSpace.expSeries_apply_eq, ContinuousLinearMap.apply_apply,
    smul_apply, powers, smul_smul, smul_eq_mul] using ha

private lemma trace_potential {A : E →L[ℝ] E}
    (h : A.toLinearMap.IsSymmetric) (θ : ℝ) :
    potential h θ = trOp (NormedSpace.exp (θ • A)) := by
  rw [trace_sum _ (h.eigenvectorBasis rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hv : A (h.eigenvectorBasis rfl i) = h.eigenvalues rfl i • h.eigenvectorBasis rfl i :=
    h.apply_eigenvectorBasis rfl i
  have he := exp_eigen (A := θ • A) (x := h.eigenvectorBasis rfl i)
    (a := θ * h.eigenvalues rfl i) (by rw [smul_apply, hv, smul_smul])
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
  simp

private lemma trace_linear {A : E →L[ℝ] E}
    (h : A.toLinearMap.IsSymmetric) (θ : ℝ) (X : E →L[ℝ] E) :
    linearTerm h θ X.toLinearMap = trOp (X * NormedSpace.exp (θ • A)) := by
  rw [trace_sum _ (h.eigenvectorBasis rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hv : A (h.eigenvectorBasis rfl i) = h.eigenvalues rfl i • h.eigenvectorBasis rfl i :=
    h.apply_eigenvectorBasis rfl i
  have he := exp_eigen (A := θ • A) (x := h.eigenvectorBasis rfl i)
    (a := θ * h.eigenvalues rfl i) (by rw [smul_apply, hv, smul_smul])
  rw [mul_apply_eq_comp, he, map_smul, inner_smul_right]
  rfl


/-- The tail event is the projection of a closed set of operator and unit
eigenvector pairs. The eigenvalue is the Rayleigh quotient of this vector. -/
private lemma reaches_meas {S : Ω → E →L[ℝ] E} (r : ℝ)
    (sym : ∀ ω, (S ω).toLinearMap.IsSymmetric) (hs : StronglyMeasurable S) :
    MeasurableSet {ω | Reaches (S ω).toLinearMap r} := by
  let U := ↥(Metric.sphere (0 : E) 1)
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let v : (E →L[ℝ] E) × U → E := fun p => p.2.val
  let a : (E →L[ℝ] E) × U → ℝ := fun p => ⟪v p, p.1 (v p)⟫
  have cv : Continuous v := continuous_subtype_val.comp continuous_snd
  have ca : Continuous a := cv.inner (continuous_fst.clm_apply cv)
  let s : Set ((E →L[ℝ] E) × U) := {p | p.1 (v p) = a p • v p ∧ r ≤ a p}
  have cs : IsClosed s := (isClosed_eq (continuous_fst.clm_apply cv)
    (ca.smul cv)).inter (isClosed_le continuous_const ca)
  have cp : IsClosed (Prod.fst '' s) := isClosedMap_fst_of_compactSpace _ cs
  let : MeasurableSpace (E →L[ℝ] E) := borel _
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  suffices {ω | Reaches (S ω).toLinearMap r} = S ⁻¹' (Prod.fst '' s) by
    rw [this]
    exact hs.measurable cp.measurableSet
  ext ω
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (reaches_iff (sym ω) r).mp h
    let x := (sym ω).eigenvectorBasis rfl i
    have hx : ‖x‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    have ha : S ω x = (sym ω).eigenvalues rfl i • x := (sym ω).apply_eigenvectorBasis rfl i
    let u : U := ⟨x, by simpa [Metric.mem_sphere] using hx⟩
    have eq : a (S ω, u) = (sym ω).eigenvalues rfl i := by
      change ⟪x, S ω x⟫ = _
      rw [ha, inner_smul_right, real_inner_self_eq_norm_sq, hx]
      simp
    refine ⟨(S ω, u), ?_, rfl⟩
    change S ω x = a (S ω, u) • x ∧ r ≤ a (S ω, u)
    exact eq.symm ▸ ⟨ha, hi⟩
  · rintro ⟨⟨A, x⟩, ⟨he, hr⟩, h⟩
    change A = S ω at h
    subst A
    refine ⟨a (S ω, x), Module.End.hasEigenvalue_of_hasEigenvector
      (x := x.val) (Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr he, ?_⟩), hr⟩
    have hx : ‖x.val‖ = 1 := by simp
    exact ne_zero_of_norm_ne_zero (by rw [hx]; norm_num)

/-- Applying a continuous function to an essentially bounded random
variable in a finite-dimensional space preserves integrability. -/
private lemma int_continuous {F G : Type*} [NormedAddCommGroup F] [ProperSpace F]
    [NormedAddCommGroup G] {f : Ω → F} {g : F → G} {R : ℝ}
    (hf : StronglyMeasurable f) (hg : Continuous g) (hb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ R) :
    Integrable (fun ω => g (f ω)) μ := by
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound (hg.comp_stronglyMeasurable hf).aestronglyMeasurable C ?_
  exact hb.mono fun ω hw => hc _ (by simpa [Metric.mem_closedBall] using hw)


private lemma exp_cont (θ : ℝ) :
    Continuous (fun A : E →L[ℝ] E => NormedSpace.exp (θ • A)) := by
  have ce : Continuous (NormedSpace.exp : (E →L[ℝ] E) → _) :=
    continuous_iff_continuousAt.mpr fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).continuousAt
  exact ce.comp (continuous_const_smul θ)

private lemma centered_trace {m : MeasurableSpace Ω} {S X : Ω → E →L[ℝ] E} {R : ℝ}
    (hm : m ≤ mΩ) (hs : StronglyMeasurable[m] S) (hx : StronglyMeasurable[mΩ] X)
    (sym : ∀ ω, (S ω).toLinearMap.IsSymmetric)
    (bs : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ R) (bx : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ σ)
    (hz : μ[X | m] =ᵐ[μ] 0) (θ : ℝ) :
    Integrable (fun ω => linearTerm (sym ω) θ (X ω).toLinearMap) μ ∧
    ∫ ω, linearTerm (sym ω) θ (X ω).toLinearMap ∂μ = 0 := by
  let : MeasurableSpace Ω := mΩ
  let F : (E →L[ℝ] E) → E →L[ℝ] E := fun A => NormedSpace.exp (θ • A)
  have hF : Continuous F := exp_cont θ
  have hi : Integrable X μ := Integrable.of_bound hx.aestronglyMeasurable σ bx
  have hprod : Integrable (fun ω => X ω * F (S ω)) μ := by
    apply int_continuous (g := fun p => p.1 * F p.2)
      (hx.prodMk (hs.mono hm)) (continuous_fst.mul (hF.comp continuous_snd)) (R := max σ R)
    filter_upwards [bx, bs] with ω a b
    rw [Prod.norm_def]
    exact max_le_max a b
  have hzero : ∫ ω, X ω * F (S ω) ∂μ = 0 := by
    have hce := condExp_bilin_of_stronglyMeasurable_right
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)) (hF.comp_stronglyMeasurable hs) hprod hi
    rw [← integral_condExp (μ := μ) hm]
    refine (integral_congr_ae hce).trans ?_
    have : (fun ω => μ[X | m] ω * F (S ω)) =ᵐ[μ] 0 := by
      filter_upwards [hz] with ω h
      simp only [h, Pi.zero_apply, zero_mul]
    exact (integral_congr_ae this).trans (by simp)
  simp_rw [trace_linear]
  refine ⟨trOp.integrable_comp hprod, ?_⟩
  exact (trOp.integral_comp_comm hprod).trans (by rw [hzero, map_zero])

/-- Theorem 8.3 on an arbitrary probability space. We index the increments
from zero, so `X t` is observed at time `t + 1`. The squared bound is the
quadratic-form statement of `X² ≤ σ² I`. A sum with an eigenvalue at least
`K ε` is exactly the event that the top eigenvalue of its average is at
least `ε`. -/
theorem matrix_azuma_martingale (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → E →L[ℝ] E)
    (hK : 0 < K) (hσ : 0 < σ) (hε : 0 < ε)
    (sym : ∀ t ω, (X t ω).toLinearMap.IsSymmetric)
    (adapted : ∀ t < K, StronglyMeasurable[ℱ (t+1)] (X t))
    (center : ∀ t < K, μ[X t | ℱ t] =ᵐ[μ] 0)
    (square : ∀ᵐ ω ∂μ, ∀ t < K, ∀ x : E, ‖x‖ = 1 →
      ⟪x, X t ω (X t ω x)⟫ ≤ σ^2) :
    μ.real {ω | Reaches (∑ t ∈ range K, X t ω).toLinearMap (K * ε)} ≤
      (Module.finrank ℝ E : ℝ) * exp (-(K : ℝ) * ε^2 / (8 * σ^2)) := by
  let S := fun (t : ℕ) (ω : Ω) => ∑ i ∈ range t, X i ω
  have symS (t : ℕ) (ω : Ω) : (S t ω).toLinearMap.IsSymmetric := by
    induction t with
    | zero =>
      simp only [S, range_zero, sum_empty, ContinuousLinearMap.toLinearMap_zero]
      exact LinearMap.IsSymmetric.zero
    | succ t ih =>
      simp only [S, sum_range_succ, ContinuousLinearMap.toLinearMap_add]
      exact ih.add (sym t ω)
  have ad (t : ℕ) (ht : t ≤ K) : StronglyMeasurable[ℱ t] (S t) := by
    induction t with
    | zero =>
      simp only [S, range_zero, sum_empty]
      exact stronglyMeasurable_const
    | succ t ih =>
      have eq : S (t + 1) = S t + X t := by ext ω : 1; simp [S, sum_range_succ]
      rw [eq]
      exact ((ih (Nat.le_of_succ_le ht)).mono (ℱ.mono (Nat.le_succ t))).add (adapted t ht)
  have step (t : ℕ) (ω : Ω) :
      (S (t+1) ω).toLinearMap - (S t ω).toLinearMap = (X t ω).toLinearMap := by
    simp [S, sum_range_succ]
  have normsq : ∀ᵐ ω ∂μ, ∀ t < K, ∀ x : E, ‖x‖ = 1 → ‖X t ω x‖ ^ 2 ≤ σ ^ 2 := by
    filter_upwards [square] with ω hω
    intro t ht x hx
    rw [← real_inner_self_eq_norm_sq]
    exact ((sym t ω) x (X t ω x)).le.trans (hω t ht x hx)
  have bx : ∀ᵐ ω ∂μ, ∀ t < K, ‖X t ω‖ ≤ σ := by
    filter_upwards [normsq] with ω hw
    intro t ht
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hσ.le
      (fun x hx => le_of_sq_le_sq (hw t ht x hx) hσ.le)
  have bs (t : ℕ) (ht : t ≤ K) : ∀ᵐ ω ∂μ, ‖S t ω‖ ≤ t * σ := by
    filter_upwards [bx] with ω hw
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range t, σ :=
        sum_le_sum fun i hi => hw i ((mem_range.mp hi).trans_le ht)
      _ = _ := by simp
  apply matrix_azuma_integral (μ := μ) (S := fun t ω => (S t ω).toLinearMap)
    hK hσ hε symS
  · simp [S]
  · filter_upwards [normsq] with ω hw
    intro t ht x hx
    rw [step]
    exact hw t ht x hx
  · intro t ht
    simp_rw [trace_potential]
    exact int_continuous (f := S t) (g := fun A => trOp (NormedSpace.exp ((ε / (4*σ^2)) • A)))
      ((ad t ht).mono (ℱ.le t))
      (trOp.continuous.comp (exp_cont (ε / (4*σ^2)))) (bs t ht)
  · intro t ht
    simp_rw [step]
    exact centered_trace (ℱ.le t) (ad t ht.le) ((adapted t ht).mono (ℱ.le _))
      (symS t) (bs t ht.le) (bx.mono fun _ hw => hw t ht) (center t ht) _
  · exact reaches_meas _ (symS K) ((ad K le_rfl).mono (ℱ.le K))

end
end LeanOptimization.OnlineControl.MatrixAzuma
