module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional Gaussian regression

Theorem 10.7 and Lemma 10.8 of Hazan and Singh's *Introduction to Online
Control*. The regression operator is specified by K S₂₂ = S₁₂, so the results
also apply to singular observation covariances whenever this equation can be
solved. The conditional laws and expectations are stated almost surely.

The proof of the filtering recursion uses the independence of the Gaussian
estimation error from the observation history as its induction invariant.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [CompleteSpace F] [SecondCountableTopology F]
  {X : Ω → E} {Y : Ω → F} {K : F →L[ℝ] E}

/-- Covariance normal equations for a regression operator, tested against
scalar projections of the two random vectors. -/
def Regression (P : Measure Ω) (X : Ω → E) (Y : Ω → F) (K : F →L[ℝ] E) : Prop :=
  ∀ (a : StrongDual ℝ E) (b : StrongDual ℝ F),
    cov[a ∘ X, b ∘ Y; P] = cov[(a ∘L K) ∘ Y, b ∘ Y; P]

omit [CompleteSpace E] [SecondCountableTopology E] [CompleteSpace F] [SecondCountableTopology F]
  [BorelSpace E] [BorelSpace F] [MeasurableSpace E] [MeasurableSpace F] in
/-- For invertible observation covariance, K = S₁₂ S₂₂⁻¹ solves the
normal equations. Covariance operators are specified by their evaluations
against every pair of scalar projections. -/
theorem regression_of_inverse (S₁₂ : StrongDual ℝ F →L[ℝ] E) (S₂₂ : StrongDual ℝ F ≃L[ℝ] F)
    (cross : ∀ (a : StrongDual ℝ E) (b : StrongDual ℝ F),
      cov[a ∘ X, b ∘ Y; P] = a (S₁₂ b))
    (obs : ∀ (a b : StrongDual ℝ F), cov[a ∘ Y, b ∘ Y; P] = a (S₂₂ b)) :
    Regression P X Y (S₁₂.comp S₂₂.symm.toContinuousLinearMap) := by
  intro a b
  rw [cross, obs]
  change a (S₁₂ b) = a (S₁₂ (S₂₂.symm (S₂₂ b)))
  rw [S₂₂.symm_apply_apply]

/-- The uncentered residual and observation form an independent Gaussian pair. -/
theorem residual_independent (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hk : Regression P X Y K) :
    HasGaussianLaw (X - K ∘ Y) P ∧ IndepFun (X - K ∘ Y) Y P := by
  have := hg.isProbabilityMeasure
  let f := ContinuousLinearMap.fst ℝ E F
  let g := ContinuousLinearMap.snd ℝ E F
  have h : HasGaussianLaw (fun ω => ((X - K ∘ Y) ω, Y ω)) P :=
    hg.map_fun ((f - K.comp g).prod g)
  refine ⟨h.fst, h.indepFun_of_covariance_strongDual fun a b => ?_⟩
  have eq : a ∘ (X - K ∘ Y) = a ∘ X - (a ∘L K) ∘ Y := by
    ext ω
    exact map_sub a _ _
  rw [eq, covariance_sub_left (hg.fst.map a).memLp_two (hg.snd.map (a ∘L K)).memLp_two
    (hg.snd.map b).memLp_two, hk a b, sub_self]

omit [CompleteSpace E] [SecondCountableTopology E] [CompleteSpace F] [SecondCountableTopology F] in
/-- The Schur complement S₁₁ - K S₂₁ is the residual covariance. -/
theorem residual_covariance (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hk : Regression P X Y K) (a b : StrongDual ℝ E) :
    cov[a ∘ (X - K ∘ Y), b ∘ (X - K ∘ Y); P] =
      cov[a ∘ X, b ∘ X; P] - cov[(a ∘L K) ∘ Y, b ∘ X; P] := by
  have := hg.isProbabilityMeasure
  have eq (c : StrongDual ℝ E) : c ∘ (X - K ∘ Y) = c ∘ X - (c ∘L K) ∘ Y := by
    ext ω
    exact map_sub c _ _
  rw [eq, eq, covariance_sub_sub (hg.fst.map a).memLp_two (hg.snd.map (a ∘L K)).memLp_two
    (hg.fst.map b).memLp_two (hg.snd.map (b ∘L K)).memLp_two, hk a (b ∘L K)]
  abel

private theorem residual_mean (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (K : F →L[ℝ] E) :
    P[X - K ∘ Y] = P[X] - K P[Y] := by
  simp only [Pi.sub_apply]
  rw [integral_sub hg.fst.integrable (hg.snd.map K).integrable]
  exact congrArg (P[X] - ·) (K.integral_comp_comm hg.snd.integrable)

/-- The conditional expectation for jointly Gaussian variables. -/
theorem conditional_mean (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hk : Regression P X Y K) (hx : Measurable X) (hy : Measurable Y) :
    P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => P[X] + K (Y ω - P[Y]) := by
  have := hg.isProbabilityMeasure
  have hr := hx.sub (K.measurable.comp hy)
  have hind := (residual_independent hg hk).2
  have he := condExp_indep_eq hr.comap_le hy.comap_le
    (Measurable.of_comap_le le_rfl).stronglyMeasurable hind
  have hmeas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (K ∘ Y) :=
    (K.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hkint := (hg.snd.map K).integrable
  have hsub := condExp_sub hg.fst.integrable hkint (MeasurableSpace.comap Y inferInstance)
  rw [condExp_of_stronglyMeasurable hy.comap_le hmeas hkint] at hsub
  filter_upwards [hsub, he] with ω h₁ h₂
  have aux : (P[X | MeasurableSpace.comap Y inferInstance]) ω - K (Y ω) = P[X - K ∘ Y] :=
    h₁.symm.trans h₂
  rw [residual_mean hg K] at aux
  rw [sub_eq_iff_eq_add.mp aux, map_sub]
  abel

/-- Given the observation y, the state is a translate of the single
Gaussian law of X − K Y. The translation is K y. Combined with
`residual_covariance` and `conditional_mean`, this is Lemma 10.8. -/
theorem conditional_distribution [IsProbabilityMeasure P]
    (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hk : Regression P X Y K) (hx : Measurable X) (hy : Measurable Y) :
    ∀ᵐ y ∂P.map Y, condDistrib X Y P y =
      (P.map (X - K ∘ Y)).map (fun r => K y + r) := by
  let R := X - K ∘ Y
  have hr : Measurable R := hx.sub (K.measurable.comp hy)
  let t (p : F × E) := K p.1 + p.2
  have ht : Measurable t := (K.measurable.comp measurable_fst).add measurable_snd
  let T (p : F × E) := (p.1, t p)
  have hT : Measurable T := measurable_fst.prodMk ht
  let κ := (Kernel.id ×ₖ Kernel.const F (P.map R)).map t
  have hm (y : F) : Measurable (fun r => K y + r) := measurable_const.add measurable_id
  have κ_apply (y : F) : κ y = (P.map R).map (fun r => K y + r) := by
    ext s hs
    unfold κ
    rw [Kernel.map_apply _ ht, Measure.map_apply ht hs,
      Kernel.id_prod_apply' _ _ (ht hs), Kernel.const_apply,
      Measure.map_apply (hm y) hs]
    rfl
  have hprod : P.map (fun ω => (Y ω, X ω)) = ((P.map Y).prod (P.map R)).map T := by
    have hind : IndepFun R Y P := (residual_independent hg hk).2
    rw [← hind.symm.map_prod_eq_prod_map_map hy.aemeasurable hr.aemeasurable,
      Measure.map_map hT (hy.prodMk hr)]
    congr 1
    ext ω <;> simp [T, t, R]
  have joint : P.map (fun ω => (Y ω, X ω)) = P.map Y ⊗ₘ κ := by
    rw [hprod]
    ext s hs
    rw [Measure.map_apply hT hs, Measure.prod_apply (hT hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro y
    rw [κ_apply, Measure.map_apply (hm y) (measurable_prodMk_left hs)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hy.aemeasurable hx.aemeasurable joint]
    with y hy' using hy'.trans (κ_apply y)

/-- For almost all y, the regular conditional law is Gaussian with the
stated mean and Schur-complement covariance. No conditional density or
invertibility of the residual covariance is needed. -/
theorem conditional_gaussian [IsProbabilityMeasure P]
    (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hk : Regression P X Y K) (hx : Measurable X) (hy : Measurable Y) :
    ∀ᵐ y ∂P.map Y, IsGaussian (condDistrib X Y P y) ∧
      (∫ x, x ∂condDistrib X Y P y) = P[X] + K (y - P[Y]) ∧
      ∀ a b : StrongDual ℝ E,
        cov[a, b; condDistrib X Y P y] =
          cov[a ∘ X, b ∘ X; P] - cov[(a ∘L K) ∘ Y, b ∘ X; P] := by
  have hR := (residual_independent hg hk).1
  have hr : Measurable (X - K ∘ Y) := hx.sub (K.measurable.comp hy)
  filter_upwards [conditional_distribution hg hk hx hy] with y eq
  rw [eq]
  have hm : Measurable (fun r => K y + r) := measurable_const.add measurable_id
  refine ⟨?_, ?_, ?_⟩
  · have := hR.isGaussian_map
    infer_instance
  · rw [Measure.map_map hm hr, integral_map (hm.comp hr).aemeasurable (by fun_prop)]
    change (∫ ω, K y + (X - K ∘ Y) ω ∂P) = _
    rw [integral_add (integrable_const _) hR.integrable, residual_mean hg K, integral_const, map_sub]
    simp only [probReal_univ, one_smul]
    abel
  · intro a b
    rw [Measure.map_map hm hr,
      covariance_map_fun a.measurable.aestronglyMeasurable b.measurable.aestronglyMeasurable
        (hm.comp hr).aemeasurable]
    simp only [Function.comp_apply, map_add]
    rw [covariance_const_add_left (hR.map_fun a).integrable,
      covariance_const_add_right (hR.map_fun b).integrable]
    exact residual_covariance hg hk a b

private theorem independent_pair {D₁ D₂ D₃ : Type*}
    [MeasurableSpace D₁] [MeasurableSpace D₂] [MeasurableSpace D₃]
    [IsProbabilityMeasure P] {R : Ω → D₁} {Z : Ω → D₂} {H : Ω → D₃}
    (hr : Measurable R) (hz : Measurable Z) (hh : Measurable H)
    (rz : IndepFun R Z P) (joint : IndepFun (fun ω => (R ω, Z ω)) H P) :
    IndepFun R (fun ω => (Z ω, H ω)) P := by
  have zh : IndepFun Z H P := joint.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable (hz.prodMk hh).aemeasurable,
    zh.map_prod_eq_prod_map_map hz.aemeasurable hh.aemeasurable, ← Measure.prodAssoc_prod,
    ← rz.map_prod_eq_prod_map_map hr.aemeasurable hz.aemeasurable,
    ← joint.map_prod_eq_prod_map_map (hr.prodMk hz).aemeasurable hh.aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hr.prodMk hz).prodMk hh)]
  rfl

/-- The Gaussian Kalman step of Theorem 10.7, with sufficient statistics.

H records the past. X is the next-state prediction error before the innovation
correction, and Y is the sensor innovation. Their pair has a centered Gaussian
law independent of the history. The equations for the actual observation y
and state x' allow any measurable forcing b based on the updated history.
The gain K is specified entirely by the normal equations for the two errors.
The new error is again Gaussian and independent of the enlarged history. -/
theorem kalman_step {G : Type*} [MeasurableSpace G]
    {H : Ω → G} {x' : Ω → E} {y : Ω → F}
    (A : E →L[ℝ] E) (C : E →L[ℝ] F) (m : G → E) (b : F × G → E)
    (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hk : Regression P X Y K) (hx : Measurable X) (hy : Measurable Y)
    (hh : Measurable H) (hm : Measurable m) (hb : Measurable b)
    (past : IndepFun (fun ω => (X ω, Y ω)) H P)
    (ex : P[X] = 0) (ey : P[Y] = 0)
    (obs : ∀ ω, y ω = C (m (H ω)) + Y ω)
    (dyn : ∀ ω, x' ω = A (m (H ω)) + b (y ω, H ω) + X ω)
    (int : Integrable x' P) :
    let j := fun ω => (y ω, H ω)
    let u := fun ω => A (m (H ω)) + b (y ω, H ω) + K (y ω - C (m (H ω)))
    P[x' | MeasurableSpace.comap j inferInstance] =ᵐ[P] u ∧
      HasGaussianLaw (x' - u) P ∧ IndepFun (x' - u) j P ∧ P[x' - u] = 0 := by
  have := hg.isProbabilityMeasure
  intro j u
  let R := X - K ∘ Y
  have hr : Measurable R := hx.sub (K.measurable.comp hy)
  have heq : x' - u = R := by
    ext ω
    change x' ω - (A (m (H ω)) + b (y ω, H ω) + K (y ω - C (m (H ω)))) = X ω - K (Y ω)
    rw [dyn, obs, add_sub_cancel_left]
    abel
  have hmean : P[R] = 0 := by rw [show R = X - K ∘ Y from rfl, residual_mean hg K, ex, ey]; simp
  obtain ⟨gauss, indep⟩ := residual_independent hg hk
  have joint : IndepFun (fun ω => (R ω, Y ω)) H P := by
    have ht : Measurable (fun p : E × F => (p.1 - K p.2, p.2)) :=
      (measurable_fst.sub (K.measurable.comp measurable_snd)).prodMk measurable_snd
    exact past.comp ht measurable_id
  have hind := independent_pair hr hy hh indep joint
  let t := fun p : F × G => (C (m p.2) + p.1, p.2)
  have ht : Measurable t :=
    ((C.measurable.comp (hm.comp measurable_snd)).add measurable_fst).prodMk measurable_snd
  have jeq : j = t ∘ (fun ω => (Y ω, H ω)) := by
    funext ω
    exact Prod.ext (obs ω) rfl
  have hj : Measurable j := jeq.symm ▸ ht.comp (hy.prodMk hh)
  have indep' : IndepFun R j P := by rw [jeq]; exact hind.comp measurable_id ht
  rw [heq]
  refine ⟨?_, gauss, indep', hmean⟩
  let σ := MeasurableSpace.comap j inferInstance
  have hcond : P[R | σ] =ᵐ[P] (fun _ => P[R]) :=
    condExp_indep_eq hr.comap_le hj.comap_le
      (Measurable.of_comap_le le_rfl).stronglyMeasurable indep'
  have hmu : StronglyMeasurable[σ] u := by
    have hj' : Measurable[σ] j := Measurable.of_comap_le le_rfl
    have hm' := hm.comp (measurable_snd.comp hj')
    exact (((A.measurable.comp hm').add (hb.comp hj')).add
        (K.measurable.comp ((measurable_fst.comp hj').sub (C.measurable.comp hm')))).stronglyMeasurable
  have huint : Integrable u P := by
    have eq : u = x' - R := by rw [← heq, sub_sub_cancel]
    rw [eq]
    exact int.sub gauss.integrable
  have hu := condExp_sub int huint σ
  rw [heq, condExp_of_stronglyMeasurable hj.comap_le hmu huint] at hu
  filter_upwards [hu, hcond] with ω h₁ h₂
  exact sub_eq_zero.mp (h₁.symm.trans (h₂.trans hmean))

/-- The Gaussian independence invariant needed for the next Kalman step
follows from the previous error D being Gaussian and independent of H,
with a fresh centered Gaussian process/sensor noise pair (W,V). -/
theorem innovation_pair {G : Type*} [MeasurableSpace G]
    {H : Ω → G} {D W : Ω → E} {V : Ω → F}
    (A : E →L[ℝ] E) (C : E →L[ℝ] F)
    (hd : Measurable D) (hw : Measurable W) (hv : Measurable V) (hh : Measurable H)
    (gd : HasGaussianLaw D P) (gn : HasGaussianLaw (fun ω => (W ω, V ω)) P)
    (ih : IndepFun D H P)
    (fresh : IndepFun (fun ω => (D ω, H ω)) (fun ω => (W ω, V ω)) P)
    (ed : P[D] = 0) (ew : P[W] = 0) (ev : P[V] = 0) :
    let X := fun ω => A (D ω) + W ω
    let Y := fun ω => C (D ω) + V ω
    Measurable X ∧ Measurable Y ∧ HasGaussianLaw (fun ω => (X ω, Y ω)) P ∧
      IndepFun (fun ω => (X ω, Y ω)) H P ∧ P[X] = 0 ∧ P[Y] = 0 := by
  have := gd.isProbabilityMeasure
  intro X Y
  let N := fun ω => (W ω, V ω)
  have hdn : IndepFun D N P := fresh.comp measurable_fst measurable_id
  have gdn := hdn.hasGaussianLaw gd gn
  have hhn : IndepFun (fun ω => (H ω, D ω)) N P :=
    fresh.comp measurable_swap measurable_id
  have hind := independent_pair hh hd (hw.prodMk hv) ih.symm hhn
  let d := ContinuousLinearMap.fst ℝ E (E × F)
  let n := ContinuousLinearMap.snd ℝ E (E × F)
  let w := (ContinuousLinearMap.fst ℝ E F).comp n
  let v := (ContinuousLinearMap.snd ℝ E F).comp n
  let L := (A.comp d + w).prod (C.comp d + v)
  refine ⟨(A.measurable.comp hd).add hw, (C.measurable.comp hd).add hv,
    gdn.map_fun L, hind.symm.comp L.measurable measurable_id, ?_, ?_⟩
  · unfold X
    rw [integral_add (gd.map_fun A).integrable gn.fst.integrable, A.integral_comp_comm gd.integrable,
      ed, ew, map_zero, zero_add]
  · unfold Y
    rw [integral_add (gd.map_fun C).integrable gn.snd.integrable, C.integral_comp_comm gd.integrable,
      ed, ev, map_zero, zero_add]

/-- Bayes optimality of the recursive Kalman estimate at all times (Theorem
10.7). History may use any encoding with the stated generated σ-algebra.
The forcing b may be nonlinear in that history. Gains solve the deterministic
covariance equations, e.g. by `regression_of_inverse`. -/
theorem bayes_filter {G : Type*} [MeasurableSpace G]
    (A : E →L[ℝ] E) (C : E →L[ℝ] F)
    (x w : ℕ → Ω → E) (y v : ℕ → Ω → F)
    (H : ℕ → Ω → G) (m : ℕ → G → E) (b : ℕ → F × G → E)
    (L : ℕ → F →L[ℝ] E)
    (hx : ∀ n, Measurable (x n)) (int : ∀ n, Integrable (x n) P)
    (hw : ∀ n, Measurable (w n)) (hv : ∀ n, Measurable (v n))
    (hh : ∀ n, Measurable (H n)) (hm : ∀ n, Measurable (m n)) (hb : ∀ n, Measurable (b n))
    (history : ∀ n, MeasurableSpace.comap (H (n+1)) inferInstance =
      MeasurableSpace.comap (fun ω => (y n ω, H n ω)) inferInstance)
    (dyn : ∀ n ω, x (n+1) ω = A (x n ω) + b n (y n ω, H n ω) + w n ω)
    (obs : ∀ n ω, y n ω = C (x n ω) + v n ω)
    (init : HasGaussianLaw (x 0 - m 0 ∘ H 0) P ∧
      IndepFun (x 0 - m 0 ∘ H 0) (H 0) P ∧ P[x 0 - m 0 ∘ H 0] = 0)
    (noise : ∀ n, HasGaussianLaw (fun ω => (w n ω, v n ω)) P ∧ P[w n] = 0 ∧ P[v n] = 0)
    (fresh : ∀ n, IndepFun (fun ω => (x n ω, H n ω)) (fun ω => (w n ω, v n ω)) P)
    (gain : ∀ n, Regression P
      (fun ω => A (x n ω - m n (H n ω)) + w n ω)
      (fun ω => C (x n ω - m n (H n ω)) + v n ω) (L n))
    (update : ∀ n ω, m (n+1) (H (n+1) ω) = A (m n (H n ω)) + b n (y n ω, H n ω) +
      L n (y n ω - C (m n (H n ω)))) :
    ∀ n, P[x (n+1) | MeasurableSpace.comap (H (n+1)) inferInstance] =ᵐ[P]
      (m (n+1) ∘ H (n+1)) := by
  let D (n : ℕ) := x n - m n ∘ H n
  let Good (n : ℕ) := HasGaussianLaw (D n) P ∧ IndepFun (D n) (H n) P ∧ P[D n] = 0
  have step (n : ℕ) (ih : Good n) :
      P[x (n+1) | MeasurableSpace.comap (H (n+1)) inferInstance] =ᵐ[P]
        (m (n+1) ∘ H (n+1)) ∧ Good (n+1) := by
    have hd : Measurable (D n) := (hx n).sub ((hm n).comp (hh n))
    have hf : IndepFun (fun ω => (D n ω, H n ω)) (fun ω => (w n ω, v n ω)) P := by
      have ht : Measurable (fun p : E × G => (p.1 - m n p.2, p.2)) :=
        (measurable_fst.sub ((hm n).comp measurable_snd)).prodMk measurable_snd
      exact (fresh n).comp ht measurable_id
    obtain ⟨gn, ew, ev⟩ := noise n
    obtain ⟨mx, my, g, i, ex, ey⟩ :=
      innovation_pair A C hd (hw n) (hv n) (hh n) ih.1 gn ih.2.1 hf ih.2.2 ew ev
    have ho (ω : Ω) : y n ω = C (m n (H n ω)) + (C (D n ω) + v n ω) := by
      simp only [obs, D, Pi.sub_apply, Function.comp_apply, map_sub]
      abel
    have hdyn (ω : Ω) : x (n+1) ω = A (m n (H n ω)) + b n (y n ω, H n ω) +
        (A (D n ω) + w n ω) := by
      simp only [dyn, D, Pi.sub_apply, Function.comp_apply, map_sub]
      abel
    have result := kalman_step A C (m n) (b n) g (gain n) mx my (hh n) (hm n) (hb n)
      i ex ey ho hdyn (int (n+1))
    have heq : m (n+1) ∘ H (n+1) =
        fun ω => A (m n (H n ω)) + b n (y n ω, H n ω) + L n (y n ω - C (m n (H n ω))) :=
      funext (update n)
    dsimp only at result
    rw [← heq] at result
    rw [history]
    refine ⟨result.1, result.2.1, ?_, result.2.2.2⟩
    change Indep (MeasurableSpace.comap (D (n+1)) inferInstance)
      (MeasurableSpace.comap (H (n+1)) inferInstance) P
    rw [history]
    exact result.2.2.1
  have good (n : ℕ) : Good n := by
    induction n with
    | zero => exact init
    | succ n ih => exact (step n ih).2
  exact fun n => (step n (good n)).1

end LeanOptimization.OnlineControl.Gaussian
