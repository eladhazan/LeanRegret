module

public import LeanControl.Gaussian
public import LeanControl.Separation
public import Mathlib.Probability.Independence.Integration

/-! Exercise 15.2. Finite-horizon LQG.
The observation at a round is assimilated before applying the Riccati gain.
The stochastic comparison below integrates the pathwise difference in costs.
It does not require the competing policy or its state to be Gaussian. -/

@[expose] public section
namespace ControlSolutions.LQG

open LeanOptimization.OnlineControl Quadratic Separation Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

variable {Ω X U Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The zero-terminal Riccati solution indexed in chronological order. -/
theorem backward [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X)
    {Q : Form X} {R : Form U} (hq : PSD Q) (hr : PD R) (T : ℕ) :
    ∃ (P : ℕ → Form X) (K : ℕ → X →ₗ[ℝ] U), P T = 0 ∧
      ∀ t < T, PSD (P (t+1)) ∧ Stationary A B (P (t+1)) R (K t) ∧
        P t = step A B Q (P (t+1)) R (K t) := by
  obtain ⟨S, G, h₀, seq⟩ := riccati A B hq hr
  refine ⟨fun t => S (T-t), fun t => G (T-(t+1)), by simpa using h₀, ?_⟩
  intro t ht
  obtain ⟨hs,hk,hp⟩ := seq (T-(t+1))
  rw [show T-(t+1)+1 = T-t by omega] at hp
  exact ⟨hs,hk,hp⟩

/-- The controller's memory is the posterior mean. A first posterior L₀y₀
is obtained by taking the previous memory to be zero. -/
theorem linear_dynamic (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y)
    (L : Y →ₗ[ℝ] X) (K : X →ₗ[ℝ] U) (m : X) (y : Y) :
    let prior := A m + B (K m)
    prior + L (y - C prior) =
      ((LinearMap.id - L.comp C).comp (A + B.comp K)) m + L y := by
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub]
  abel

section Posterior
variable [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
/-- For centered square-integrable vectors, represent cross-covariance
as a linear map from scalar observation functionals to state vectors. -/
private theorem covariance_map [IsProbabilityMeasure μ] [FiniteDimensional ℝ Y]
    {x : Ω → X} {y : Ω → Y} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (ey : μ[y] = 0) :
    ∃ S : StrongDual ℝ Y →L[ℝ] X, ∀ a : StrongDual ℝ X, ∀ b : StrongDual ℝ Y,
      cov[a ∘ x, b ∘ y; μ] = a (S b) := by
  have integ (b : StrongDual ℝ Y) : Integrable (fun ω => b (y ω) • x ω) μ :=
    memLp_one_iff_integrable.mp ((hy.continuousLinearMap_comp b).smul hx)
  let F : StrongDual ℝ Y →ₗ[ℝ] X :=
    { toFun := fun b => ∫ ω, b (y ω) • x ω ∂μ
      map_add' := by
        intro a b
        simp only [add_apply, add_smul]
        rw [integral_add (integ a) (integ b)]
      map_smul' := by
        intro r b
        simp only [smul_apply, RingHom.id_apply]
        rw [← integral_smul]
        simp only [smul_smul, smul_eq_mul] }
  refine ⟨F.toContinuousLinearMap, fun a b => ?_⟩
  have hby : μ[b ∘ y] = 0 := by
    erw [b.integral_comp_comm (hy.integrable (by norm_num)), ey, map_zero]
  erw [covariance_eq_sub (hx.continuousLinearMap_comp a) (hy.continuousLinearMap_comp b),
    hby, mul_zero, sub_zero]
  change _ = a (∫ ω, b (y ω) • x ω ∂μ)
  rw [← a.integral_comp_comm (integ b)]
  simp [mul_comm]

omit [SecondCountableTopology X]
  [SecondCountableTopology Y] in
/-- Positive measurement variance in each nonzero direction makes the
innovation covariance invertible, even if the prior covariance is singular. -/
theorem gain_exists [IsProbabilityMeasure μ] [FiniteDimensional ℝ Y]
    (C : X →L[ℝ] Y) {d : Ω → X} {v : Ω → Y} (hd : MemLp d 2 μ) (hv : MemLp v 2 μ)
    (ed : μ[d] = 0) (ev : μ[v] = 0) (ind : IndepFun d v μ)
    (pos : ∀ b : StrongDual ℝ Y, b ≠ 0 → 0 < Var[b ∘ v; μ]) :
    ∃ L : Y →L[ℝ] X, Gaussian.Regression μ d (fun ω => C (d ω) + v ω) L := by
  let y := fun ω => C (d ω) + v ω
  have hy : MemLp y 2 μ := (hd.continuousLinearMap_comp C).add hv
  have ey : μ[y] = 0 := by
    have h := hd.integrable (by norm_num)
    unfold y
    rw [integral_add (C.integrable_comp h) (hv.integrable (by norm_num)),
      C.integral_comp_comm h, ed, ev, map_zero, zero_add]
  obtain ⟨F, hf⟩ := covariance_map hd hy ey
  obtain ⟨M, hm⟩ := covariance_map hy hy ey
  have inj : Function.Injective M.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro b hb
    change M b = 0 at hb
    by_contra ne
    have hz := hm b b
    have heq : b ∘ y = (b ∘L C) ∘ d + b ∘ v := by
      funext ω
      simp [y]
    have i : IndepFun ((b ∘L C) ∘ d) (b ∘ v) μ :=
      ind.comp (b ∘L C).measurable b.measurable
    have l₀ : MemLp (b ∘ y) 2 μ := hy.continuousLinearMap_comp _
    rw [hb, map_zero, covariance_self l₀.aemeasurable, heq] at hz
    have l₁ : MemLp ((b ∘L C) ∘ d) 2 μ := hd.continuousLinearMap_comp _
    have l₂ : MemLp (b ∘ v) 2 μ := hv.continuousLinearMap_comp _
    rw [i.variance_add l₁ l₂] at hz
    exact (add_pos_of_nonneg_of_pos (variance_nonneg _ _) (pos b ne)).ne' hz
  have rank : Module.finrank ℝ (StrongDual ℝ Y) = Module.finrank ℝ Y := by
    let e : Module.Dual ℝ Y ≃ₗ[ℝ] StrongDual ℝ Y := LinearMap.toContinuousLinearMap
    exact e.finrank_eq.symm.trans Subspace.dual_finrank_eq
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
  let iso := (LinearEquiv.ofBijective M.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  exact ⟨_, Gaussian.regression_of_inverse F iso hf hm⟩

/-- Assimilate the current observation. The innovation and prior error are jointly
Gaussian and independent of the past. The prior mean may be nonlinear in the past.
The new error is centered and independent even of a nonlinear action deviation d. -/
theorem posterior {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (C : X →L[ℝ] Y) (L : Y →L[ℝ] X) (h : Ω → H) (p : H → X)
    (e : Ω → X) (ν y : Ω → Y) (d : Y × H → D) (x : Ω → X)
    (hh : Measurable h) (hp : Measurable p) (he : Measurable e)
    (hn : Measurable ν) (hd : Measurable d) (hx : Integrable x μ)
    (hg : HasGaussianLaw (fun ω => (e ω, ν ω)) μ)
    (gain : Gaussian.Regression μ e ν L)
    (past : IndepFun (fun ω => (e ω, ν ω)) h μ)
    (ex : μ[e] = 0) (en : μ[ν] = 0)
    (state : ∀ ω, x ω = p (h ω) + e ω) (obs : ∀ ω, y ω = C (p (h ω)) + ν ω) :
    let j := fun ω => (y ω, h ω)
    let m := fun ω => p (h ω) + L (y ω - C (p (h ω)))
    μ[x | MeasurableSpace.comap j inferInstance] =ᵐ[μ] m ∧
      HasGaussianLaw (x - m) μ ∧ IndepFun (x - m) (d ∘ j) μ ∧ μ[x - m] = 0 := by
  have dyn (ω : Ω) : x ω = (ContinuousLinearMap.id ℝ X) (p (h ω)) + (0:X) + e ω :=
    by simpa using state ω
  have res := Gaussian.kalman_step (ContinuousLinearMap.id ℝ X) C p
    (fun _ => (0:X)) hg gain he hn hh hp measurable_const past ex en obs dyn hx
  simp only [ContinuousLinearMap.id_apply, add_zero] at res
  exact ⟨res.1, res.2.1, res.2.2.1.comp measurable_id hd, res.2.2.2⟩
/-- Filtering through all rounds. Here w 0 denotes the random initial state,
w (t+1) denotes the process noise at t, and e (t+1) is the posterior error
at t. The prior p t may depend nonlinearly on the stored history h t. -/
theorem filter_errors [IsProbabilityMeasure μ] {H : Type*} [MeasurableSpace H]
    (A : X →L[ℝ] X) (C : X →L[ℝ] Y) (L : ℕ → Y →L[ℝ] X)
    (x e w : ℕ → Ω → X) (v y : ℕ → Ω → Y)
    (h : ℕ → Ω → H) (p : ℕ → H → X) (store : ℕ → Y × H → H)
    (hh : ∀ t, Measurable (h t)) (hp : ∀ t, Measurable (p t))
    (hs : ∀ t, Measurable (store t)) (he : ∀ t, Measurable (e t))
    (hw : ∀ t, Measurable (w t)) (hv : ∀ t, Measurable (v t))
    (hx : ∀ t, Integrable (x t) μ)
    (init : e 0 = fun _ => 0)
    (state : ∀ t ω, x t ω = p t (h t ω) + (A (e t ω) + w t ω))
    (obs : ∀ t ω, y t ω = C (x t ω) + v t ω)
    (hist : ∀ t ω, h (t+1) ω = store t (y t ω, h t ω))
    (err : ∀ t ω, e (t+1) ω = x t ω - (p t (h t ω) + L t (y t ω - C (p t (h t ω)))))
    (noise : ∀ t, HasGaussianLaw (w t) μ ∧ HasGaussianLaw (v t) μ ∧
      IndepFun (w t) (v t) μ ∧ μ[w t] = 0 ∧ μ[v t] = 0)
    (fresh : ∀ t, IndepFun (fun ω => (e t ω, h t ω)) (fun ω => (w t ω, v t ω)) μ)
    (gain : ∀ t, Gaussian.Regression μ (fun ω => A (e t ω) + w t ω)
      (fun ω => C (A (e t ω) + w t ω) + v t ω) (L t)) :
    ∀ t, HasGaussianLaw (e t) μ ∧ IndepFun (e t) (h t) μ ∧ μ[e t] = 0 := by
  intro t
  induction t with
  | zero =>
    rw [init]
    refine ⟨⟨measurable_const.aemeasurable, ?_⟩, indepFun_const_left _ _, integral_zero _ _⟩
    rw [Measure.map_const, measure_univ, one_smul]
    infer_instance
  | succ t ih =>
    obtain ⟨gw,gv,hind,ew,ev⟩ := noise t
    let F : X × Y →L[ℝ] X × Y :=
      let fst := ContinuousLinearMap.fst ℝ X Y
      fst.prod (C.comp fst + ContinuousLinearMap.snd ℝ X Y)
    let V := fun ω => C (w t ω) + v t ω
    have mv : Measurable V := (C.measurable.comp (hw t)).add (hv t)
    have pair : HasGaussianLaw (fun ω => (w t ω, V ω)) μ :=
      (hind.hasGaussianLaw gw gv).map_fun F
    have ez : μ[V] = 0 := by
      unfold V
      rw [integral_add (C.integrable_comp gw.integrable) gv.integrable,
        C.integral_comp_comm gw.integrable, ew, ev, map_zero, zero_add]
    have ind : IndepFun (fun ω => (e t ω, h t ω)) (fun ω => (w t ω, V ω)) μ :=
      (fresh t).comp measurable_id F.measurable
    obtain ⟨md,mn,g,i,ed,en⟩ := Gaussian.innovation_pair A (C.comp A)
      (he t) (hw t) mv (hh t) ih.1 pair ih.2.1 ind ih.2.2 ew ez
    have gain' := gain t
    simp only [map_add, add_assoc, ← ContinuousLinearMap.comp_apply] at gain'
    have yy (ω) : y t ω = C (p t (h t ω)) + ((C.comp A) (e t ω) + V ω) := by
      simp only [obs, state, map_add, ContinuousLinearMap.comp_apply, V, add_assoc]
    have res := posterior C (L t) (h t) (p t) _ _ (y t) (store t) (x t)
      (hh t) (hp t) md mn (hs t) (hx t) g gain' i ed en (state t) yy
    have eq : e (t+1) = x t - (fun ω => p t (h t ω) + L t (y t ω - C (p t (h t ω)))) :=
      funext (err t)
    have eqh : h (t+1) = store t ∘ (fun ω => (y t ω,h t ω)) := funext (hist t)
    rw [eq,eqh]
    exact res.2

end Posterior

variable {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {Q : Form X} {R : Form U}

private theorem expand (P : Form X) (hs : PSD P) (x w : X) :
    P (x+w) (x+w) = P x x + 2 * P w x + P w w := by
  simp only [map_add, LinearMap.add_apply]
  rw [hs.1 x w]
  ring

/-- The difference of two Bellman identities before expectations. e is the
common posterior error, and d is the competitor's deviation from feedback. -/
private theorem compare_step {P : Form X} {K : X →ₗ[ℝ] U}
    (Q : Form X) (hr : PSD R) (hs : PSD P) (hk : Stationary A B P R K)
    (x z w e : X) (u r : U) (feedback : r = K (z-e)) :
    let S := step A B Q P R K
    let H := weight B R P
    let d := u - K (x-e)
    let f := A x + B u
    let g := A z + B r
    (Q x x + R u u) - (Q z z + R r r) + (P (f+w) (f+w) - P (g+w) (g+w)) =
      S x x - S z z + H d d + 2 * (P w (f-g) - H (K e) d) := by
  intro S H d f g
  have h (a : X) (v : U) : Q a a + R v v + P (A a + B v) (A a + B v) =
      S a a + H (v - K a) (v - K a) := by
    rw [complete Q hs hr hk, add_assoc]
    rfl
  have sym (i j : U) : H i j = H j i := by
    change R i j + P (B i) (B j) = R j i + P (B j) (B i)
    rw [hr.1 i j, hs.1 (B i) (B j)]
  have h₁ := h x u
  have h₂ := h z r
  rw [show u - K x = d - K e by unfold d; rw [map_sub]; abel] at h₁
  rw [show r - K z = -K e by rw [feedback, map_sub]; abel] at h₂
  simp only [map_sub, LinearMap.sub_apply, sym d (K e)] at h₁
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at h₂
  rw [expand P hs f w, expand P hs g w, map_sub (P w) f g]
  unfold f g
  linarith only [h₁,h₂]

/-- Realize a bilinear form in finite dimension as a continuous bilinear map. -/
private def continuousForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Form E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp P).toContinuousLinearMap

private theorem vanishes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {e d : Ω → E} (P : Form E) (hi : IndepFun e d μ)
    (he : Integrable e μ) (hd : Integrable d μ) (zero : μ[e] = 0) :
    Integrable (fun ω => P (e ω) (d ω)) μ ∧ (∫ ω, P (e ω) (d ω) ∂μ) = 0 := by
  refine ⟨hi.integrable_bilin he hd (continuousForm P), ?_⟩
  exact (hi.integral_bilin he hd (continuousForm P)).trans (by rw [zero]; simp)

/-- Aggregate cost of one trajectory, evaluated before taking expectations. -/
def total (Q : Form X) (R : Form U) (x : ℕ → Ω → X) (u : ℕ → Ω → U) (T : ℕ) (ω : Ω) :=
  ∑ t ∈ range T, (Q (x t ω) (x t ω) + R (u t ω) (u t ω))

variable [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [MeasurableSpace U] [BorelSpace U] [CompleteSpace U] [FiniteDimensional ℝ U]

/-- Integrate the gap for two coupled trajectories. Their posterior error e is
the same by Separation.common_error. At each round e is centered and independent
of the action deviation by posterior. The process noise is fresh. -/
theorem expected_gap {T : ℕ} (K : ℕ → X →ₗ[ℝ] U) (P : ℕ → Form X)
    (hr : PSD R) (terminal : P T = 0)
    (ric : ∀ t < T, PSD (P (t+1)) ∧ Stationary A B (P (t+1)) R (K t) ∧
      P t = step A B Q (P (t+1)) R (K t))
    (x z e w : ℕ → Ω → X) (u r : ℕ → Ω → U)
    (init : x 0 = z 0)
    (dyn : ∀ t < T, ∀ ω, x (t+1) ω = A (x t ω) + B (u t ω) + w t ω)
    (opt : ∀ t < T, ∀ ω, z (t+1) ω = A (z t ω) + B (r t ω) + w t ω)
    (feedback : ∀ t < T, ∀ ω, r t ω = K t (z t ω - e t ω))
    (comp : Integrable (total Q R x u T) μ) (refcost : Integrable (total Q R z r T) μ)
    (fresh : ∀ t < T,
      let f := fun ω => (A (x t ω) + B (u t ω)) - (A (z t ω) + B (r t ω))
      IndepFun (w t) f μ ∧ Integrable (w t) μ ∧ Integrable f μ ∧ μ[w t] = 0)
    (post : ∀ t < T,
      let d := fun ω => u t ω - K t (x t ω - e t ω)
      IndepFun (e t) d μ ∧ Integrable (e t) μ ∧ Integrable d μ ∧ μ[e t] = 0) :
    let H := fun t => weight B R (P (t+1))
    let d := fun t ω => u t ω - K t (x t ω - e t ω)
    μ[total Q R x u T] - μ[total Q R z r T] =
      (∫ ω, ∑ t ∈ range T, H t (d t ω) (d t ω) ∂μ) ∧
    μ[total Q R z r T] ≤ μ[total Q R x u T] := by
  intro H d
  let f := fun t ω => (A (x t ω) + B (u t ω)) - (A (z t ω) + B (r t ω))
  let sq := fun t ω => H t (d t ω) (d t ω)
  let cross := fun t ω => 2 * (P (t+1) (w t ω) (f t ω) - H t (K t (e t ω)) (d t ω))
  have zero (t) (ht : t < T) : Integrable (cross t) μ ∧ μ[cross t] = 0 := by
    obtain ⟨hi, hw, hf, hw0⟩ := fresh t ht
    obtain ⟨hi', he, hd, he0⟩ := post t ht
    obtain ⟨i₁, z₁⟩ := vanishes (P (t+1)) hi hw hf hw0
    let k := (K t).toContinuousLinearMap
    have hk : μ[k ∘ e t] = 0 := by
      erw [k.integral_comp_comm he, he0, map_zero]
    obtain ⟨i₂, z₂⟩ := vanishes (H t) (hi'.comp k.measurable measurable_id)
      (k.integrable_comp he) hd hk
    refine ⟨(i₁.sub i₂).const_mul _, ?_⟩
    unfold cross
    erw [integral_const_mul, integral_sub i₁ i₂, z₁, z₂, sub_zero, mul_zero]
  have path (ω : Ω) (n : ℕ) (hn : n ≤ T) :
      total Q R x u n ω - total Q R z r n ω +
      (P n (x n ω) (x n ω) - P n (z n ω) (z n ω)) =
      (∑ t ∈ range n, sq t ω) + ∑ t ∈ range n, cross t ω := by
    induction n with
    | zero => simp [total, init]
    | succ n ih =>
      obtain ⟨hs,hk,hp⟩ := ric n hn
      have h := compare_step Q hr hs hk (x n ω) (z n ω) (w n ω) (e n ω)
        (u n ω) (r n ω) (feedback n hn ω)
      dsimp only at h
      rw [← dyn n hn ω, ← opt n hn ω, ← hp] at h
      simp only [total, sum_range_succ] at ih ⊢
      unfold sq cross
      linarith only [h, ih (Nat.le_of_succ_le hn)]
  let noise := fun ω => ∑ t ∈ range T, cross t ω
  have int : Integrable noise μ := integrable_finsetSum _ fun t ht => (zero t (mem_range.mp ht)).1
  have mean : μ[noise] = 0 := by
    unfold noise
    rw [integral_finsetSum _ fun t ht => (zero t (mem_range.mp ht)).1]
    exact sum_eq_zero fun t ht => (zero t (mem_range.mp ht)).2
  have eq : μ[total Q R x u T] - μ[total Q R z r T] =
      (∫ ω, ∑ t ∈ range T, sq t ω ∂μ) := by
    erw [← integral_sub comp refcost, ← sub_zero (∫ ω, _ ∂μ), ← mean,
      ← integral_sub (comp.sub refcost) int]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => sub_eq_iff_eq_add.mpr
      (by simpa [terminal, noise] using path ω T le_rfl)
  refine ⟨eq, sub_nonneg.mp ?_⟩
  rw [eq]
  apply integral_nonneg
  intro ω
  refine sum_nonneg fun t ht => ?_
  exact add_nonneg (hr.2 (d t ω)) ((ric t (mem_range.mp ht)).1.2 (B (d t ω)))

end
end ControlSolutions.LQG
