module

public import LeanControl.Gaussian
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Kalman gain computed before observing the data

For Theorem 10.7 of *Introduction to Online Control*. The covariance of
a random vector is identified by its scalar projections. First solve the
purely deterministic matrix recursion. Then verify that it gives precisely
the regression in the Gaussian filter, even for nonlinear feedback.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Gaussian

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

abbrev CovOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  StrongDual ℝ E →ₗ[ℝ] E

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The covariance of the image under B, written as B S Bᵀ. -/
def pushCov (B : E →L[ℝ] F) (S : CovOp E) : CovOp F where
  toFun a := B (S (a ∘L B))
  map_add' a b := by
    have h : (a + b) ∘L B = a ∘L B + b ∘L B := rfl
    rw [h, map_add, map_add]
  map_smul' c a := by
    have h : (c • a) ∘L B = c • (a ∘L B) := rfl
    simp only [h, map_smul, RingHom.id_apply]

/-- The gain is A S Cᵀ (C S Cᵀ + R)⁻¹. -/
def GainEquation (A : E →L[ℝ] E) (C : E →L[ℝ] F) (S : CovOp E) (R : CovOp F)
    (L : F →L[ℝ] E) : Prop :=
  ∀ b : StrongDual ℝ F, L (C (S (b ∘L C)) + R b) = A (S (b ∘L C))

/-- Invertibility is a consequence of positive sensor noise. -/
theorem gain_exists [FiniteDimensional ℝ F] (A : E →L[ℝ] E) (C : E →L[ℝ] F)
    (S : CovOp E) (R : CovOp F) (hs : ∀ a : StrongDual ℝ E, 0 ≤ a (S a))
    (hr : ∀ a : StrongDual ℝ F, a ≠ 0 → 0 < a (R a)) :
    ∃ L : F →L[ℝ] E, GainEquation A C S R L := by
  let e : Module.Dual ℝ F ≃ₗ[ℝ] StrongDual ℝ F := LinearMap.toContinuousLinearMap
  let M := pushCov C S + R
  have inj : Function.Injective M := by
    intro u v eq
    by_contra ne
    let b := u - v
    have hp : 0 < b (M b) := by
      change 0 < b (C (S (b ∘L C)) + R b)
      rw [map_add]
      exact add_pos_of_nonneg_of_pos (hs (b ∘L C)) (hr b (sub_ne_zero.mpr ne))
    have hz : M b = 0 := by rw [show b = u - v from rfl, map_sub, eq, sub_self]
    rw [hz, map_zero] at hp
    exact lt_irrefl _ hp
  let J := M.comp e.toLinearMap
  have one : Function.Injective J := inj.comp e.injective
  have onto : Function.Surjective J :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq).mp one
  let inv := (LinearEquiv.ofBijective J ⟨one, onto⟩).symm
  let T : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E :=
    { toFun := fun b => b ∘L C
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
  let K := A.toLinearMap.comp (S.comp (T.comp (e.toLinearMap.comp inv.toLinearMap)))
  refine ⟨LinearMap.toContinuousLinearMap K, ?_⟩
  intro b
  change A (S (T (e (inv (M b))))) = A (S (T b))
  have h : J (inv (M b)) = M b :=
    (LinearEquiv.ofBijective J ⟨one, onto⟩).apply_symm_apply _
  have hb : e (inv (M b)) = b := inj h
  rw [hb]

/-- The error covariance recursion in its sum-of-squares form. -/
def nextCov (A : E →L[ℝ] E) (C : E →L[ℝ] F) (Q : CovOp E) (R : CovOp F)
    (S : CovOp E) (L : F →L[ℝ] E) : CovOp E :=
  pushCov (A - L.comp C) S + (pushCov (-L) R + Q)

/-- The entire gain sequence depends only on the two system maps and the
two noise covariance operators. The initial state is known. -/
theorem gains_in_advance [FiniteDimensional ℝ F] (A : E →L[ℝ] E) (C : E →L[ℝ] F)
    (Q : CovOp E) (R : CovOp F) (hq : ∀ a : StrongDual ℝ E, 0 ≤ a (Q a))
    (hr : ∀ a : StrongDual ℝ F, a ≠ 0 → 0 < a (R a)) :
    ∃ (S : ℕ → CovOp E) (L : ℕ → F →L[ℝ] E), S 0 = 0 ∧
      ∀ n, GainEquation A C (S n) R (L n) ∧ S (n+1) = nextCov A C Q R (S n) (L n) := by
  let Pos := {S : CovOp E // ∀ a : StrongDual ℝ E, 0 ≤ a (S a)}
  let K (s : Pos) := (gain_exists A C s.val R s.property hr).choose
  have nn (b : StrongDual ℝ F) : 0 ≤ b (R b) := by
    by_cases h : b = 0
    · simp [h]
    exact (hr b h).le
  let step (s : Pos) : Pos := ⟨nextCov A C Q R s.val (K s), by
    intro a
    let B := A - (K s).comp C
    change 0 ≤ a (B (s.val (a ∘L B)) + ((-K s) (R (a ∘L (-K s))) + Q a))
    rw [map_add, map_add]
    exact add_nonneg (s.property (a ∘L B)) (add_nonneg (nn (a ∘L (-K s))) (hq a))⟩
  let seq : ℕ → Pos := Nat.rec (motive := fun _ => Pos)
    ⟨0, by intro a; simp⟩ (fun _ s => step s)
  exact ⟨fun n => (seq n).val, fun n => K (seq n), rfl, fun n =>
    ⟨(gain_exists A C (seq n).val R (seq n).property hr).choose_spec, rfl⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Matrix equality tested against all pairs of scalar projections. -/
def CovLaw (P : Measure Ω) (X : Ω → E) (S : CovOp E) : Prop :=
  ∀ a b : StrongDual ℝ E, cov[a ∘ X, b ∘ X; P] = a (S b)

private theorem sum_cov [IsProbabilityMeasure P] {X Y U V : Ω → ℝ}
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (xv : IndepFun X V P) (yu : IndepFun Y U P) :
    cov[X + Y, U + V; P] = cov[X, U; P] + cov[Y, V; P] := by
  rw [covariance_add_left hx hy (hu.add hv), covariance_add_right hx hu hv,
    covariance_add_right hy hu hv, xv.covariance_eq_zero hx hv,
    yu.covariance_eq_zero hy hu, add_zero, zero_add]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [CompleteSpace F] [SecondCountableTopology F]

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem sum_law {X : Ω → E} {V : Ω → F} {S : CovOp E} {R : CovOp F}
    (B : E →L[ℝ] F) (gx : HasGaussianLaw X P) (gv : HasGaussianLaw V P)
    (ind : IndepFun X V P) (cx : CovLaw P X S) (cv : CovLaw P V R) :
    HasGaussianLaw (fun ω => B (X ω) + V ω) P ∧
    CovLaw P (fun ω => B (X ω) + V ω) (pushCov B S + R) := by
  have := gx.isProbabilityMeasure
  have pair : IndepFun (B ∘ X) V P := ind.comp B.measurable measurable_id
  refine ⟨(pair.hasGaussianLaw (gx.map B) gv).fun_add, ?_⟩
  intro a b
  have eq (c : StrongDual ℝ F) :
      c ∘ (fun ω => B (X ω) + V ω) = (c ∘L B) ∘ X + c ∘ V := by
    funext ω
    exact map_add c _ _
  rw [eq, eq, sum_cov (gx.map (a ∘L B)).memLp_two (gv.map a).memLp_two
    (gx.map (b ∘L B)).memLp_two (gv.map b).memLp_two
    (ind.comp (a ∘L B).measurable b.measurable)
    (ind.symm.comp a.measurable (b ∘L B).measurable), cx, cv]
  exact (map_add a (B (S (b ∘L B))) (R b)).symm

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Independence removes all three mixed terms in the cross covariance.
This proves the normal equations used by the Gaussian update. -/
theorem innovation_regression {D W : Ω → E} {V : Ω → F}
    {A : E →L[ℝ] E} {C : E →L[ℝ] F} {L : F →L[ℝ] E} {S : CovOp E} {R : CovOp F}
    (gd : HasGaussianLaw D P) (gw : HasGaussianLaw W P) (gv : HasGaussianLaw V P)
    (fresh : IndepFun D (fun ω => (W ω, V ω)) P) (wv : IndepFun W V P)
    (cd : CovLaw P D S) (cv : CovLaw P V R) (gain : GainEquation A C S R L) :
    Regression P (fun ω => A (D ω) + W ω) (fun ω => C (D ω) + V ω) L := by
  have := gd.isProbabilityMeasure
  have dw : IndepFun D W P := fresh.comp measurable_id measurable_fst
  have dv : IndepFun D V P := fresh.comp measurable_id measurable_snd
  have sensor := (sum_law C gd gv dv cd cv).2
  intro a b
  have xeq : a ∘ (fun ω => A (D ω) + W ω) = (a ∘L A) ∘ D + a ∘ W := by
    funext ω
    exact map_add a _ _
  have yeq : b ∘ (fun ω => C (D ω) + V ω) = (b ∘L C) ∘ D + b ∘ V := by
    funext ω
    exact map_add b _ _
  rw [sensor, xeq, yeq, sum_cov (gd.map (a ∘L A)).memLp_two (gw.map a).memLp_two
    (gd.map (b ∘L C)).memLp_two (gv.map b).memLp_two
    (dv.comp (a ∘L A).measurable b.measurable)
    (dw.symm.comp a.measurable (b ∘L C).measurable),
    (wv.comp a.measurable b.measurable).covariance_eq_zero
      (gw.map a).memLp_two (gv.map b).memLp_two, add_zero, cd]
  exact congrArg a (gain b).symm

omit [CompleteSpace F] [SecondCountableTopology F] in
/-- The deterministic covariance recursion gives the law of the actual
error, even when the control inputs depend on past observations. -/
theorem error_covariance {A : E →L[ℝ] E} {C : E →L[ℝ] F}
    {Q S : CovOp E} {R : CovOp F} (L : F →L[ℝ] E)
    {D D' W : Ω → E} {V : Ω → F}
    (gd : HasGaussianLaw D P) (gw : HasGaussianLaw W P) (gv : HasGaussianLaw V P)
    (fresh : IndepFun D (fun ω => (W ω, V ω)) P) (wv : IndepFun W V P)
    (cd : CovLaw P D S) (cw : CovLaw P W Q) (cv : CovLaw P V R)
    (step : ∀ ω, D' ω = A (D ω) + W ω - L (C (D ω) + V ω)) :
    HasGaussianLaw D' P ∧ CovLaw P D' (nextCov A C Q R S L) := by
  let B := A - L.comp C
  let N := fun ω => (-L) (V ω) + W ω
  have dn : IndepFun D N P :=
    fresh.comp measurable_id (((-L).measurable.comp measurable_snd).add measurable_fst)
  obtain ⟨gn, cn⟩ := sum_law (-L) gv gw wv.symm cv cw
  have eq : D' = fun ω => B (D ω) + N ω := by
    funext ω
    rw [step, map_add]
    change A (D ω) + W ω - (L (C (D ω)) + L (V ω)) =
      A (D ω) - L (C (D ω)) + (-L (V ω) + W ω)
    abel
  rw [eq]
  exact sum_law B gd gn dn cd cn

/-- Theorem 10.7, with no regression hypothesis on the gains. Take the
sequences supplied by 'gains_in_advance'. A known initial state, fresh
independent noises with the given covariances, the observation history
and the displayed update now imply the conditional expectation identity.
The proof also identifies the error covariance at every time. -/
theorem bayes_from_covariances {G : Type*} [MeasurableSpace G]
    (A : E →L[ℝ] E) (C : E →L[ℝ] F)
    (Q : CovOp E) (R : CovOp F)
    (S : ℕ → CovOp E) (L : ℕ → F →L[ℝ] E)
    (zero : S 0 = 0) (recursion : ∀ n, GainEquation A C (S n) R (L n) ∧
      S (n+1) = nextCov A C Q R (S n) (L n))
    (x w : ℕ → Ω → E) (y v : ℕ → Ω → F)
    (H : ℕ → Ω → G) (m : ℕ → G → E) (b : ℕ → F × G → E)
    (hx : ∀ n, Measurable (x n)) (int : ∀ n, Integrable (x n) P)
    (hw : ∀ n, Measurable (w n)) (hv : ∀ n, Measurable (v n))
    (hh : ∀ n, Measurable (H n)) (hm : ∀ n, Measurable (m n)) (hb : ∀ n, Measurable (b n))
    (history : ∀ n, MeasurableSpace.comap (H (n+1)) inferInstance =
      MeasurableSpace.comap (fun ω => (y n ω, H n ω)) inferInstance)
    (dyn : ∀ n ω, x (n+1) ω = A (x n ω) + b n (y n ω, H n ω) + w n ω)
    (obs : ∀ n ω, y n ω = C (x n ω) + v n ω)
    (init : ∀ ω, x 0 ω = m 0 (H 0 ω))
    (gw : ∀ n, HasGaussianLaw (w n) P) (gv : ∀ n, HasGaussianLaw (v n) P)
    (ew : ∀ n, P[w n] = 0) (ev : ∀ n, P[v n] = 0)
    (cw : ∀ n, CovLaw P (w n) Q) (cv : ∀ n, CovLaw P (v n) R)
    (wv : ∀ n, IndepFun (w n) (v n) P)
    (fresh : ∀ n, IndepFun (fun ω => (x n ω, H n ω)) (fun ω => (w n ω, v n ω)) P)
    (update : ∀ n ω, m (n+1) (H (n+1) ω) = A (m n (H n ω)) + b n (y n ω, H n ω) +
      L n (y n ω - C (m n (H n ω)))) :
    (∀ n, P[x (n+1) | MeasurableSpace.comap (H (n+1)) inferInstance] =ᵐ[P]
      (m (n+1) ∘ H (n+1))) ∧
    ∀ n, CovLaw P (x n - m n ∘ H n) (S n) := by
  have := (gw 0).isProbabilityMeasure
  let D (n : ℕ) := x n - m n ∘ H n
  have z : D 0 = fun _ => 0 := by
    funext ω
    exact sub_eq_zero.mpr (init ω)
  have gz : HasGaussianLaw (D 0) P := by
    rw [z]
    exact (gw 0).map_fun (0 : E →L[ℝ] E)
  have df (n : ℕ) : IndepFun (D n) (fun ω => (w n ω, v n ω)) P := by
    have ht : Measurable (fun p : E × G => p.1 - m n p.2) :=
      measurable_fst.sub ((hm n).comp measurable_snd)
    exact (fresh n).comp ht measurable_id
  have law (n : ℕ) : HasGaussianLaw (D n) P ∧ CovLaw P (D n) (S n) := by
    induction n with
    | zero =>
      refine ⟨gz, ?_⟩
      rw [z, zero]
      intro a b'
      change cov[fun _ => a 0, fun _ => b' 0; P] = a 0
      rw [covariance_const_left, map_zero]
    | succ n ih =>
      rw [(recursion n).2]
      apply error_covariance (L n) ih.1 (gw n) (gv n) (df n) (wv n) ih.2 (cw n) (cv n)
      intro ω
      simp only [D, Pi.sub_apply, Function.comp_apply, dyn, update, obs, map_sub, map_add]
      abel
  refine ⟨bayes_filter A C x w y v H m b L hx int hw hv hh hm hb history dyn obs
    ?_ ?_ fresh ?_ update, fun n => (law n).2⟩
  · refine ⟨gz, ?_, ?_⟩
    · change IndepFun (D 0) (H 0) P
      rw [z]
      exact indepFun_const_left 0 _
    · change P[D 0] = 0
      rw [z]
      simp
  · intro n
    exact ⟨(wv n).hasGaussianLaw (gw n) (gv n), ew n, ev n⟩
  · intro n
    exact innovation_regression (law n).1 (gw n) (gv n) (df n) (wv n)
      (law n).2 (cv n) (recursion n).1

end
end LeanOptimization.OnlineControl.Gaussian
