module

public import OCOSolutions.Transport
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Exercise 6.2. A lower bound for exact mixed feedback

A measurable state stores the learner's random tape and the full transcript.
An alternative environment lowers coordinate i by ε z (1-z) against common
uniform noise z. Its observation is a smooth deformation of the null observation.

The proof uses a squared potential instead of relative entropy. Compare the
square of expected mass on arm i to its expectation under the null. The
one-step transport inequality controls the entire cost of changing one
observation law, even for an arbitrary bounded measurable continuation.
-/

open MeasureTheory Set Finset
open OCOSolutions.Transport
noncomputable section
namespace OCOSolutions.SimplexBandit

variable {S : Type*} [MeasurableSpace S] {d : ℕ}

structure Player (S : Type*) [MeasurableSpace S] (d : ℕ) where
  play : S → Fin d → ℝ
  nonneg : ∀ s i, 0 ≤ play s i
  total : ∀ s, ∑ i, play s i = 1
  update : S → ℝ → S
  hm : ∀ i, Measurable (fun s => play s i)
  hu : Measurable (Function.uncurry update)

variable (P : Player S d) (i : Fin d) (ε : ℝ)

theorem unit (s : S) : P.play s i ≤ 1 :=
  (single_le_sum (f := P.play s) (fun j _ => P.nonneg s j) (mem_univ i)).trans_eq (P.total s)

def follow (s : S) (z : ℝ) : S :=
  P.update s (z - ε * P.play s i * z * (1-z))

theorem follow_meas : Measurable (Function.uncurry (follow P i ε)) :=
  P.hu.comp (measurable_fst.prodMk (measurable_snd.sub
    (((measurable_const.mul ((P.hm i).comp measurable_fst)).mul measurable_snd).mul
      (measurable_const.sub measurable_snd))))

/-- Expected cumulative mass on coordinate i, given a state. -/
def mass : ℕ → S → ℝ
  | 0, _ => 0
  | t+1, s => P.play s i + ∫ z, mass t (follow P i ε s z) ∂noise

theorem mass_meas (t : ℕ) : Measurable (mass P i ε t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [mass]
    exact (P.hm i).add ((ih.comp (follow_meas P i ε)).stronglyMeasurable.integral_prod_right'
      (ν := noise)).measurable

theorem mass_bounds (t : ℕ) (s : S) : 0 ≤ mass P i ε t s ∧ mass P i ε t s ≤ t := by
  induction t generalizing s with
  | zero => simp [mass]
  | succ t ih =>
    let g := fun z => mass P i ε t (follow P i ε s z)
    have hm : Measurable g := (mass_meas P i ε t).comp
      ((follow_meas P i ε).comp (measurable_const.prodMk measurable_id))
    have hi : Integrable g noise := Integrable.of_bound hm.aestronglyMeasurable t
      (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_of_nonneg (ih (follow P i ε s z)).1] using
          (show ‖g z‖ ≤ (t:ℝ) by rw [Real.norm_of_nonneg (ih _).1]; exact (ih _).2))
    have hh := integral_mono hi (integrable_const (t:ℝ)) (fun z => (ih _).2)
    rw [integral_const, probReal_univ, one_smul] at hh
    rw [mass, Nat.cast_succ, add_comm (t:ℝ)]
    exact ⟨add_nonneg (P.nonneg _ _) (integral_nonneg fun z => (ih _).1),
      add_le_add (unit P i s) hh⟩

theorem mass_int {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    (t : ℕ) {s : A → S} (hs : Measurable s) :
    Integrable (fun a => mass P i ε t (s a)) μ := by
  apply Integrable.of_bound ((mass_meas P i ε t).comp hs).aestronglyMeasurable t
  exact Filter.Eventually.of_forall fun a => by
    rw [Function.comp_apply, Real.norm_of_nonneg (mass_bounds P i ε t (s a)).1]
    exact (mass_bounds P i ε t (s a)).2

theorem null_total (t : ℕ) (s : S) : ∑ j, mass P j 0 t s = t := by
  induction t generalizing s with
  | zero => simp [mass]
  | succ t ih =>
    simp only [mass, follow, zero_mul, sub_zero, sum_add_distrib, P.total]
    have hm : Measurable (P.update s) :=
      P.hu.comp (measurable_const.prodMk measurable_id)
    rw [← integral_finsetSum _ (fun j _ => mass_int P j 0 t hm)]
    simp only [ih, integral_const, probReal_univ, one_smul, Nat.cast_succ, add_comm]

private theorem step_algebra (x t m v c : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 ≤ t) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (h : m^2 ≤ t * (1 + c * t) * v + c * t^2 * x^2) :
    (x+m)^2 ≤ (t+1) * (1 + c * (t+1)) * (x+v) := by
  by_cases ht' : t = 0
  · subst t
    have : m = 0 := by nlinarith
    subst m
    nlinarith [mul_nonneg hc hx, mul_nonneg hc hv]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne ht (Ne.symm ht'))
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ t+1 by positivity)
  have h₂ : 0 ≤ (t+1)*t*(1+c*t)*(x-x^2) :=
    mul_nonneg (by positivity) (by nlinarith)
  have h₃ : 0 ≤ (t+1)*t*c*(x+v) := by positivity
  nlinarith only [h₁,h₂,h₃,sq_nonneg (t*x-m)]

theorem compare_mass (he : 0 ≤ ε ∧ ε ≤ 1/2) (t : ℕ) (s : S) :
    (mass P i ε t s)^2 ≤ (t:ℝ) * (1 + 2/3 * ε^2 * t) * mass P i 0 t s := by
  induction t generalizing s with
  | zero => simp [mass]
  | succ t ih =>
    let g := fun z => mass P i ε t (P.update s z)
    let v := fun z => mass P i 0 t (P.update s z)
    let C := (t:ℝ) * (1 + 2/3 * ε^2 * t)
    have hu : Measurable (P.update s) :=
      P.hu.comp (measurable_const.prodMk measurable_id)
    have hg : Measurable g := (mass_meas P i ε t).comp hu
    have hi : Integrable (fun z => g z ^ 2) noise := by
      apply Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable ((t:ℝ)^2)
      exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (mass_bounds P i ε t _).1 (mass_bounds P i ε t _).2 2
    have hv : Integrable v noise := mass_int P i 0 t hu
    have hs := integral_mono hi (hv.const_mul C) (fun z => ih (P.update s z))
    rw [integral_const_mul] at hs
    have ha : 0 ≤ ε * P.play s i ∧ ε * P.play s i ≤ 1/2 :=
      ⟨mul_nonneg he.1 (P.nonneg _ _), (mul_le_of_le_one_right he.1 (unit P i s)).trans he.2⟩
    have H := square_transport g hg t (ε * P.play s i) (by positivity)
      (fun z => mass_bounds P i ε t _) ha
    rw [mass, mass, Nat.cast_succ]
    simp only [show follow P i 0 s = P.update s by funext z; simp [follow]]
    refine step_algebra _ _ _ _ _ (P.nonneg s i) (unit P i s) (by positivity)
      (integral_nonneg fun z => (mass_bounds P i 0 t _).1) (by positivity) ?_
    refine H.trans ?_
    exact add_le_add hs (le_of_eq (by ring))

/-- The loss vector is fixed once i and the sequence of z's are fixed. -/
def loss (z : ℝ) (j : Fin d) : ℝ := if i = j then z - ε*z*(1-z) else z

def gap (s : S) (z : ℝ) : ℝ := ε*z*(1-z)*(1-P.play s i)

theorem feedback (s : S) (z : ℝ) :
    ∑ j, P.play s j * loss i ε z j = z - ε * P.play s i * z * (1-z) := by
  have h (j : Fin d) : P.play s j * loss i ε z j =
      P.play s j * z - if i = j then P.play s j * (ε*z*(1-z)) else 0 := by
    by_cases h : i = j <;> simp [h, loss, mul_sub]
  simp only [h, sum_sub_distrib, ← sum_mul, P.total, one_mul, sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem admissible (he : 0 ≤ ε ∧ ε ≤ 1/2) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) (j : Fin d) :
    0 ≤ loss i ε z i ∧ loss i ε z i ≤ loss i ε z j ∧ loss i ε z j ≤ 1 := by
  have h : 0 ≤ ε*z*(1-z) := mul_nonneg (mul_nonneg he.1 hz.1.le) (sub_nonneg.mpr hz.2)
  have H : ε*z*(1-z) ≤ z := (mul_le_of_le_one_right (mul_nonneg he.1 hz.1.le)
    (sub_le_self _ hz.1.le)).trans (mul_le_of_le_one_left hz.1.le (by linarith [he.2]))
  by_cases hi : i = j
  · subst j; simp [loss]; constructor <;> linarith [hz.2]
  · simp [loss, hi]; exact ⟨by linarith, by linarith, hz.2⟩

theorem gap_eq (s : S) (z : ℝ) :
    gap P i ε s z = (∑ j, P.play s j * loss i ε z j) - loss i ε z i := by
  rw [feedback]
  simp only [gap, loss, ite_true]
  ring

def regret : List ℝ → S → ℝ
  | [], _ => 0
  | z :: zs, s => gap P i ε s z + regret zs (follow P i ε s z)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem play_int {s : Ω → S} (hs : Measurable s) :
    Integrable (fun ω => 1 - P.play (s ω) i) μ := by
  refine (integrable_const (1:ℝ)).sub ?_
  apply Integrable.of_bound ((P.hm i).comp hs).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun ω => by
    rw [Function.comp_apply, Real.norm_of_nonneg (P.nonneg (s ω) i)]
    exact unit P i _

theorem regret_int (zs : List ℝ) {s : Ω → S} (hs : Measurable s) :
    Integrable (fun ω => regret P i ε zs (s ω)) μ := by
  induction zs generalizing s with
  | nil => exact integrable_const 0
  | cons z zs ih =>
    exact ((play_int P i μ hs).const_mul (ε*z*(1-z))).add
      (ih ((follow_meas P i ε).comp (hs.prodMk measurable_const)))

private theorem mean_bump : (∫ z, ε*z*(1-z) ∂noise) = ε/6 := by
  have h (z : ℝ) : HasDerivAt (fun x => ε*(x^2/2-x^3/3)) (ε*z*(1-z)) z := by
    have H := hasDerivAt_id' z
    convert (((H.pow 2).div_const 2).sub ((H.pow 3).div_const 3)).const_mul ε using 1
    ring
  rw [noise, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h z)
      ((by fun_prop : Continuous (fun z : ℝ => ε*z*(1-z))).intervalIntegrable _ _)]
  ring

/-- The discount shape enters only through its mean. Here `next` is the
state transition, `M` the expected cumulative weight on arm `i`, and `R`
the regret on a fixed noise path. The two recurrences allow both the
quadratic and triangular discounts to use the same Fubini argument. -/
theorem average_le_of_discount
    (next : S → ℝ → S) (δ : ℝ → ℝ) {c : ℝ}
    (hnxt : Measurable (Function.uncurry next)) (hδ : Continuous δ)
    (hmean : (∫ z, δ z ∂noise) = c)
    (M : ℕ → S → ℝ) (R : List ℝ → S → ℝ)
    (hM0 : ∀ x, M 0 x = 0)
    (hM : ∀ n x, M (n+1) x = P.play x i + ∫ z, M n (next x z) ∂noise)
    (hR0 : ∀ x, R [] x = 0)
    (hR : ∀ z zs x, R (z :: zs) x = δ z * (1 - P.play x i) + R zs (next x z))
    (iM : ∀ n {x : Ω × ℝ → S}, Measurable x → Integrable (fun p => M n (x p)) (μ.prod noise))
    (iR : ∀ zs {x : Ω → S}, Measurable x → Integrable (fun ω => R zs (x ω)) μ)
    (t : ℕ) (s : Ω → S) (hs : Measurable s) (U : ℝ)
    (h : ∀ zs : List ℝ, zs.length = t → (∀ z ∈ zs, z ∈ Ioc (0:ℝ) 1) →
      (∫ ω, R zs (s ω) ∂μ) ≤ U) :
    c * (t - ∫ ω, M t (s ω) ∂μ) ≤ U := by
  induction t generalizing s U with
  | zero =>
    simpa [hR0, hM0] using h [] rfl (by simp)
  | succ t ih =>
    let nextS := fun (ω : Ω) (z : ℝ) => next (s ω) z
    have hn : Measurable (Function.uncurry nextS) :=
      hnxt.comp ((hs.comp measurable_fst).prodMk measurable_snd)
    let F := fun (ω : Ω) (z : ℝ) => M t (nextS ω z)
    have hF : Integrable (Function.uncurry F) (μ.prod noise) := iM t hn
    let b := ∫ ω, 1 - P.play (s ω) i ∂μ
    have hp : Integrable (fun ω => P.play (s ω) i) μ := by
      simpa only [Pi.sub_def, sub_sub_cancel] using (integrable_const (μ := μ) (1:ℝ)).sub (play_int P i μ hs)
    have hb : b = 1 - ∫ ω, P.play (s ω) i ∂μ := by
      simp [b, integral_sub (integrable_const _) hp]
    have hbump : Integrable δ noise :=
      hδ.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hu : (∫ z, δ z*b + c * (t - ∫ ω, F ω z ∂μ) ∂noise) ≤ ∫ _z, U ∂noise := by
      refine integral_mono_ae ((hbump.mul_const b).add
        (((integrable_const _).sub hF.integral_prod_right).const_mul _)) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
        with z hz
      have hs' : Measurable (fun ω => nextS ω z) := hn.comp (measurable_id.prodMk measurable_const)
      rw [add_comm, ← le_sub_iff_add_le]
      apply ih _ hs'
      intro zs hzs good
      have h' := h (z :: zs) (by simp [hzs]) (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hz
        · exact good y hy)
      simp only [hR] at h'
      rw [integral_add ((play_int P i μ hs).const_mul _) (iR zs hs'),
        integral_const_mul] at h'
      rw [le_sub_iff_add_le, add_comm]; exact h'
    have hzint : Integrable (fun z => ∫ ω, F ω z ∂μ) noise := hF.integral_prod_right
    have hi : Integrable (fun z => c * (t - ∫ ω, F ω z ∂μ)) noise :=
      ((integrable_const _).sub hzint).const_mul _
    rw [integral_add (hbump.mul_const b) hi, integral_mul_const, hmean,
      integral_const_mul, integral_sub (integrable_const _) hzint,
      ← integral_integral_swap hF, hb] at hu
    simp only [integral_const, probReal_univ, one_smul] at hu
    simp only [hM, Nat.cast_succ]
    have hw : Integrable (fun ω => ∫ z, M t (next (s ω) z) ∂noise) μ :=
      hF.integral_prod_left
    rw [integral_add hp hw]
    convert hu using 1
    change ((c) * ((t:ℝ) + 1 - ((∫ ω, P.play (s ω) i ∂μ) + ∫ ω, ∫ z, F ω z ∂noise ∂μ))) = _
    ring

/-- If a real number bounds the seed-averaged regret of every fixed path,
it also bounds the expected regret in the random environment. No stochastic
assumption on the learner besides measurability is used. -/
theorem average_le (t : ℕ) (s : Ω → S) (hs : Measurable s) (U : ℝ)
    (h : ∀ zs : List ℝ, zs.length = t → (∀ z ∈ zs, z ∈ Ioc (0:ℝ) 1) →
      (∫ ω, regret P i ε zs (s ω) ∂μ) ≤ U) :
    ε/6 * (t - ∫ ω, mass P i ε t (s ω) ∂μ) ≤ U := by
  exact average_le_of_discount P i μ (follow P i ε) (fun z => ε*z*(1-z))
    (follow_meas P i ε) (by fun_prop) (mean_bump ε) (mass P i ε) (regret P i ε)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun n _ hs => mass_int P i ε n hs) (fun zs _ hs => regret_int P i ε μ zs hs)
    t s hs U h

/-- Some coordinate is visited at most t/d in expectation under the null. -/
theorem light_arm (hd : 2 ≤ d) (t : ℕ) (s : Ω → S) (hs : Measurable s) :
    ∃ j, (d:ℝ) * (∫ ω, mass P j 0 t (s ω) ∂μ) ≤ t := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_contra! h
  have hh := sum_lt_sum_of_nonempty hne (fun j _ => h j)
  rw [← mul_sum, ← integral_finsetSum _ (fun j _ => mass_int P j 0 t hs)] at hh
  simp [null_total] at hh

/-- The tangent to the square at t linearizes the comparison before
averaging over the seed. -/
theorem light_mass_bound (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t)
    (he : 0 ≤ ε ∧ ε ≤ 1/2) (htune : 4 * ε^2 * t ≤ d)
    (s : Ω → S) (hs : Measurable s)
    (h : (d:ℝ) * (∫ ω, mass P i 0 t (s ω) ∂μ) ≤ t) :
    (∫ ω, mass P i ε t (s ω) ∂μ) ≤ 5/6 * t := by
  let C := 1 + 2/3 * ε^2 * t
  have ht' : (0:ℝ) < t := by positivity
  have ha (ω : Ω) : 2 * mass P i ε t (s ω) - t ≤ C * mass P i 0 t (s ω) := by
    apply le_of_mul_le_mul_left _ ht'
    unfold C
    nlinarith only [compare_mass P i ε he t (s ω), sq_nonneg (mass P i ε t (s ω) - (t:ℝ))]
  have hi := mass_int P i ε t (μ := μ) hs
  have hj := mass_int P i 0 t (μ := μ) hs
  have hk : (∫ ω, 2 * mass P i ε t (s ω) - t ∂μ) ≤
      ∫ ω, C * mass P i 0 t (s ω) ∂μ :=
    integral_mono ((hi.const_mul _).sub (integrable_const _)) (hj.const_mul _) ha
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hk
  have hn : 0 ≤ ∫ ω, mass P i 0 t (s ω) ∂μ :=
    integral_nonneg fun ω => (mass_bounds P i 0 t _).1
  have hc : C ≤ 2/3 * d := by
    have h' : (2:ℝ) ≤ d := by exact_mod_cast hd
    unfold C
    linarith
  linarith [mul_le_mul_of_nonneg_right hc hn]

/-- One oblivious sequence forces the stated regret against arm i, which
minimizes every loss separately. The bound becomes √(dT)/96 for T ≥ d. -/
theorem mixed_feedback_lower_bound (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t)
    (s : Ω → S) (hs : Measurable s) :
    ∃ (j : Fin d) (η : ℝ) (zs : List ℝ), zs.length = t ∧
      (∀ z ∈ zs, ∀ k, 0 ≤ loss j η z j ∧ loss j η z j ≤ loss j η z k ∧ loss j η z k ≤ 1) ∧
      Real.sqrt ((min t d : ℕ) * (t:ℝ)) / 96 <
        ∫ ω, regret P j η zs (s ω) ∂μ := by
  let n : ℝ := ↑(min t d : ℕ)
  have hn : 0 < n := by unfold n; positivity
  have hnt : n ≤ (t:ℝ) := by unfold n; exact_mod_cast min_le_left t d
  have hnd : n ≤ (d:ℝ) := by unfold n; exact_mod_cast min_le_right t d
  have ht' : (0:ℝ) < t := by positivity
  let η := Real.sqrt n / (2 * Real.sqrt t)
  have hpos : 0 < η := by unfold η; positivity
  have he : 0 ≤ η ∧ η ≤ 1/2 := by
    refine ⟨hpos.le, ?_⟩
    unfold η
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.sqrt_le_sqrt hnt]
  have htune : 4 * η^2 * t ≤ d := by
    unfold η
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt ht'.le]
    field_simp
    linarith
  obtain ⟨j, hj⟩ := light_arm P μ hd t s hs
  have hM := light_mass_bound P j η μ hd t ht he htune s hs hj
  have hx : Real.sqrt (n*t) / 96 = η * t / 48 := by
    rw [Real.sqrt_mul hn.le]
    unfold η
    field_simp
    nlinarith [Real.sq_sqrt ht'.le]
  by_contra! h
  have hb := average_le P j η μ t s hs (Real.sqrt (n*t) / 96) (fun zs hlen hz =>
    h j η zs hlen (fun z hm => admissible j η he (hz z hm)))
  rw [hx] at hb
  nlinarith only [mul_le_mul_of_nonneg_left hM he.1, hb, mul_pos hpos ht']

end OCOSolutions.SimplexBandit
