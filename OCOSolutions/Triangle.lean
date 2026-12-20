module

public import LeanOptimization.Sampling.AdaptiveComparison
public import OCOSolutions.SimplexBandit
public import OCOSolutions.Coin

@[expose] public section

/-!
# Exercise 6.2. A hidden triangular discount

The expected weight on a single future arm is a bounded test function of
each earlier observation. The two-interval coin comparison bounds its
squared expectation under the alternative by a null expectation plus
the squared bias. We sum over candidate arms, then over test rounds.
The state of the player includes its entire random tape.
-/

open MeasureTheory Set Finset
open OCOSolutions.Transport (noise)
open OCOSolutions.SimplexBandit (Player unit play_int)

noncomputable section
set_option autoImplicit false
namespace OCOSolutions.Triangle

variable {S : Type*} [MeasurableSpace S] {d : ℕ}
variable (P : Player S d) (i : Fin d) (ε : ℝ)

/-- The actual scalar feedback is identified in `feedback`. -/
def follow (s : S) (z : ℝ) : S :=
  P.update s (z - ε * P.play s i * min z (1-z))

theorem follow_meas : Measurable (Function.uncurry (follow P i ε)) :=
  P.hu.comp (measurable_fst.prodMk (measurable_snd.sub
    ((measurable_const.mul ((P.hm i).comp measurable_fst)).mul
      (measurable_snd.min (measurable_const.sub measurable_snd)))))

/-- Expected weight on arm i exactly r observations from now. -/
def forecast : ℕ → S → ℝ
  | 0, s => P.play s i
  | r+1, s => ∫ z, forecast r (follow P i ε s z) ∂noise

theorem forecast_meas (r : ℕ) : Measurable (forecast P i ε r) := by
  induction r with
  | zero => exact P.hm i
  | succ r ih =>
    simp only [forecast]
    exact ((ih.comp (follow_meas P i ε)).stronglyMeasurable.integral_prod_right'
      (ν := noise)).measurable

theorem forecast_bounds (r : ℕ) (s : S) :
    0 ≤ forecast P i ε r s ∧ forecast P i ε r s ≤ 1 := by
  induction r generalizing s with
  | zero => exact ⟨P.nonneg s i, unit P i s⟩
  | succ r ih =>
    let g := fun z => forecast P i ε r (follow P i ε s z)
    have hm : Measurable g := (forecast_meas P i ε r).comp
      ((follow_meas P i ε).comp (measurable_const.prodMk measurable_id))
    have hi : Integrable g noise := by
      apply Integrable.of_bound hm.aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (ih (follow P i ε s z)).1]
        exact (ih _).2
    have hh := integral_mono hi (integrable_const (1:ℝ)) (fun z => (ih _).2)
    rw [integral_const, probReal_univ, one_smul] at hh
    rw [forecast]
    exact ⟨integral_nonneg fun z => (ih _).1, hh⟩

private theorem play_sq_sum (s : S) : ∑ i, P.play s i ^ 2 ≤ 1 := by
  have h (j : Fin d) : P.play s j ^ 2 ≤ P.play s j := by
    rw [sq]
    exact mul_le_of_le_one_right (P.nonneg _ _) (unit P j s)
  exact (sum_le_sum (fun j _ => h j)).trans_eq (P.total s)

/-- With r earlier observations, the squared forecasts summed over all
candidate arms can grow by at most r ε². The next state on the right of
the one-step comparison uses the same null observation for every arm. -/
theorem forecast_sq_sum (he : 0 ≤ ε ∧ ε ≤ 1/2) (r : ℕ) (s : S) :
    ∑ j, (forecast P j ε r s)^2 ≤ 1 + r * ε^2 := by
  have hu (x : S) : Measurable (P.update x) :=
    P.hu.comp (measurable_const.prodMk measurable_id)
  have step (j : Fin d) (k : ℕ) (x : S) :
      forecast P j ε (k+1) x ^ 2 ≤
        (∫ z, forecast P j ε k (P.update x z) ^ 2 ∂noise) + (ε * P.play x j)^2 := by
    have ha : 0 ≤ ε * P.play x j ∧ ε * P.play x j ≤ 1/2 :=
      ⟨mul_nonneg he.1 (P.nonneg _ _), (mul_le_of_le_one_right he.1 (unit P j x)).trans he.2⟩
    rw [forecast]
    exact Coin.square_coin (fun z => forecast P j ε k (P.update x z))
      ((forecast_meas P j ε k).comp (hu x)) _ (fun z => forecast_bounds P j ε k _) ha
  have total (x : S) : ∑ j, (ε * P.play x j)^2 ≤ ε^2 := by
    simp only [mul_pow, ← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (play_sq_sum P x)
  simpa using LeanOptimization.Sampling.sum_sq_forecast_le noise (fun _ => P.update)
    (fun j => forecast P j ε) (fun j _ x => (ε * P.play x j)^2) (fun _ => ε^2)
    (B := 1) (fun _ => hu) (fun j => forecast_meas P j ε)
    (fun x => by simpa only [forecast] using play_sq_sum P x) step (fun _ => total) r s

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


/-- Increasing the test horizon by one adds just the last forecast. -/
theorem mass_last (t : ℕ) (s : S) :
    mass P i ε (t+1) s = mass P i ε t s + forecast P i ε t s := by
  induction t generalizing s with
  | zero => simp [mass, forecast]
  | succ t ih =>
    have hm : Measurable (follow P i ε s) :=
      (follow_meas P i ε).comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun z => forecast P i ε t (follow P i ε s z)) noise := by
      apply Integrable.of_bound ((forecast_meas P i ε t).comp hm).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        rw [Function.comp_apply, Real.norm_of_nonneg (forecast_bounds P i ε t _).1]
        exact (forecast_bounds P i ε t _).2
    rw [mass, mass, forecast]
    simp only [ih]
    rw [integral_add (mass_int P i ε t hm) hi, add_assoc]

/-- Sum the forecast estimate over test rounds. The tangent inequality
3q/2 ≤ q² + 9/16 avoids taking any square root before averaging. -/
theorem sum_mass (he : 0 ≤ ε ∧ ε ≤ 1/2) (t : ℕ) (s : S) :
    3/2 * ∑ j, mass P j ε t s ≤
      (t:ℝ) * (1 + d * (9/16 : ℝ)) + (t:ℝ) * (t - 1 : ℝ) / 2 * ε^2 := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    have h : 3/2 * ∑ j, forecast P j ε t s ≤
        ∑ j, ((forecast P j ε t s)^2 + 9/16) := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => by nlinarith only [sq_nonneg (forecast P j ε t s - 3/4)]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [mass_last, sum_add_distrib, mul_add, Nat.cast_succ]
    linarith only [ih, h, forecast_sq_sum P ε he t s]

/-- The loss vector is fixed once i and the sequence of z's are fixed. -/
def loss (z : ℝ) (j : Fin d) : ℝ := if i = j then z - ε * min z (1-z) else z

def gap (s : S) (z : ℝ) : ℝ := ε * min z (1-z)*(1-P.play s i)

theorem feedback (s : S) (z : ℝ) :
    ∑ j, P.play s j * loss i ε z j = z - ε * P.play s i * min z (1-z) := by
  have h (j : Fin d) : P.play s j * loss i ε z j =
      P.play s j * z - if i = j then P.play s j * (ε * min z (1-z)) else 0 := by
    by_cases h : i = j <;> simp [h, loss, mul_sub]
  simp only [h, sum_sub_distrib, ← sum_mul, P.total, one_mul, sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem admissible (he : 0 ≤ ε ∧ ε ≤ 1/2) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) (j : Fin d) :
    0 ≤ loss i ε z i ∧ loss i ε z i ≤ loss i ε z j ∧ loss i ε z j ≤ 1 := by
  have hz' : 0 ≤ min z (1-z) := le_min hz.1.le (sub_nonneg.mpr hz.2)
  have h : 0 ≤ ε * min z (1-z) := mul_nonneg he.1 hz'
  have H : ε * min z (1-z) ≤ z :=
    (mul_le_of_le_one_left hz' (by linarith [he.2])).trans (min_le_left _ _)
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

theorem regret_int (zs : List ℝ) {s : Ω → S} (hs : Measurable s) :
    Integrable (fun ω => regret P i ε zs (s ω)) μ := by
  induction zs generalizing s with
  | nil => exact integrable_const 0
  | cons z zs ih =>
    exact ((play_int P i μ hs).const_mul (ε * min z (1-z))).add
      (ih ((follow_meas P i ε).comp (hs.prodMk measurable_const)))

/-- If a real number bounds the seed-averaged regret of every fixed path,
it also bounds the expected regret in the random environment. No stochastic
assumption on the learner besides measurability is used. -/
theorem average_le (t : ℕ) (s : Ω → S) (hs : Measurable s) (U : ℝ)
    (h : ∀ zs : List ℝ, zs.length = t → (∀ z ∈ zs, z ∈ Ioc (0:ℝ) 1) →
      (∫ ω, regret P i ε zs (s ω) ∂μ) ≤ U) :
    ε/4 * (t - ∫ ω, mass P i ε t (s ω) ∂μ) ≤ U := by
  induction t generalizing s U with
  | zero =>
    simpa [regret, mass] using h [] rfl (by simp)
  | succ t ih =>
    let nextS := fun (ω : Ω) (z : ℝ) => follow P i ε (s ω) z
    have hn : Measurable (Function.uncurry nextS) :=
      (follow_meas P i ε).comp ((hs.comp measurable_fst).prodMk measurable_snd)
    let F := fun (ω : Ω) (z : ℝ) => mass P i ε t (nextS ω z)
    have hF : Integrable (Function.uncurry F) (μ.prod noise) := mass_int P i ε t hn
    let b := ∫ ω, 1 - P.play (s ω) i ∂μ
    have hp : Integrable (fun ω => P.play (s ω) i) μ := by
      simpa only [Pi.sub_def, sub_sub_cancel] using (integrable_const (μ := μ) (1:ℝ)).sub (play_int P i μ hs)
    have hb : b = 1 - ∫ ω, P.play (s ω) i ∂μ := by
      simp [b, integral_sub (integrable_const _) hp]
    have hbump : Integrable (fun z => ε * min z (1-z)) noise :=
      (by fun_prop : Continuous (fun z : ℝ => ε * min z (1-z))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hu : (∫ z, ε * min z (1-z)*b + ε/4 * (t - ∫ ω, F ω z ∂μ) ∂noise) ≤ ∫ _z, U ∂noise := by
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
      simp only [regret, gap] at h'
      rw [integral_add ((play_int P i μ hs).const_mul _) (regret_int P i ε μ zs hs'),
        integral_const_mul] at h'
      rw [le_sub_iff_add_le, add_comm]; exact h'
    have hzint : Integrable (fun z => ∫ ω, F ω z ∂μ) noise := hF.integral_prod_right
    have hi : Integrable (fun z => ε/4 * (t - ∫ ω, F ω z ∂μ)) noise :=
      ((integrable_const _).sub hzint).const_mul _
    rw [integral_add (hbump.mul_const b) hi, integral_mul_const, Coin.mean_discount,
      integral_const_mul, integral_sub (integrable_const _) hzint,
      ← integral_integral_swap hF, hb] at hu
    simp only [integral_const, probReal_univ, one_smul] at hu
    simp only [mass, Nat.cast_succ]
    have hw : Integrable (fun ω => ∫ z, mass P i ε t (follow P i ε (s ω) z) ∂noise) μ :=
      hF.integral_prod_left
    rw [integral_add hp hw]
    convert hu using 1
    change ((ε/4) * ((t:ℝ) + 1 - ((∫ ω, P.play (s ω) i ∂μ) + ∫ ω, ∫ z, F ω z ∂noise ∂μ))) = _
    ring


/-- Even when discounted, some arm gets less than three quarters of
the total weight in expectation over play and the initial seed. -/
theorem light_arm (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t)
    (he : 0 ≤ ε ∧ ε ≤ 1/2) (htune : 9 * ε^2 * t ≤ d)
    (s : Ω → S) (hs : Measurable s) :
    ∃ j, (∫ ω, mass P j ε t (s ω) ∂μ) < 3/4 * t := by
  let C := (t:ℝ) * (1 + d * (9/16 : ℝ)) + (t:ℝ) * (t - 1 : ℝ) / 2 * ε^2
  have hi (j : Fin d) := mass_int P j ε t (μ := μ) hs
  have hu : (∫ ω, 3/2 * ∑ j, mass P j ε t (s ω) ∂μ) ≤ ∫ _ : Ω, C ∂μ :=
    integral_mono ((integrable_finsetSum _ (fun j _ => hi j)).const_mul _) (integrable_const _)
      (fun ω => sum_mass P ε he t (s ω))
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j), integral_const,
    probReal_univ, one_smul] at hu
  by_contra! h
  have hl := sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  have ht' : (0:ℝ) < t := by positivity
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold C at hu
  linarith only [hl, hu, ht', mul_le_mul_of_nonneg_right hd' ht'.le,
    mul_le_mul_of_nonneg_right htune ht'.le, mul_nonneg ht'.le (sq_nonneg ε)]

/-- One oblivious sequence forces the stated regret against arm j, which
minimizes every loss separately. The bound becomes √(dT)/48 for T ≥ d. -/
theorem mixed_feedback_lower_bound (hd : 2 ≤ d) (t : ℕ) (ht : 0 < t)
    (s : Ω → S) (hs : Measurable s) :
    ∃ (j : Fin d) (η : ℝ) (zs : List ℝ), zs.length = t ∧
      (∀ z ∈ zs, ∀ k, 0 ≤ loss j η z j ∧ loss j η z j ≤ loss j η z k ∧ loss j η z k ≤ 1) ∧
      Real.sqrt ((min t d : ℕ) * (t:ℝ)) / 48 <
        ∫ ω, regret P j η zs (s ω) ∂μ := by
  exact of_light_arm (fun η he htune => light_arm P η μ hd t ht he htune s hs)
where
  /-- Both arguments use the same discount and averaging step. Only the
  estimate on the expected mass of an arm depends on the argument. -/
  of_light_arm (hlight : ∀ η : ℝ, 0 ≤ η ∧ η ≤ 1/2 → 9 * η^2 * t ≤ d →
      ∃ j, (∫ ω, mass P j η t (s ω) ∂μ) < 3/4 * t) :
      ∃ (j : Fin d) (η : ℝ) (zs : List ℝ), zs.length = t ∧
        (∀ z ∈ zs, ∀ k, 0 ≤ loss j η z j ∧ loss j η z j ≤ loss j η z k ∧ loss j η z k ≤ 1) ∧
        Real.sqrt ((min t d : ℕ) * (t:ℝ)) / 48 <
          ∫ ω, regret P j η zs (s ω) ∂μ := by
    let n : ℝ := ↑(min t d : ℕ)
    have hn : 0 < n := by unfold n; positivity
    have hnt : n ≤ (t:ℝ) := by unfold n; exact_mod_cast min_le_left t d
    have hnd : n ≤ (d:ℝ) := by unfold n; exact_mod_cast min_le_right t d
    have ht' : (0:ℝ) < t := by positivity
    let η := Real.sqrt n / (3 * Real.sqrt t)
    have hpos : 0 < η := by unfold η; positivity
    have he : 0 ≤ η ∧ η ≤ 1/2 := by
      refine ⟨hpos.le, ?_⟩
      unfold η
      rw [div_le_iff₀ (by positivity)]
      linarith only [Real.sqrt_nonneg (t:ℝ), Real.sqrt_le_sqrt hnt]
    have htune : 9 * η^2 * t ≤ d := by
      unfold η
      rw [div_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt ht'.le]
      field_simp
      linarith
    obtain ⟨j, hM⟩ := hlight η he htune
    have hx : Real.sqrt (n*t) / 48 = η * t / 16 := by
      rw [Real.sqrt_mul hn.le]
      unfold η
      field_simp
      nlinarith [Real.sq_sqrt ht'.le]
    by_contra! h
    have hb := average_le P j η μ t s hs (Real.sqrt (n*t) / 48) (fun zs hlen hz =>
      h j η zs hlen (fun z hm => admissible j η he (hz z hm)))
    rw [hx] at hb
    nlinarith only [mul_lt_mul_of_pos_left hM hpos, hb]

/-- Shared final step for the elementary and entropy arguments in Exercise 6.2. -/
alias lower_bound_of_light_arm := mixed_feedback_lower_bound.of_light_arm

end OCOSolutions.Triangle
