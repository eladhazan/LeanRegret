module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Follow the perturbed leader with exponential noise

Hazan, *Introduction to Online Convex Optimization*, Algorithm 18 and
Theorem 5.10. A single product sample is reused for every round. Losses
are fixed independently of that sample. The expert order breaks ties.

Two applications of exponential memorylessness suffice. A translation
of the winning coordinate proves stability without conditioning on a
random threshold. For the penalty, sum the excesses above log(n)/η,
then cancel their expected sum against the comparator's perturbation.
-/

@[expose] public section

namespace LeanOCO.Chapter05.ExpertFPL

open MeasureTheory Real Finset Filter
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {η : ℝ}

/-- The exponential law, specified by its survival function. -/
def IsExponential (μ : Measure ℝ) (η : ℝ) : Prop :=
  ∀ a : ℝ, μ (Set.Ici a) = ENNReal.ofReal (exp (-η * max a 0))

/-- Inverse-transform sampling from the uniform distribution on (0,1]. -/
noncomputable def exponential (η : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun u => -log u / η)

instance exponential_probability (η : ℝ) : IsProbabilityMeasure (exponential η) := by
  constructor
  have hm : Measurable (fun u => -log u / η) := measurable_log.neg.div_const η
  unfold exponential
  rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, volume_Ioc, sub_zero, ENNReal.ofReal_one]

theorem exponential_law (hη : 0 < η) : IsExponential (exponential η) η := by
  intro a
  have ht : exp (-η * max a 0) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (le_max_right _ _))
  have he : (fun u => -log u / η) ⁻¹' Set.Ici a ∩ Set.Ioc 0 1 =
      Set.Ioc 0 (exp (-η * max a 0)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Ioc, le_div_iff₀ hη]
    constructor
    · rintro ⟨hl, hp, hu⟩
      refine ⟨hp, (log_le_iff_le_exp hp).mp ?_⟩
      rcases le_total a 0 with ha | ha
      · rw [max_eq_right ha, mul_zero]
        exact log_nonpos hp.le hu
      · rw [max_eq_left ha]
        linarith
    · rintro ⟨hp, hu⟩
      exact ⟨by linarith [(log_le_iff_le_exp hp).mpr hu,
        mul_le_mul_of_nonneg_left (le_max_left a 0) hη.le], hp, hu.trans ht⟩
  have hm : Measurable (fun u => -log u / η) := measurable_log.neg.div_const η
  unfold exponential
  rw [Measure.map_apply hm measurableSet_Ici,
    Measure.restrict_apply (measurableSet_Ici.preimage hm),
    he, volume_Ioc, sub_zero]

/-- Memorylessness as an equality of measures, including all Borel events. -/
theorem IsExponential.restrict_eq (h : IsExponential μ η) {q : ℝ} (hq : 0 ≤ q) :
    μ.restrict (Set.Ici q) =
      ENNReal.ofReal (exp (-η * q)) • μ.map (fun x => x + q) := by
  apply Measure.ext_of_Ici
  intro a
  have he : (fun x => x + q) ⁻¹' Set.Ici a = Set.Ici (a - q) := by
    ext x
    exact (sub_le_iff_le_add).symm
  have hm : max a q = q + max (a - q) 0 := by
    rcases le_total a q with ha | ha
    · rw [max_eq_right ha, max_eq_right (sub_nonpos.mpr ha), add_zero]
    · rw [max_eq_left ha, max_eq_left (sub_nonneg.mpr ha), add_sub_cancel]
  rw [Measure.restrict_apply measurableSet_Ici, Set.Ici_inter_Ici, h,
    max_eq_left (hq.trans (le_max_right _ _)), hm, mul_add, exp_add,
    ENNReal.ofReal_mul (exp_pos _).le, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_id'.add_const q) measurableSet_Ici, he, h]

private theorem excess_integral (h : IsExponential μ η) {q : ℝ} (hq : 0 ≤ q)
    {f : ℝ → ℝ} (hf : Measurable f) (hz : ∀ x ≤ 0, f x = 0) :
    (∫ x, f (x - q) ∂μ) = exp (-η * q) * ∫ x, f x ∂μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici q)
    (fun x hx => hz _ (sub_nonpos.mpr (le_of_not_ge hx))),
    h.restrict_eq hq, integral_smul_measure, ENNReal.toReal_ofReal (exp_pos _).le,
    smul_eq_mul, integral_map (f := fun x => f (x - q)) (measurable_id'.add_const q).aemeasurable
      (hf.comp (measurable_id'.sub_const q)).aestronglyMeasurable]
  simp

/-- No moment assumption is needed. First use the shift by one to bound
all capped first moments, then pass to their limit. -/
theorem IsExponential.integrable (h : IsExponential μ η) (hη : 0 < η) :
    Integrable (fun x : ℝ => max x 0) μ := by
  let c (n : ℕ) (x : ℝ) := min (max x 0) (n : ℝ)
  have cm (n : ℕ) : Measurable (c n) := (measurable_id'.max measurable_const).min measurable_const
  have cb (n : ℕ) (x : ℝ) : ‖c n x‖ ≤ (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity)]
    exact min_le_right _ _
  have ci (n : ℕ) : Integrable (c n) μ :=
    (integrable_const _).mono' (cm n).aestronglyMeasurable (.of_forall (cb n))
  have cap (n : ℕ) : (∫ x, c n x ∂μ) ≤ 1 / (1 - exp (-η)) := by
    have cs : Integrable (fun x => c n (x - 1)) μ :=
      (integrable_const _).mono' ((cm n).comp (measurable_id'.sub_const 1)).aestronglyMeasurable
        (.of_forall fun x => cb n (x - 1))
    have hb : ∀ x, c n x ≤ 1 + c n (x - 1) := by
      intro x
      unfold c
      rw [min_def, min_def, max_def, max_def]
      split_ifs <;> linarith
    have hi := integral_mono (ci n) ((integrable_const (1 : ℝ)).add cs) hb
    have hz (x : ℝ) (hx : x ≤ 0) : c n x = 0 := by
      unfold c
      rw [max_eq_right hx, min_eq_left (by positivity)]
    simp only [Pi.add_apply] at hi
    rw [integral_add (integrable_const _) cs, integral_const, probReal_univ, one_smul,
      excess_integral h zero_le_one (cm n) hz, mul_one] at hi
    rw [le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)))]
    linarith
  refine integrable_of_tendsto (G := c) (.of_forall fun x => ?_)
    (fun n => (ci n).aestronglyMeasurable) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max x 0))]
      with n hn using (min_eq_left hn).symm
  · refine ne_of_lt (lt_of_le_of_lt (liminf_le_of_frequently_le
      (Eventually.frequently (.of_forall fun n => ?_))) (ENNReal.ofReal_lt_top
      (r := 1 / (1 - exp (-η)))))
    rw [← ofReal_integral_norm_eq_lintegral_enorm (ci n)]
    apply ENNReal.ofReal_le_ofReal
    have hn (x : ℝ) : ‖c n x‖ = c n x := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity)]
    simp_rw [hn]
    exact cap n

/-- The product distribution for the one sample at initialization. -/
noncomputable abbrev noise (ι : Type*) [Fintype ι] (μ : Measure ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => μ)

private def raise (i : ι) (q : ℝ) (x : ι → ℝ) (j : ι) := if j = i then x j + q else x j

omit [Fintype ι] [Nonempty ι] in
private theorem raise_measurable (i : ι) (q : ℝ) : Measurable (raise i q) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · simpa only [raise, ite_eq_left h] using (measurable_pi_apply (X := fun _ : ι => ℝ) j).add_const q
  · simpa only [raise, ite_eq_right h] using (measurable_pi_apply (X := fun _ : ι => ℝ) j)

omit [Nonempty ι] in
private theorem raise_restrict (h : IsExponential μ η) (i : ι) {q : ℝ} (hq : 0 ≤ q) :
    (noise ι μ).restrict (Set.univ.pi (fun j => if j = i then Set.Ici q else Set.univ)) =
      ENNReal.ofReal (exp (-η * q)) • (noise ι μ).map (raise i q) := by
  let k (j : ι) (x : ℝ) := if j = i then x + q else x
  have mk (j : ι) : AEMeasurable (k j) μ := by
    by_cases hj : j = i
    · simpa only [k, ite_eq_left hj] using (measurable_id'.add_const q).aemeasurable (μ := μ)
    · simpa only [k, ite_eq_right hj] using (measurable_id' (α := ℝ)).aemeasurable (μ := μ)
  unfold noise
  change _ = _ • (Measure.pi (fun _ : ι => μ)).map (fun x j => k j (x j))
  rw [Measure.restrict_pi_pi, Measure.pi_map_pi mk]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    ← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _
      (fun j => (μ.restrict (if j = i then Set.Ici q else Set.univ)) (s j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, μ.map (k j) (s j)) =
      ∏ j ∈ univ.erase i, (μ.restrict (if j = i then Set.Ici q else Set.univ)) (s j) := by
    apply prod_congr rfl
    intro j hj
    have hj' := ne_of_mem_erase hj
    have hk : k j = id := by ext x; simp [k, hj']
    rw [hk, Measure.map_id, ite_eq_right hj', Measure.restrict_univ]
  have hk : k i = fun x => x + q := by ext x; simp [k]
  rw [he, ite_eq_left rfl, hk, h.restrict_eq hq, Measure.smul_apply, smul_eq_mul]
  ac_rfl

omit [Nonempty ι] in
private theorem raise_mass (h : IsExponential μ η) (i : ι) {q : ℝ} (hq : 0 ≤ q)
    {A B : Set (ι → ℝ)} (hb : MeasurableSet B) (hsub : A ⊆ raise i q ⁻¹' B) :
    exp (-η * q) * (noise ι μ).real A ≤ (noise ι μ).real B := by
  have hm := measure_mono (μ := noise ι μ) hsub
  rw [← Measure.map_apply (raise_measurable i q) hb] at hm
  have hs := mul_le_mul_right hm (ENNReal.ofReal (exp (-η * q)))
  change _ ≤ (ENNReal.ofReal (exp (-η * q)) • (noise ι μ).map (raise i q)) B at hs
  rw [← raise_restrict h i hq] at hs
  have hh := hs.trans (Measure.restrict_le_self (μ := noise ι μ) (s := _) B)
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at ht
  exact ht

noncomputable def minimizers (w x : ι → ℝ) : Finset ι := by
  classical
  exact univ.filter (fun i => ∀ j, w i - x i ≤ w j - x j)

omit [LinearOrder ι] [Nonempty ι] in
private theorem minimizing {w x : ι → ℝ} {i : ι} :
    i ∈ minimizers w x ↔ ∀ j, w i - x i ≤ w j - x j := by
  classical
  simp [minimizers]

omit [LinearOrder ι] in
theorem minimizers_nonempty (w x : ι → ℝ) : (minimizers w x).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => w j - x j) univ_nonempty
  exact ⟨i, minimizing.mpr (fun j => hi j (mem_univ _))⟩

/-- The first minimizer in the fixed expert order. -/
noncomputable def leader (w x : ι → ℝ) : ι :=
  (minimizers w x).min' (minimizers_nonempty w x)

theorem leader_min (w x : ι → ℝ) (j : ι) :
    w (leader w x) - x (leader w x) ≤ w j - x j :=
  minimizing.mp (min'_mem _ (minimizers_nonempty w x)) j

private theorem leader_iff (w x : ι → ℝ) (i : ι) :
    leader w x = i ↔ ∀ j, if j < i then w i - x i < w j - x j else w i - x i ≤ w j - x j := by
  constructor
  · rintro rfl j
    split
    · next hj =>
      refine lt_of_not_ge fun hge => ?_
      have hm : j ∈ minimizers w x := minimizing.mpr (fun k => hge.trans (leader_min w x k))
      exact hj.not_ge (min'_le _ j hm)
    · exact leader_min w x j
  · intro h
    have hm : i ∈ minimizers w x := by
      refine minimizing.mpr fun j => ?_
      specialize h j
      split at h
      · exact le_of_lt h
      · exact h
    refine le_antisymm (min'_le _ _ hm) (le_of_not_gt fun hj => ?_)
    specialize h (leader w x)
    rw [ite_eq_left hj] at h
    exact h.not_ge (leader_min w x i)

theorem leader_measurableSet (w : ι → ℝ) (i : ι) :
    MeasurableSet {x | leader w x = i} := by
  simp_rw [leader_iff, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have hm (k : ι) : Measurable (fun x : ι → ℝ => w k - x k) :=
    measurable_const.sub (measurable_pi_apply k)
  by_cases hj : j < i
  · simp only [ite_eq_left hj]
    exact measurableSet_lt (hm i) (hm j)
  · simp only [ite_eq_right hj]
    exact measurableSet_le (hm i) (hm j)

private theorem leader_raise {w g x : ι → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    {q : ℝ} (hq : g i ≤ q) (hi : leader w x = i) : leader (w + g) (raise i q x) = i := by
  rw [leader_iff] at hi ⊢
  intro j
  by_cases hj : j = i
  · subst j
    simp
  specialize hi j
  simp only [Pi.add_apply, raise, ite_true, ite_eq_right hj]
  split <;> split at hi <;> first | contradiction | linarith [hq, (hg j).1]

/-- Every expert retains at least an exp(-η) fraction of its winning
probability after a loss vector in the unit cube. -/
theorem probability_stable (h : IsExponential μ η) (w g : ι → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    exp (-η) * (noise ι μ).real {x | leader w x = i} ≤
      (noise ι μ).real {x | leader (w + g) x = i} := by
  rw [← mul_one (-η)]
  exact raise_mass h i zero_le_one (leader_measurableSet _ _)
    (fun _ hx => leader_raise hg (hg i).2 hx)

/-- The switching estimate in the proof of Theorem 5.10, multiplied by the
probability that expert i leads. Raising i's perturbation by its own loss
sends every win into the event that i wins both rounds. -/
theorem switch_probability_le_exp (h : IsExponential μ η) (w g : ι → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (noise ι μ).real {x | leader w x = i ∧ leader (w + g) x ≠ i} ≤
      (1 - exp (-η * g i)) * (noise ι μ).real {x | leader w x = i} := by
  let A := {x | leader w x = i}
  let B := {x | leader (w + g) x = i}
  have keep : exp (-η * g i) * (noise ι μ).real A ≤ (noise ι μ).real (A ∩ B) := by
    refine raise_mass h i (hg i).1 ((leader_measurableSet w i).inter
      (leader_measurableSet (w + g) i)) ?_
    intro x hx
    change leader w x = i at hx
    change leader w (raise i (g i) x) = i ∧ leader (w + g) (raise i (g i) x) = i
    refine ⟨?_, leader_raise hg le_rfl hx⟩
    have hz : ∀ j : ι, (0 : ι → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
    simpa only [add_zero] using
      (leader_raise (g := 0) (w := w) (x := x) (i := i) (q := g i) hz (hg i).1 hx)
  change (noise ι μ).real (A \ B) ≤ (1 - exp (-η * g i)) * (noise ι μ).real A
  have split_mass : (noise ι μ).real (A ∩ B) + (noise ι μ).real (A \ B) =
      (noise ι μ).real A :=
    measureReal_inter_add_sdiff (leader_measurableSet (w + g) i) (measure_ne_top _ _)
  linarith only [keep, split_mass]

/-- The linear upper bound on switching away from expert i. -/
theorem switch_probability_le (h : IsExponential μ η) (w g : ι → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (noise ι μ).real {x | leader w x = i ∧ leader (w + g) x ≠ i} ≤
      η * g i * (noise ι μ).real {x | leader w x = i} := by
  refine (switch_probability_le_exp h w g hg i).trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  linarith only [add_one_le_exp (-η * g i)]

private theorem loss_eq (w g : ι → ℝ) :
    (fun x => g (leader w x)) =
      fun x => ∑ i, {x | leader w x = i}.indicator (fun _ => g i) x := by
  ext x
  rw [sum_eq_single (leader w x)]
  · exact (Set.indicator_of_mem (by exact rfl) _).symm
  · intro j _ hj
    exact Set.indicator_of_notMem hj.symm _
  · simp

theorem loss_integrable (w g : ι → ℝ) :
    Integrable (fun x => g (leader w x)) (noise ι μ) := by
  rw [loss_eq]
  exact integrable_finsetSum _ (fun i _ =>
    (integrable_const _).indicator (leader_measurableSet w i))

private theorem loss_integral (w g : ι → ℝ) :
    (∫ x, g (leader w x) ∂noise ι μ) =
    ∑ i, (noise ι μ).real {x | leader w x = i} * g i := by
  rw [loss_eq, integral_finsetSum _ (fun i _ =>
    (integrable_const _).indicator (leader_measurableSet w i))]
  exact sum_congr rfl fun i _ => integral_indicator_const (g i) (leader_measurableSet w i)

theorem loss_stable (h : IsExponential μ η) (w g : ι → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    exp (-η) * (∫ x, g (leader w x) ∂noise ι μ) ≤
      ∫ x, g (leader (w + g) x) ∂noise ι μ := by
  rw [loss_integral, loss_integral, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (probability_stable h w g hg i) (hg i).1

private noncomputable def excess (q : ℝ) (x : ℝ) := max (x - q) 0

private theorem excess_measurable (q : ℝ) : Measurable (excess q) :=
  (measurable_id'.sub_const q).max measurable_const

private theorem excess_integrable (h : IsExponential μ η) (hη : 0 < η) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (excess q) μ := by
  apply (h.integrable hη).mono' (excess_measurable q).aestronglyMeasurable
  refine .of_forall fun x => ?_
  unfold excess
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_self x hq) le_rfl

omit [LinearOrder ι] [Nonempty ι] in
private theorem coord_integrable (h : IsExponential μ η) (hη : 0 < η) {q : ℝ} (hq : 0 ≤ q)
    (i : ι) : Integrable (fun x => excess q (x i)) (noise ι μ) :=
  ((measurePreserving_eval (fun _ : ι => μ) i).integrable_comp
    (excess_measurable q).aestronglyMeasurable).mpr (excess_integrable h hη hq)

omit [LinearOrder ι] [Nonempty ι] in
private theorem coord_integral (h : IsExponential μ η) {q : ℝ} (hq : 0 ≤ q)
    (i : ι) : (∫ x, excess q (x i) ∂noise ι μ) = exp (-η * q) * ∫ z, max z 0 ∂μ := by
  have hp := measurePreserving_eval (fun _ : ι => μ) i
  have hm := integral_map (μ := noise ι μ) hp.measurable.aemeasurable
    (excess_measurable q).aestronglyMeasurable
  rw [hp.map_eq] at hm
  refine hm.symm.trans ?_
  exact excess_integral h hq (measurable_id'.max measurable_const) (fun _ hx => max_eq_right hx)

/- The sum of the excesses above log(n)/η has exactly the same expectation
as a single perturbation. -/
omit [LinearOrder ι] in
private theorem excess_cancel (h : IsExponential μ η) (hη : 0 < η) (i : ι)
    {q : ℝ} (hq : q = log (Fintype.card ι) / η) :
    (∫ x, ∑ j : ι, excess q (x j) ∂noise ι μ) = ∫ x, excess 0 (x i) ∂noise ι μ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq' : 0 ≤ q := by
    rw [hq]
    exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hη.le
  have hq'' : -η * q = -log (Fintype.card ι) := by
    rw [hq, neg_mul, mul_div_cancel₀ _ hη.ne']
  rw [integral_finsetSum _ (fun j _ => coord_integrable h hη hq' j), coord_integral h le_rfl i]
  simp_rw [coord_integral h hq', hq'', exp_neg, exp_log hn, mul_zero, exp_zero]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne']

omit [LinearOrder ι] [Nonempty ι] in
private theorem coord_nonneg (h : IsExponential μ η) (i : ι) :
    ∀ᵐ x ∂noise ι μ, 0 ≤ x i := by
  have ha : ∀ᵐ z ∂μ, 0 ≤ z := by
    refine (ae_iff_prob_eq_one (measurableSet_setOfPred.mp measurableSet_Ici)).mpr ?_
    change μ (Set.Ici 0) = 1
    simpa using h 0
  exact (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae ha

/-- Integrating the exponential tail gives the expected positive part.
The exponential law has no mass on the negative half-line. -/
theorem IsExponential.mean (h : IsExponential μ η) (hη : 0 < η) :
    (∫ z, max z 0 ∂μ) = 1 / η := by
  have hn : (0 : ℝ → ℝ) ≤ᵐ[μ] fun z => max z 0 :=
    Eventually.of_forall (fun z => le_max_right z 0)
  calc
    _ = ∫ t in Set.Ioi (0 : ℝ), exp (-η * t) := by
      rw [(h.integrable hη).integral_eq_integral_meas_le hn]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      have hs : {z : ℝ | t ≤ max z 0} = Set.Ici t := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ici, le_max_iff, not_le.mpr ht', or_false]
      change μ.real {z : ℝ | t ≤ max z 0} = exp (-η * t)
      rw [hs, measureReal_def, h t, max_eq_left ht'.le, ENNReal.toReal_ofReal (exp_pos _).le]
    _ = 1 / η := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hη), mul_zero, exp_zero, neg_div_neg_eq]

omit [LinearOrder ι] in
/-- Exercise 7 at any positive rate. The norm on a finite product is
the maximum of the absolute coordinate values. -/
theorem expected_max_le (h : IsExponential μ η) (hη : 0 < η) :
    (∫ x, ‖x‖ ∂noise ι μ) ≤ (1 + log (Fintype.card ι)) / η := by
  let i := Classical.arbitrary ι
  let q := log (Fintype.card ι) / η
  have hq : 0 ≤ q := div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hη.le
  have hs : Integrable (fun x => ∑ j : ι, excess q (x j)) (noise ι μ) :=
    integrable_finsetSum _ fun j _ => coord_integrable h hη hq j
  have ha : ∀ᵐ x ∂noise ι μ, ∀ j, 0 ≤ x j := ae_all_iff.mpr (fun j => coord_nonneg h j)
  have hp : ∀ᵐ x ∂noise ι μ, ‖x‖ ≤ q + ∑ j : ι, excess q (x j) := by
    filter_upwards [ha] with x hx
    rw [pi_norm_le_iff_of_nonempty]
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hx j)]
    have hj : x j - q ≤ ∑ k : ι, excess q (x k) :=
      (le_max_left _ _).trans (single_le_sum (f := fun k => excess q (x k))
        (fun _ _ => le_max_right _ _) (mem_univ j))
    linarith only [hj]
  have hu := (integrable_const (μ := noise ι μ) q).add hs
  have hn : Integrable (fun x : ι → ℝ => ‖x‖) (noise ι μ) :=
    hu.mono_nonneg continuous_norm.aestronglyMeasurable (.of_forall norm_nonneg) hp
  have hi := integral_mono_ae hn hu hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (integrable_const _) hs, integral_const, probReal_univ, one_smul,
    excess_cancel h hη i (q := q) rfl, coord_integral h le_rfl i, mul_zero, exp_zero,
    one_mul, h.mean hη] at hi
  exact hi.trans_eq (by unfold q; rw [← add_div, add_comm])

omit [LinearOrder ι] in
/-- Exercise 7 for independent unit-rate exponential coordinates. -/
theorem expected_max_unit (h : IsExponential μ 1) :
    (∫ x, ‖x‖ ∂noise ι μ) ≤ 1 + log (Fintype.card ι) := by
  simpa only [div_one] using expected_max_le (ι := ι) h zero_lt_one


/-- Previous losses before round t, with t starting at zero. -/
noncomputable def past (g : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  ∑ s ∈ range t, g s

/-- Algorithm 18 uses a fixed vector x of independent exponential samples. -/
noncomputable def play (g : ℕ → ι → ℝ) (t : ℕ) (x : ι → ℝ) : ι :=
  leader (past g t) x

theorem play_optimal (g : ℕ → ι → ℝ) (t : ℕ) (x : ι → ℝ) (j : ι) :
    (∑ s ∈ range t, g s (play g t x)) - x (play g t x) ≤
      (∑ s ∈ range t, g s j) - x j := by
  simpa only [play, past, Finset.sum_apply] using leader_min (past g t) x j

/-- Pathwise be-the-leader inequality, including the negative
perturbation of the comparator. -/
theorem be_the_leader (g : ℕ → ι → ℝ) (x : ι → ℝ) (T : ℕ) (j : ι) :
    (∑ t ∈ range T, g t (play g (t + 1) x)) - x (play g 0 x) ≤
      (∑ t ∈ range T, g t j) - x j := by
  induction T generalizing j with
  | zero => exact play_optimal g 0 x j
  | succ t ih =>
    have ho := play_optimal g (t + 1) x j
    rw [sum_range_succ, sum_range_succ] at ho ⊢
    linarith only [ho, ih (play g (t + 1) x)]

private theorem play_integrable (g : ℕ → ι → ℝ) (T d : ℕ) :
    Integrable (fun x => ∑ t ∈ range T, g t (play g (t + d) x)) (noise ι μ) :=
  integrable_finsetSum _ fun _ _ => loss_integrable _ _

private theorem next_loss_bound (h : IsExponential μ η) (hη : 0 < η)
    (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    (∫ x, ∑ t ∈ range T, g t (play g (t + 1) x) ∂noise ι μ) ≤
    (∑ t ∈ range T, g t i) + log (Fintype.card ι) / η := by
  let q := log (Fintype.card ι) / η
  have hq : 0 ≤ q := div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hη.le
  let C := (∑ t ∈ range T, g t i) + q
  have hs : Integrable (fun x => ∑ j : ι, excess q (x j)) (noise ι μ) :=
    integrable_finsetSum _ fun j _ => coord_integrable h hη hq j
  have ha := coord_integrable h hη (q := 0) le_rfl i
  have hp : ∀ᵐ x ∂noise ι μ, (∑ t ∈ range T, g t (play g (t + 1) x)) + excess 0 (x i)
      ≤ C + ∑ j : ι, excess q (x j) := by
    filter_upwards [coord_nonneg h i] with x hx
    have H : x (play g 0 x) - q ≤ ∑ j : ι, excess q (x j) :=
      (le_max_left _ _).trans (single_le_sum (f := fun j => excess q (x j))
        (fun j _ => le_max_right _ _) (mem_univ (play g 0 x)))
    rw [show excess 0 (x i) = x i by simp [excess, hx]]
    unfold C
    linarith only [H, be_the_leader g x T i]
  have hi := integral_mono_ae ((play_integrable g T 1).add ha) ((integrable_const C).add hs) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (play_integrable _ _ _) ha, integral_add (integrable_const _) hs,
    integral_const, probReal_univ, one_smul, excess_cancel h hη i (q := q) rfl] at hi
  exact le_of_add_le_add_right hi

variable {g : ℕ → ι → ℝ} {T : ℕ}

/-- An exponential multiplier and a single log(n)/η penalty. -/
theorem expected_loss (h : IsExponential μ η) (hη : 0 < η)
    (hg : ∀ t < T, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    exp (-η) * (∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι μ) ≤
      (∑ t ∈ range T, g t i) + log (Fintype.card ι) / η := by
  refine le_trans ?_ (next_loss_bound h hη g T i)
  unfold play
  rw [integral_finsetSum _ (fun _ _ => loss_integrable _ _),
      integral_finsetSum _ (fun _ _ => loss_integrable _ _), mul_sum]
  apply sum_le_sum
  intro t ht
  have he : past g (t + 1) = past g t + g t := sum_range_succ _ _
  rw [he]
  exact loss_stable h _ _ (hg t (mem_range.mp ht))

omit [IsProbabilityMeasure μ] in
private theorem total_nonneg (hg : ∀ t < T, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι μ :=
  integral_nonneg (fun _ => sum_nonneg fun t ht => (hg t (mem_range.mp ht) _).1)

/-- Theorem 5.10 for an arbitrary comparator in the simplex. The
coefficient of log(n)/η improves from four to one. -/
theorem simplex_bound (h : IsExponential μ η) (hη : 0 < η)
    (hg : ∀ t < T, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (1 - η) * (∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι μ) ≤
      (∑ t ∈ range T, ∑ i, p i * g t i) + log (Fintype.card ι) / η := by
  have he : 1 - η ≤ exp (-η) := by linarith only [add_one_le_exp (-η)]
  refine (mul_le_mul_of_nonneg_right he (total_nonneg hg)).trans ?_
  have hi := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (expected_loss h hη hg i) (hp i))
  simp_rw [mul_add, mul_sum] at hi
  rw [← sum_mul, sum_add_distrib, ← sum_mul, hs, one_mul, one_mul, sum_comm] at hi
  exact hi

/-- Additive regret against every expert. -/
theorem regret_bound (h : IsExponential μ η) (hη : 0 < η)
    (hg : ∀ t < T, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι μ) - (∑ t ∈ range T, g t i) ≤
      η * T + log (Fintype.card ι) / η := by
  have he : 1 - η ≤ exp (-η) := by linarith only [add_one_le_exp (-η)]
  have hs := (mul_le_mul_of_nonneg_right he (total_nonneg hg)).trans (expected_loss h hη hg i)
  have ht : (∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι μ) ≤ (T : ℝ) := by
    have hu : ∀ x, (∑ t ∈ range T, g t (play g t x)) ≤ (T : ℝ) := by
      intro x
      simpa using sum_le_sum (s := range T) (fun t ht =>
        (hg t (mem_range.mp ht) (play g t x)).2)
    have hi := integral_mono (play_integrable (μ := μ) g T 0) (integrable_const (T : ℝ)) hu
    simpa using hi
  linarith only [hs, mul_le_mul_of_nonneg_left ht hη.le]

/-- At the learning rate in the text, regret is at most 2√(T log n). -/
theorem regret_tuned (hT : 0 < T) (hn : 1 < Fintype.card ι)
    (h : IsExponential μ (√(log (Fintype.card ι) / T)))
    (hg : ∀ t < T, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι μ) - (∑ t ∈ range T, g t i) ≤
      2 * √((T : ℝ) * log (Fintype.card ι)) := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hl : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hn)
  have hs := sqrt_pos_of_pos hl
  have hu := sqrt_pos_of_pos ht
  refine (regret_bound h (by positivity) hg i).trans_eq ?_
  rw [sqrt_div hl.le, sqrt_mul ht.le]
  field_simp
  nlinarith [sq_sqrt ht.le, sq_sqrt hl.le]

/-- Direct instance of Theorem 5.10 for the inverse-transform sampler. -/
theorem algorithm18 (hη : 0 < η) (hg : ∀ t < T, ∀ i, g t i ∈ Set.Icc (0 : ℝ) 1)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (1 - η) * (∫ x, ∑ t ∈ range T, g t (play g t x) ∂noise ι (exponential η)) ≤
      (∑ t ∈ range T, ∑ i, p i * g t i) + log (Fintype.card ι) / η :=
  simplex_bound (exponential_law hη) hη hg hp hs

end LeanOCO.Chapter05.ExpertFPL
