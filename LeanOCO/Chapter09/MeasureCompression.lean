module

public import LeanOCO.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sample compression for general data laws

The decoder is represented by its error set on a fresh example. We allow
it to use both the selected positions and their values. For each fixed
set of positions the bad event must be measurable. Fubini's theorem
then separates the selected examples from the independent tests.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open MeasureTheory Finset Real
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
variable {m k : ℕ}

/-- The decoded classifier has large error yet agrees with the full sample. -/
def compressionBad (I : Finset (Fin m)) (err : (I → Z) → Set Z) (ε : ℝ) :
    Set (Fin m → Z) :=
  {s | ε < μ.real (err (fun i => s i)) ∧ ∀ i, s i ∉ err (fun j => s j)}

/-- Fix the positions before observing the sample. Their complement
contributes one independent test for each of the m − |I| positions. -/
theorem measure_fixed_compression (I : Finset (Fin m)) (err : (I → Z) → Set Z)
    (hset : ∀ a, MeasurableSet (err a)) {ε : ℝ} (he : ε ≤ 1)
    (hbad : MeasurableSet (compressionBad μ I err ε)) :
    (Measure.pi (fun _ : Fin m => μ)).real (compressionBad μ I err ε) ≤
      (1-ε)^(m-I.card) := by
  let p : Fin m → Prop := fun i => i ∈ I
  let : DecidablePred p := fun i => inferInstanceAs (Decidable (i ∈ I))
  let J := {i : Fin m // ¬p i}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Z) p
  let P := Measure.pi (fun _ : Subtype p => μ)
  let Q := Measure.pi (fun _ : J => μ)
  let E := e.symm ⁻¹' compressionBad μ I err ε
  have hE : MeasurableSet E := e.symm.measurable hbad
  have hp : MeasurePreserving e (Measure.pi (fun _ : Fin m => μ)) (P.prod Q) :=
    by
      convert! measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin m => Z)
        (fun _ => μ) p using 1
      all_goals
        unfold P Q
        congr 2
        exact Subsingleton.elim _ _
  have hc : Fintype.card J = m - I.card := by
    unfold J
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have eq : Fintype.card (Subtype p) = Fintype.card I := Fintype.card_congr (Equiv.refl _)
    rw [eq, Fintype.card_coe]
  have hn := pow_nonneg (sub_nonneg.mpr he) (m-I.card)
  have hsection (a : I → Z) :
      Q.real (Prod.mk a ⁻¹' E) ≤ (1-ε)^(m-I.card) := by
    have test (b : J → Z) (hb : b ∈ Prod.mk a ⁻¹' E) :
        ε < μ.real (err a) ∧ ∀ i, b i ∉ err a := by
      let s := e.symm (a,b)
      have hs : s ∈ compressionBad μ I err ε := hb
      have ha : (fun i : I => s i) = a := congrArg Prod.fst (e.apply_symm_apply (a,b))
      have hb' : (fun i : J => s i) = b := congrArg Prod.snd (e.apply_symm_apply (a,b))
      change ε < μ.real (err (fun i : I => s i)) ∧
        ∀ i, s i ∉ err (fun j : I => s j) at hs
      rw [ha] at hs
      refine ⟨hs.1, ?_⟩
      intro i
      rw [← hb']
      exact hs.2 i
    by_cases hr : ε < μ.real (err a)
    · have hsub : Prod.mk a ⁻¹' E ⊆ Set.univ.pi (fun _ : J => (err a)ᶜ) :=
        fun b hb i _ => (test b hb).2 i
      refine (measureReal_mono (μ := Q) hsub).trans ?_
      unfold Q
      rw [measureReal_def, Measure.pi_pi, prod_const, card_univ, hc, ENNReal.toReal_pow]
      change (μ.real (err a)ᶜ)^(m-I.card) ≤ _
      apply pow_le_pow_left₀ measureReal_nonneg
      rw [probReal_compl_eq_one_sub (hset a)]
      linarith only [hr]
    · have hzero : Prod.mk a ⁻¹' E = ∅ :=
        Set.eq_empty_of_forall_notMem fun b hb => hr (test b hb).1
      rw [hzero, measureReal_empty]
      exact hn
  have hbound : (P.prod Q) E ≤ ENNReal.ofReal ((1-ε)^(m-I.card)) := by
    rw [Measure.prod_apply hE]
    calc
      _ ≤ ∫⁻ _ : I → Z, ENNReal.ofReal ((1-ε)^(m-I.card)) ∂P := by
        apply lintegral_mono
        intro a
        exact (ENNReal.ofReal_toReal (measure_ne_top Q (Prod.mk a ⁻¹' E))).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hsection a))
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hrew : (P.prod Q) E =
      Measure.pi (fun _ : Fin m => μ) (compressionBad μ I err ε) := by
    rw [← hp.map_eq, MeasurableEquiv.map_apply]
    have eq : e ⁻¹' E = compressionBad μ I err ε := by
      ext s
      simp only [E, Set.mem_preimage, e.symm_apply_apply]
    rw [eq]
  rw [hrew] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal hn)

/-- Theorem 9.9, with the exact binomial coefficient and held-out exponent.
The learner may choose its compression subset after seeing all the data. -/
theorem measure_compression_tail (err : ∀ I : Finset (Fin m), (I → Z) → Set Z)
    (hset : ∀ I a, MeasurableSet (err I a)) {ε : ℝ} (he : ε ≤ 1)
    (hbad : ∀ I : Finset (Fin m), I.card = k → MeasurableSet (compressionBad μ I (err I) ε)) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {s | ∃ I : Finset (Fin m), I.card = k ∧ s ∈ compressionBad μ I (err I) ε} ≤
      (m.choose k : ℝ) * (1-ε)^(m-k) := by
  let S := (univ : Finset (Fin m)).powersetCard k
  let F := fun I : Finset (Fin m) => compressionBad μ I (err I) ε
  refine le_trans (measureReal_mono (s₂ := ⋃ I ∈ S, F I) ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le S F).trans ?_)
  · rintro s ⟨I,hI,hs⟩
    exact Set.mem_iUnion₂.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ I,hI⟩, hs⟩
  have h (I : Finset (Fin m)) (hi : I ∈ S) :
      (Measure.pi (fun _ : Fin m => μ)).real (F I) ≤ (1-ε)^(m-k) := by
    have hc := (mem_powersetCard.mp hi).2
    simpa only [hc] using measure_fixed_compression μ I (err I) (hset I) he (hbad I hc)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  simp only [S, card_powersetCard, card_univ, Fintype.card_fin]

/-- The probability of an error larger than the book's bound is at most δ. -/
theorem measure_compression_book (err : ∀ I : Finset (Fin m), (I → Z) → Set Z)
    (hset : ∀ I a, MeasurableSet (err I a)) (hk : 0 < k) (hm : k < m)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hbad : ∀ I : Finset (Fin m), I.card = k →
      MeasurableSet (compressionBad μ I (err I) (8*k*log (m/δ)/m))) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {s | ∃ I : Finset (Fin m), I.card = k ∧
        s ∈ compressionBad μ I (err I) (8*k*log (m/δ)/m)} ≤ δ := by
  have hmp : 0 < m := Nat.zero_lt_of_lt hm
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1/2 ≤ log (m / δ) := by
    have ha := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at ha
    have hb : (2 : ℝ) ≤ m / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith only [ha, log_le_log (by norm_num : (0 : ℝ) < 2) hb]
  let ε := 8 * k * log (m / δ) / m
  have he : ε * m = 8 * k * log (m / δ) := div_mul_cancel₀ _ (by positivity)
  by_cases hl' : 1 ≤ ε
  · have hz : {s | ∃ I : Finset (Fin m), I.card = k ∧
        s ∈ compressionBad μ I (err I) ε} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro s ⟨I,_,hs⟩
      have hub : μ.real (err I (fun i => s i)) ≤ 1 :=
        (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq probReal_univ
      exact (not_lt.mpr (hub.trans hl')) hs.1
    rw [hz, measureReal_empty]
    exact hδ.le
  have hn : 0 ≤ log (m / δ) := by linarith
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hbound : k * log m + log (1/δ) ≤ ε * (m-k : ℕ) := by
    have h4 : 4 * (k : ℝ) ≤ m := by
      linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (8 : ℝ)*k), he,
        mul_le_mul_of_nonneg_right (le_of_not_ge hl') (by positivity : (0 : ℝ) ≤ m)]
    have he' : ε * k ≤ ε * m / 2 := by
      have hm' : (k : ℝ) ≤ m / 2 := by linarith
      linarith only [mul_le_mul_of_nonneg_left hm' hε]
    have hlog : k * log m + log (1/δ) ≤ k * log (m / δ) := by
      rw [one_div, log_inv, log_div (by positivity) hδ.ne']
      linarith only [mul_le_mul_of_nonpos_right hk' (log_nonpos hδ.le hδ')]
    rw [Nat.cast_sub hm.le]
    linarith only [he, he', hlog, mul_nonneg (by positivity : (0 : ℝ) ≤ k) hn]
  refine (measure_compression_tail μ err hset (le_of_not_ge hl') hbad).trans ?_
  have hchoose : (m.choose k : ℝ) ≤ (m : ℝ)^k := by exact_mod_cast Nat.choose_le_pow m k
  have hex : (1-ε)^(m-k) ≤ exp (-(ε * (m-k : ℕ))) := by
    have hu : 1-ε ≤ exp (-ε) := by linarith only [add_one_le_exp (-ε)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hl')) hu (m-k)).trans_eq ?_
    rw [← exp_nat_mul, mul_neg, mul_comm]
  refine (mul_le_mul hchoose hex (pow_nonneg (sub_nonneg.mpr (le_of_not_ge hl')) _)
    (by positivity)).trans ?_
  rw [← exp_log (by positivity : 0 < (m : ℝ)^k), log_pow, ← exp_add,
    ← exp_log hδ, exp_le_exp]
  rw [one_div, log_inv] at hbound
  linarith only [hbound]

end LeanOCO.Chapter09
