module

public import LeanOCO.OracleRegret.Packing
public import LeanOCO.OracleRegret.SignBlocks

/-!
# The minimax lower bound for Lipschitz losses

The learner sees the entire past sequence. Its seed is shared by all rounds.
The domain is fixed before the learner, and the loss sequence before the seed.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory Finset

variable {d T : ℕ} {G D : ℝ} {X Ω : Type*} [MeasurableSpace Ω]

private theorem block_rate {k : ℕ} (hk : 0 < k) (hkT : k ≤ T)
    (hG : 0 < G) (hD : 0 < D) :
    G * D * Real.sqrt ((k : ℝ) * T) / 20 ≤
      k * (G * D / 8 * (Real.sqrt (T / k : ℕ) / Real.sqrt 3)) := by
  have hm : 1 ≤ T / k := (Nat.le_div_iff_mul_le hk).2 (by simpa using hkT)
  have ht : T ≤ 2 * k * (T / k) := by
    nlinarith [Nat.lt_mul_div_succ T hk, Nat.mul_le_mul_left k hm]
  have hr : (T : ℝ) ≤ 2 * k * ((T / k : ℕ) : ℝ) := by exact_mod_cast ht
  have hs : 8 * Real.sqrt 3 * Real.sqrt ((k : ℝ) * T) ≤
      20 * k * Real.sqrt (T / k : ℕ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k),
      show 0 ≤ (k : ℝ) ^ 2 * ((T / k : ℕ) : ℝ) by positivity]
  have h3 : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith only [hs]

/-- Two forms of the rate, including horizons shorter than the dimension. -/
theorem capped_rate (d T : ℕ) :
    min (T : ℝ) (Real.sqrt ((d : ℝ) * T)) = Real.sqrt (((min d T : ℕ) : ℝ) * T) := by
  rcases le_total d T with h | h
  · rw [min_eq_left h, min_eq_right]
    apply Real.sqrt_le_iff.mpr
    rw [sq]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)⟩
  · rw [min_eq_right h, ← sq, Real.sqrt_sq (by positivity), min_eq_left]
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem expected_total [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : List (X → ℝ) → Ω → X)
    (hA : ∀ h, Measurable (A h)) (h : List (X → ℝ)) :
    Integrable (fun ω => totalCost (fun l f => f (A l ω)) h) μ ∧
    (∫ ω, totalCost (fun l f => f (A l ω)) h ∂μ) =
      totalCost (fun l f => ∫ ω, f (A l ω) ∂μ) h := by
  induction h with
  | nil => simp [totalCost]
  | cons f h ih =>
    have hi : Integrable (fun ω => f (A h ω)) μ :=
      (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable
        (hA h).aemeasurable).mp Integrable.of_finite
    simp only [totalCost]
    exact ⟨hi.add ih.1, by rw [integral_add hi ih.1, ih.2]⟩

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Theorem 14.5. Even with unrestricted computation and full feedback, every
randomized learner incurs this expected regret on some fixed loss sequence. -/
theorem lipschitz_lower (hd : 0 < d) (hT : 0 < T) (hG : 0 < G) (hD : 0 < D) :
    ∃ K : Set E, K.Finite ∧ K.Nonempty ∧ K.ncard = 2 ^ d ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (A : List (K → ℝ) → Ω → K),
        (∀ h, Measurable (A h)) → ∃ h : List (K → ℝ), h.length = T ∧
        (∀ f ∈ h, ∀ x y : K, |f x - f y| ≤ G * ‖x.val - y.val‖) ∧
        G * D * min (T : ℝ) (Real.sqrt ((d : ℝ) * T)) / 20 ≤
          (∫ ω, totalCost (fun l f => f (A l ω)) h ∂μ) -
            ⨅ u : K, totalCost (fun _ f => f u) h := by
  classical
  obtain ⟨p, hi, hdiam, hsep⟩ := expert_packing (d := d) hD
  let K := Set.range p
  have hf : K.Finite := Set.finite_range p
  let _ := hf.to_subtype
  refine ⟨K, hf, Set.range_nonempty p, ?_, ?_, ?_⟩
  · simp [K, Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card]
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact hdiam b c
  intro μ _ A hA
  let pay (l : List (K → ℝ)) (f : K → ℝ) := ∫ ω, f (A l ω) ∂μ
  have hodd : ∀ l f, pay l (-f) = -pay l f := by
    intro l f
    simp [pay, integral_neg]
  let q : (Fin d → Bool) → K := fun b => ⟨p b, Set.mem_range_self b⟩
  have hq : Function.Injective q := fun _ _ h => hi (congrArg Subtype.val h)
  let k := min d T
  have hk : 0 < k := lt_min hd hT
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d)))
    (n := k) (by simp [k])
  obtain ⟨h, hlen, hb, bits, hreg⟩ := sign_blocks pay hodd hq
    (show 0 ≤ G * D / 8 by positivity) (T / k) (T % k) S
  refine ⟨h, by rw [hlen, hs, Nat.div_add_mod], ?_, ?_⟩
  · intro f hmem x y
    by_cases he : x = y
    · simp [he]
    have hdxy : D / 4 ≤ ‖x.val - y.val‖ := by
      obtain ⟨b, hx⟩ := x.property
      obtain ⟨c, hy⟩ := y.property
      rw [← hx, ← hy]
      apply hsep b c
      rintro rfl
      exact he (Subtype.ext (hx.symm.trans hy))
    exact (abs_sub _ _).trans (by
      nlinarith only [hb f hmem x, hb f hmem y, mul_le_mul_of_nonneg_left hdxy hG.le])
  · rw [capped_rate, (expected_total μ A hA h).2]
    have hcmp := ciInf_le (Finite.bddBelow_range (fun u : K =>
      totalCost (fun _ f => f u) h)) (q bits)
    have hr := hreg bits (fun _ _ => rfl)
    rw [hs] at hr
    exact (block_rate hk (min_le_right d T) hG hD).trans (hr.trans
      (sub_le_sub_left hcmp _))

end LeanOCO.OracleRegret
