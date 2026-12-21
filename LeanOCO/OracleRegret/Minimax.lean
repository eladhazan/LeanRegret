module

public import LeanOCO.OracleRegret.Packing
public import LeanOCO.OracleRegret.Extension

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

/-- A separated subset suffices. The learner may play anywhere in the ambient
compact metric space. Its full loss history determines the next decision rule. -/
theorem packed_lower [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hd : 0 < d) (hT : 0 < T) (hG : 0 < G) (hD : 0 < D)
    (p : (Fin d → Bool) → X) (hsep : ∀ b c, b ≠ c → D / 4 ≤ dist (p b) (p c))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : List (X → ℝ) → Ω → X)
    (hA : ∀ h, Measurable (A h)) :
    ∃ h : List (X → ℝ), h.length = T ∧
      (∀ f ∈ h, ∀ x y, |f x - f y| ≤ G * dist x y) ∧
      G * D * min (T : ℝ) (Real.sqrt ((d : ℝ) * T)) / 20 ≤
        (∫ ω, totalCost (fun l f => f (A l ω)) h ∂μ) -
          ⨅ u : X, totalCost (fun _ f => f u) h := by
  classical
  obtain ⟨F, hneg, hlip, heq⟩ := odd_extension p hG
  have hF (f) : Continuous (F f) := by
    apply LipschitzWith.continuous (K := ⟨G, hG.le⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hlip f x y
  let pay (l : List ((Fin d → Bool) → ℝ)) (f : (Fin d → Bool) → ℝ) :=
    ∫ ω, F f (A (l.map F) ω) ∂μ
  have hodd : ∀ l f, pay l (-f) = -pay l f := by
    intro l f
    simp [pay, hneg, integral_neg]
  let k := min d T
  have hk : 0 < k := lt_min hd hT
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d)))
    (n := k) (by simp [k])
  obtain ⟨h, hlen, hb, bits, hreg⟩ := sign_blocks pay hodd
    (Function.injective_id (α := Fin d → Bool))
    (show 0 ≤ G * D / 8 by positivity) (T / k) (T % k) S
  refine ⟨h.map F, by rw [List.length_map, hlen, hs, Nat.div_add_mod],
    ?_, ?_⟩
  · intro f hf
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact hlip g
  · have hc (l : List ((Fin d → Bool) → ℝ)) :
        Continuous (fun x => totalCost (fun _ f => f x) (l.map F)) := by
      induction l with
      | nil => exact continuous_const
      | cons f l ih => exact (hF f).add ih
    have hcmp := ciInf_le (isCompact_range (hc h)).bddBelow (p bits)
    have hagree : totalCost (fun _ f => f (p bits)) (h.map F) =
        totalCost (fun _ f => f bits) h := by
      suffices ∀ l : List ((Fin d → Bool) → ℝ), (∀ f ∈ l, ∀ x, |f x| ≤ G * D / 8) →
          totalCost (fun _ f => f (p bits)) (l.map F) = totalCost (fun _ f => f bits) l from
        this h hb
      intro l
      induction l with
      | nil => intro _; rfl
      | cons f l ih =>
        intro bound
        have fbound := bound f List.mem_cons_self
        have hfl (b c) : |f b - f c| ≤ G * dist (p b) (p c) := by
          by_cases he : b = c
          · simp [he]
          exact (abs_sub _ _).trans (by
            nlinarith only [fbound b, fbound c, mul_le_mul_of_nonneg_left (hsep _ _ he) hG.le])
        rw [List.map_cons, totalCost, totalCost, heq f hfl bits,
          ih (fun g hg => bound g (List.mem_cons_of_mem _ hg))]
    rw [hagree] at hcmp
    rw [capped_rate, (extended_total μ A hA F hF h).2]
    have hr := hreg bits (fun _ _ => rfl)
    rw [hs] at hr
    exact (block_rate hk (min_le_right d T) hG hD).trans (hr.trans
      (sub_le_sub_left hcmp _))

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Theorem 14.5 on the finite packing. Even with unrestricted computation and full feedback, every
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
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hf.isCompact
  let q : (Fin d → Bool) → K := fun b => ⟨p b, Set.mem_range_self b⟩
  have hs (b c) (hbc : b ≠ c) : D / 4 ≤ dist (q b) (q c) := by
    change D / 4 ≤ dist (p b) (p c)
    rw [dist_eq_norm]
    exact hsep b c hbc
  simpa only [Subtype.dist_eq, dist_eq_norm] using packed_lower hd hT hG hD q hs μ A hA

/-- Theorem 14.5. The sharp worst-case rate holds on the entire Euclidean ball.
The dimension penalty persists even when the decision set is convex. -/
theorem ball_lower (hd : 0 < d) (hT : 0 < T) (hG : 0 < G) (hD : 0 < D) :
    let K := Metric.closedBall (0 : E) (D / 2)
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (A : List (K → ℝ) → Ω → K),
      (∀ h, Measurable (A h)) → ∃ h : List (K → ℝ), h.length = T ∧
      (∀ f ∈ h, ∀ x y : K, |f x - f y| ≤ G * ‖x.val - y.val‖) ∧
      G * D * min (T : ℝ) (Real.sqrt ((d : ℝ) * T)) / 20 ≤
        (∫ ω, totalCost (fun l f => f (A l ω)) h ∂μ) -
          ⨅ u : K, totalCost (fun _ f => f u) h := by
  intro K μ _ A hA
  obtain ⟨p, _, hb, hsep⟩ := expert_packing_ball (d := d) hD
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let q : (Fin d → Bool) → K := fun b => ⟨p b, hb b⟩
  have hs (b c) (hbc : b ≠ c) : D / 4 ≤ dist (q b) (q c) := by
    change D / 4 ≤ dist (p b) (p c)
    rw [dist_eq_norm]
    exact hsep b c hbc
  simpa only [Subtype.dist_eq, dist_eq_norm] using packed_lower hd hT hG hD q hs μ A hA

end LeanOCO.OracleRegret
