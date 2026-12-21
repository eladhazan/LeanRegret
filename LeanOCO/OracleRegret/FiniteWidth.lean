module

public import LeanOCO.OracleRegret.FTPL

/-!
# Gaussian width of a finite set

Pair a direction with its negative. The exponential moment of the largest
projection of a difference is bounded by the sum over all ordered pairs.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K : Set E} {D : ℝ}

private theorem projection_mgf (u : E) (t : ℝ) :
    (∫ g : E, Real.exp (t * ⟪g,u⟫) ∂stdGaussian E) = Real.exp (t ^ 2 * ‖u‖ ^ 2 / 2) := by
  rw [← integral_map (φ := fun g : E => ⟪g,u⟫) (f := fun x : ℝ => Real.exp (t * x))
    (by fun_prop) (by fun_prop), gaussian_inner_law, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← mul_assoc]
  change mgf id (gaussianReal 0 1) (t * ‖u‖) = _
  rw [mgf_id_gaussianReal]
  simp [mul_pow]

private theorem width_mgf (hK : K.Finite) (hne : K.Nonempty)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (t : ℝ) :
    t * (2 * Phi K (fun _ => 0) 1) ≤ 2 * Real.log K.ncard + t ^ 2 * D ^ 2 / 2 := by
  let _ := hK.fintype
  let Z (p : K × K) (g : E) := Real.exp (t * ⟪g, (p.1 : E) - (p.2 : E)⟫)
  let c := 2 * Real.log K.ncard + t ^ 2 * D ^ 2 / 2
  have iz (p : K × K) (_ : p ∈ univ) : Integrable (Z p) (stdGaussian E) := by
    apply Integrable.of_integral_ne_zero
    unfold Z
    rw [projection_mgf]
    exact (Real.exp_pos _).ne'
  have hs : (∫ g : E, ∑ p, Z p g ∂stdGaussian E) ≤ Real.exp c := by
    rw [integral_finsetSum _ iz]
    calc
      _ ≤ ∑ _ : K × K, Real.exp (t ^ 2 * D ^ 2 / 2) := by
        refine sum_le_sum fun p _ => ?_
        unfold Z
        rw [projection_mgf, Real.exp_le_exp]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hD _ p.1.property _ p.2.property) 2)
          (sq_nonneg t)) (by norm_num)
      _ = _ := by
        have hn : (0 : ℝ) < K.ncard := by exact_mod_cast (Set.ncard_pos hK).mpr hne
        rw [sum_const, card_univ, Fintype.card_prod, Set.fintypeCard_eq_ncard,
          nsmul_eq_mul, Nat.cast_mul]
        unfold c
        rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hn]
  let v (g : E) := V K (fun _ => 0) ((1 : ℝ) • g)
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he : MeasurePreserving e (stdGaussian E) (stdGaussian E) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  have iv : Integrable v (stdGaussian E) := integrable_V hK.isCompact hne continuousOn_const 1
  have iv' : Integrable (fun g => v (e g)) (stdGaussian E) := he.integrable_comp_of_integrable iv
  have ie : Integrable (fun g => t * (v g + v (e g))) (stdGaussian E) :=
    (iv.add iv').const_mul t
  have isub : Integrable (fun g => t * (v g + v (e g)) - c) (stdGaussian E) :=
    ie.sub (integrable_const c)
  have hb : (∫ g : E, t * (v g + v (e g)) - c + 1 ∂stdGaussian E) ≤ 1 := by
    calc
      _ ≤ ∫ g : E, (∑ p, Z p g) / Real.exp c ∂stdGaussian E := by
        refine integral_mono (isub.add (integrable_const 1))
          ((integrable_finsetSum _ iz).div_const _) fun g => ?_
        refine (Real.add_one_le_exp _).trans ?_
        rw [Real.exp_sub]
        apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
        obtain ⟨x,hx,hx'⟩ := V_eq hK.isCompact hne (L := fun _ => 0) continuousOn_const g
        obtain ⟨y,hy,hy'⟩ := V_eq hK.isCompact hne (L := fun _ => 0) continuousOn_const (-g)
        have hv : v g + v (e g) = ⟪g,x-y⟫ := by
          change v g + v (-g) = _
          simp only [v, one_smul, hx', hy', sub_zero, inner_neg_left, ← sub_eq_add_neg,
            inner_sub_right]
        rw [hv]
        exact single_le_sum (f := fun p => Z p g) (fun p _ => (Real.exp_pos _).le)
          (mem_univ ((⟨x,hx⟩, ⟨y,hy⟩) : K × K))
      _ ≤ 1 := by rw [integral_div]; exact (div_le_one (Real.exp_pos _)).mpr hs
  rw [integral_add isub (integrable_const 1),
    integral_sub ie (integrable_const c), integral_const_mul, integral_add iv iv',
    he.integral_comp e.toHomeomorph.measurableEmbedding v, ← two_mul] at hb
  simp only [integral_const, probReal_univ, one_smul] at hb
  exact sub_nonpos.mp (by linarith only [hb] : t * (2 * ∫ g : E, v g ∂stdGaussian E) - c ≤ 0)

/-- The width bound also covers a singleton or a set of diameter zero. -/
theorem finite_width (hK : K.Finite) (hne : K.Nonempty)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) :
    Phi K (fun _ => 0) 1 ≤ D * Real.sqrt (Real.log K.ncard) := by
  obtain ⟨u,hu⟩ := hne
  have hd := (norm_nonneg _).trans (hD u hu u hu)
  rcases hd.eq_or_lt with h | h
  · simpa only [← h, zero_mul, zero_div] using Phi_width hK.isCompact ⟨u,hu⟩ hD
  let W := Phi K (fun _ => 0) 1
  have hm : 2 * W / D ^ 2 * (2 * W) ≤
      2 * Real.log K.ncard + (2 * W / D ^ 2) ^ 2 * D ^ 2 / 2 :=
    width_mgf hK ⟨u,hu⟩ hD _
  rw [← Real.sqrt_sq h.le, ← Real.sqrt_mul (sq_nonneg D)]
  apply Real.le_sqrt_of_sq_le
  change W ^ 2 ≤ _
  field_simp at hm
  linarith only [hm]

/-- Exercise 14.3. The number of candidate weight vectors replaces the
ambient dimension in the exact-oracle regret guarantee. -/
theorem oracle_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}
    {G : ℝ} {f : ℕ → E → ℝ} {m : ℕ → E → E} {g : ℕ → Ω → E}
    (hK : K.Finite) (hne : K.Nonempty) (hT : 0 < T) (hG : 0 < G)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hlip : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ G * ‖x - y‖)
    (hm : IsRun K f (fun _ => 0) m T) (hg : ∀ t < T, MeasurePreserving (g t) μ (stdGaussian E)) :
    expectedRegret K f μ (play m (2 * G * Real.sqrt T) g) T ≤
      4 * G * D * Real.sqrt (T * Real.log K.ncard) := by
  have hσ : 0 < 2 * G * Real.sqrt T := by positivity
  have h := regret_width hK.isCompact hne hG hlip hm hg hσ
  rw [sum_const_zero, add_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (finite_width hK hne hD) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg T)]
  have hz : 0 < Real.sqrt T := by positivity
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg T)]
  ring

end LeanOCO.OracleRegret
