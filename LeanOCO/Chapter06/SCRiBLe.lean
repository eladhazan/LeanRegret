module

public import LeanOCO.Chapter06.BarrierRegret
public import LeanOCO.Chapter06.DikinMap
public import LeanOCO.Chapter06.Ellipsoid
public import LeanOCO.Chapter06.FKM

/-!
# Bandit linear optimization with local ellipsoids

Hazan, *Introduction to Online Convex Optimization*, Algorithm 24 and
Theorem 6.13. The hypotheses on a run specify the minimizations, the
local metric, and the law of each fresh sample. The theorem proves
feasibility, local dual control, and the expected regret estimate.
-/

@[expose] public section

namespace LeanOCO.Chapter06.SCRiBLe

open MeasureTheory Metric Finset LeanOCO.Chapter05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω]
local notation "S" => sphere (0 : E) 1
local notation "n" => (Module.finrank ℝ E : ℝ)

/-- The inverse of the sampling map is self-adjoint and realizes the
local Hessian norm. This characterizes the two uses of the square root. -/
structure DikinMap (H : E →L[ℝ] E) (A : E ≃L[ℝ] E) : Prop where
  symmetric : ∀ a b, inner ℝ (A.symm a) b = inner ℝ a (A.symm b)
  norm : ∀ h, ‖A.symm h‖ = Real.sqrt (inner ℝ (H h) h)

/-- The only feedback used is the scalar loss at the perturbed action. -/
noncomputable def estimate (c x : E) (A : E ≃L[ℝ] E) (v : S) : E :=
  (n * inner ℝ c (x + A (v : E))) • A.symm (v : E)

variable {K : Set E} {R : E → ℝ} {dR : E → E} {H : E → E →L[ℝ] E} {ν : ℝ}
variable {A : E ≃L[ℝ] E} {x : E}

theorem feasible [CompleteSpace E] (hB : IsBarrier K R dR H ν) (hcl : IsClosed K)
    (hx : x ∈ interior K) (hA : DikinMap (H x) A) (v : S) :
    x + A (v : E) ∈ K := by
  apply hB.dikin hcl hx
  rw [← hA.norm, A.symm_apply_apply, norm_eq_of_mem_sphere]

theorem local_bound (hA : DikinMap (H x) A) {c : E} (v : S)
    (hl : |inner ℝ c (x + A (v : E))| ≤ 1) (h : E) :
    |inner ℝ (estimate c x A v) h| ≤ n * Real.sqrt (inner ℝ (H x h) h) := by
  rw [estimate, real_inner_smul_left, hA.symmetric, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ n), ← hA.norm]
  have hv := abs_real_inner_le_norm (v : E) (A.symm h)
  rw [norm_eq_of_mem_sphere, one_mul] at hv
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) hl) hv (abs_nonneg _) (by positivity)

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {P : Measure Ω}

/-- Fresh uniform directions, expressed by integrating continuous test
functions of the center, the two operators and the direction. Only this
one-round marginal of the path law is needed. -/
def Fresh (P : Measure Ω) (X : Ω → E) (M : Ω → E ≃L[ℝ] E) (V : Ω → S) : Prop :=
  ∀ φ : E × (E →L[ℝ] E) × (E →L[ℝ] E) × S → ℝ, Continuous φ →
    Integrable (fun ω => φ (X ω, (M ω).toContinuousLinearMap,
      (M ω).symm.toContinuousLinearMap, V ω)) P →
    (∫ ω, φ (X ω, (M ω).toContinuousLinearMap, (M ω).symm.toContinuousLinearMap, V ω) ∂P) =
      ∫ ω, ∫ v, φ (X ω, (M ω).toContinuousLinearMap, (M ω).symm.toContinuousLinearMap, v)
        ∂uniformSphere μ ∂P

/-- At each center and metric the expected difference of queried and
estimated linear regret is zero for a fixed comparator. -/
theorem one_round (hA : DikinMap (H x) A) (c u : E) :
    (∫ v : S, (inner ℝ c (x + A (v : E)) - inner ℝ c u) -
      inner ℝ (estimate c x A v) (x - u) ∂uniformSphere μ) = 0 := by
  let L := InnerProductSpace.toDual ℝ E c
  let Q := InnerProductSpace.toDual ℝ E (x - u)
  let σ := uniformSphere μ
  have ia : Integrable (fun v : S => A (v : E)) σ := FKM.integrable_direction σ (by fun_prop)
  have ig : Integrable (estimate c x A) σ := by
    apply FKM.integrable_direction
    unfold estimate
    fun_prop
  have iy := (integrable_const x).add ia
  have il : Integrable (fun v : S => L (x + A (v : E))) σ :=
    FKM.integrable_direction σ (by fun_prop)
  have iq : Integrable (fun v : S => Q (estimate c x A v)) σ := by
    apply FKM.integrable_direction
    unfold estimate
    fun_prop
  have hy : (∫ v : S, x + A (v : E) ∂σ) = x := by
    rw [integral_add (integrable_const x) ia, integral_const, probReal_univ, one_smul,
      A.integral_comp_comm]
    unfold σ
    rw [uniformSphere_mean μ, map_zero, add_zero]
  have he : (∫ v : S, estimate c x A v ∂σ) = c :=
    Ellipsoid.symmetric_linear_unbiased μ A hA.symmetric c x
  simp_rw [real_inner_comm (x - u)]
  change (∫ v : S, (L (x + A (v : E)) - L u) - Q (estimate c x A v) ∂σ) = 0
  rw [integral_sub (show Integrable (fun v : S => L (x + A ↑v) - L u) σ from il.sub (integrable_const (L u))) iq, integral_sub il (integrable_const _),
    integral_const, probReal_univ, one_smul, Q.integral_comp_comm ig, he,
    L.integral_comp_comm (show Integrable (fun v : S => x + A ↑v) σ from iy), hy]
  simp only [L, Q, InnerProductSpace.toDual_apply_apply, real_inner_comm c (x - u),
    inner_sub_right, sub_self]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem map_exists (hB : IsBarrier K R dR H ν) (hx : x ∈ interior K) :
    ∃ B, DikinMap (H x) B := by
  obtain ⟨B, hs, hn⟩ := exists_dikinMap_of_pos (H x) (hB.pos x hx)
  exact ⟨B, hs, hn⟩

/-- Freshness lets us replace the scalar score of the query by a paired
gradient estimate, even when both the center and metric are random. -/
theorem expected_pair {X : Ω → E} {M : Ω → E ≃L[ℝ] E} {V : Ω → S}
    (c u : E) (hf : Fresh μ P X M V) (hm : ∀ ω, DikinMap (H (X ω)) (M ω))
    (hl : Integrable (fun ω => inner ℝ c (X ω + M ω ↑(V ω))) P)
    (hg : Integrable (fun ω => inner ℝ (estimate c (X ω) (M ω) (V ω)) (X ω - u)) P)
    [IsProbabilityMeasure P] :
    (∫ ω, inner ℝ c (X ω + M ω ↑(V ω)) ∂P) - inner ℝ c u =
      ∫ ω, inner ℝ (estimate c (X ω) (M ω) (V ω)) (X ω - u) ∂P := by
  let φ : E × (E →L[ℝ] E) × (E →L[ℝ] E) × S → ℝ := fun z =>
    (inner ℝ c (z.1 + z.2.1 (z.2.2.2 : E)) - inner ℝ c u) -
    inner ℝ ((n * inner ℝ c (z.1 + z.2.1 (z.2.2.2 : E))) • z.2.2.1 (z.2.2.2 : E)) (z.1 - u)
  have hc : Continuous φ := by
    unfold φ
    fun_prop
  have hh := hf φ hc ((hl.sub (integrable_const (inner ℝ c u))).sub hg)
  have hzero (ω : Ω) : (∫ v, φ (X ω, (M ω).toContinuousLinearMap,
      (M ω).symm.toContinuousLinearMap, v) ∂uniformSphere μ) = 0 :=
    one_round μ (hm ω) c u
  simp_rw [hzero, integral_zero] at hh
  have hi : Integrable (fun ω => inner ℝ c (X ω + M ω ↑(V ω)) - inner ℝ c u) P :=
    hl.sub (integrable_const _)
  apply sub_eq_zero.mp
  rw [← show (∫ _ : Ω, inner ℝ c u ∂P) = inner ℝ c u by
    rw [integral_const, probReal_univ, one_smul],
    ← integral_sub hl (integrable_const _), ← integral_sub hi hg]
  exact hh

variable {T : ℕ} {δ η : ℝ} {x₀ u : E}
variable {c : ℕ → E} {X : Ω → ℕ → E} {M : Ω → ℕ → E ≃L[ℝ] E} {V : Ω → ℕ → sphere (0 : E) 1}

/-- Algorithm 24. Centers solve the regularized problems on the body
contracted toward the initial center. A direction has the uniform law
conditional on the current center and local metric. -/
structure IsRun (P : Measure Ω) (K : Set E) (R : E → ℝ) (H : E → E →L[ℝ] E)
    (x₀ : E) (c : ℕ → E) (X : Ω → ℕ → E) (M : Ω → ℕ → E ≃L[ℝ] E)
    (V : Ω → ℕ → S) (δ η : ℝ) (T : ℕ) : Prop where
  start : ∀ ω, X ω 0 = x₀
  leader : ∀ ω, IsRFTLRun ((fun z => x₀ + (1 - δ) • (z - x₀)) '' K) R
    (fun t => estimate (c t) (X ω t) (M ω t) (V ω t)) (X ω) η T
  metric : ∀ ω, ∀ t < T, DikinMap (H (X ω t)) (M ω t)
  fresh : ∀ t < T, Fresh μ P (fun ω => X ω t) (fun ω => M ω t) (fun ω => V ω t)
  loss_int : ∀ t < T, Integrable (fun ω => inner ℝ (c t) (X ω t + M ω t ↑(V ω t))) P
  score_int : ∀ t < T, ∀ z : E, Integrable (fun ω =>
    inner ℝ (estimate (c t) (X ω t) (M ω t) (V ω t)) (X ω t - z)) P

variable {μ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Every sample is feasible, including samples exactly on the Dikin boundary. -/
theorem IsRun.query_mem (r : IsRun μ P K R H x₀ c X M V δ η T)
    (hB : IsBarrier K R dR H ν) (hcl : IsClosed K) (hx₀ : x₀ ∈ interior K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ω : Ω) {t : ℕ} (ht : t < T) :
    X ω t + M ω t ↑(V ω t) ∈ K :=
  feasible hB hcl (hB.rftl_interior (r.leader ω) hx₀ hδ hδ' ht.le) (r.metric ω t ht) (V ω t)

/-- The expected regret of the played points against a fixed comparator.
Using |loss| ≤ 1 twice bounds the cost of contraction by 2δ per round. -/
theorem IsRun.regret (r : IsRun μ P K R H x₀ c X M V δ η T)
    (hB : IsBarrier K R dR H ν) (hcl : IsClosed K) (hx₀ : x₀ ∈ interior K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hsmall : η * n ≤ 1/4)
    (hl : ∀ t < T, ∀ y ∈ K, |inner ℝ (c t) y| ≤ 1) (hu : u ∈ K) :
    ∑ t ∈ range T, ((∫ ω, inner ℝ (c t) (X ω t + M ω t ↑(V ω t)) ∂P) - inner ℝ (c t) u)
      ≤ 2 * η * n ^ 2 * T + (ν * Real.log (1/δ)) / η + 2 * δ * T := by
  let z := x₀ + (1 - δ) • (u - x₀)
  let score := fun t ω => inner ℝ (estimate (c t) (X ω t) (M ω t) (V ω t)) (X ω t - z)
  have hi (t : ℕ) (ht : t ∈ range T) : Integrable (score t) P := r.score_int t (mem_range.mp ht) z
  let B := 2 * η * n ^ 2 * T + (ν * Real.log (1/δ)) / η
  have hpath (ω : Ω) : ∑ t ∈ range T, score t ω ≤ B := by
    refine hB.rftl_bound (r.leader ω) (r.start ω) hx₀ hδ hδ' (by positivity) hsmall ?_ hu
    intro t ht
    exact local_bound (r.metric ω t ht) (V ω t) (hl t ht _ (r.query_mem hB hcl hx₀ hδ hδ' ω ht))
  have hs : ∑ t ∈ range T, (∫ ω, score t ω ∂P) ≤ B := by
    rw [← integral_finsetSum _ hi]
    have h := integral_mono (integrable_finsetSum _ hi) (integrable_const B) hpath
    simpa only [integral_const, probReal_univ, one_smul] using h
  refine le_trans (b := ∑ t ∈ range T, ((∫ ω, score t ω ∂P) + 2*δ)) (sum_le_sum ?_) ?_
  · intro t ht
    have ht' := mem_range.mp ht
    have he : (∫ ω, inner ℝ (c t) (X ω t + M ω t ↑(V ω t)) ∂P) - inner ℝ (c t) z =
        ∫ ω, score t ω ∂P := expected_pair μ (c t) z (r.fresh t ht')
          (fun ω => r.metric ω t ht') (r.loss_int t ht') (hi t ht)
    rw [← he]
    have hu' := (abs_le.mp (hl t ht' _ hu)).1
    have hx' := (abs_le.mp (hl t ht' _ (interior_subset hx₀))).2
    unfold z
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    linarith only [mul_le_mul_of_nonneg_left hu' hδ.le, mul_le_mul_of_nonneg_left hx' hδ.le]
  · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (T : ℝ)]
    exact add_le_add hs le_rfl

/-- Theorem 6.13 with constants and an admissible step even at T = 1. -/
theorem IsRun.regret_tuned
    (r : IsRun μ P K R H x₀ c X M V (1/(T : ℝ)) (1 / (4 * n * Real.sqrt T)) T)
    (hB : IsBarrier K R dR H ν) (hcl : IsClosed K) (hx₀ : x₀ ∈ interior K)
    (hT : 0 < T) (hl : ∀ t < T, ∀ y ∈ K, |inner ℝ (c t) y| ≤ 1) (hu : u ∈ K) :
    ∑ t ∈ range T, ((∫ ω, inner ℝ (c t) (X ω t + M ω t ↑(V ω t)) ∂P) - inner ℝ (c t) u)
      ≤ n * Real.sqrt T * (1/2 + 4 * ν * Real.log T) + 2 := by
  have hn : 0 < n := by exact_mod_cast Module.finrank_pos
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hs : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt ht
  have ha : 1 / (4 * n * Real.sqrt T) * n ≤ 1/4 := by
    field_simp
    linarith
  refine (r.regret hB hcl hx₀ (by positivity)
    ((div_le_iff₀ (by positivity)).2 (by simpa)) ha hl hu).trans_eq ?_
  rw [one_div_one_div]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (T : ℝ))
  field_simp
  linear_combination -4 * n * hsq

/-- At larger horizons, balancing the two terms improves the logarithm.
Use s = √(ν log(T)/(2T)) and η = s/n once s ≤ 1/4. -/
theorem IsRun.regret_balanced {s : ℝ}
    (r : IsRun μ P K R H x₀ c X M V (1/(T : ℝ)) (s/n) T)
    (hB : IsBarrier K R dR H ν) (hcl : IsClosed K) (hx₀ : x₀ ∈ interior K)
    (hT : 0 < T) (hs : 0 < s) (hsmall : s ≤ 1/4)
    (hbal : 2 * s^2 * T = ν * Real.log T)
    (hl : ∀ t < T, ∀ y ∈ K, |inner ℝ (c t) y| ≤ 1) (hu : u ∈ K) :
    ∑ t ∈ range T, ((∫ ω, inner ℝ (c t) (X ω t + M ω t ↑(V ω t)) ∂P) - inner ℝ (c t) u)
      ≤ 2 * n * Real.sqrt (2 * T * ν * Real.log T) + 2 := by
  have hn : 0 < n := by exact_mod_cast Module.finrank_pos
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  refine (r.regret hB hcl hx₀ (by positivity)
    ((div_le_iff₀ (by positivity)).2 (by simpa)) (by rw [div_mul_cancel₀ _ hn.ne']; exact hsmall)
      hl hu).trans_eq ?_
  have he : 2 * (T : ℝ) * ν * Real.log T = (2 * s * T)^2 := by
    rw [mul_assoc (2 * (T : ℝ)), ← hbal]
    ring
  rw [he, Real.sqrt_sq (by positivity), one_div_one_div, ← hbal]
  field_simp
  ring

end LeanOCO.Chapter06.SCRiBLe
