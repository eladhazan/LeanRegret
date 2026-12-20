module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanOCO.Chapter10.Tracking
public import LeanOCO.Chapter10.IntervalOGD
public import LeanOCO.Chapter10.Switching
public import LeanOCO.Chapter10.Anytime
public import LeanOCO.Chapter10.History
public import LeanOCO.Chapter11.Gradient
public import LeanOCO.Chapter11.Amplified
public import LeanOCO.Chapter12.Moreau
public import LeanOCO.Chapter12.OneCall
public import LeanOCO.Chapter12.Product

@[expose] public section

/-!
# Tracking and boosting, Chapters 10–12

We restate results from the pinned version of LeanRegret under local exercise
names. Additional lemmas address the quantifiers, domain choices and constants
specific to this guide. The training experiments are separate.
-/

set_option autoImplicit false

namespace OCOSolutions.Tracking

open Finset

section Tracking

open LeanOCO.Chapter10 LeanOCO.Chapter02 LeanOCO.Chapter03 LeanOCO.Chapter04 Real

/-- 10.1. A singleton interval, compared with the play itself, makes B nonnegative.
The cuts encode any path with j segments, including paths with fewer than k. -/
theorem atMostSegments {T k j : ℕ} {E : Type*} {K : Set E} {f : ℕ → E → ℝ}
    {x : ℕ → E} {B : ℝ} (h : AdaptiveLE K f x T B)
    (hT : 1 ≤ T) (hx : x 1 ∈ K) (hjk : j ≤ k) (P : Segments T j)
    (u : ℕ → E) (hu : ∀ i ∈ range j, u i ∈ K) :
    (∑ t ∈ Ico 1 (T+1), f t (x t)) -
      (∑ i ∈ range j, ∑ t ∈ Ico (P.cut i) (P.cut (i+1)), f t (u i)) ≤ k * B := by
  have hB : 0 ≤ B := by simpa using h 1 1 le_rfl le_rfl hT (x 1) hx
  exact (h.tracking P u hu).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hB)

/-- 10.2. The adaptive upper bound, including the factor 3/2. -/
theorem ogdInterval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {T : ℕ} {D G : ℝ} {x g : ℕ → E} {f : ℕ → E → ℝ} (hT : 1 ≤ T)
    (run : IsOGDRun K T (ogdRate D G) (fun t => x (t+1)) (fun t => g (t+1)))
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hg : ∀ t, 1 ≤ t → t ≤ T → ‖g t‖ ≤ G)
    (hsub : ∀ t, 1 ≤ t → t ≤ T → ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    adaptiveRegret K f x T ≤ 3 / 2 * G * D * Real.sqrt T :=
  (ogd_adaptive run hK hD hG hd hg hsub).bound ⟨_,run.start⟩ hT

/-- 10.2. Some sign sequence forces order √T against any causal player. -/
theorem signLower {D G : ℝ} {T : ℕ}
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hT : 1 ≤ T)
    (A : IntervalPlayer D) :
    ∃ s : List Bool, s.length = T ∧ ∀ B : ℝ,
      AdaptiveLE (Set.Icc (-(D/2)) (D/2)) (fun t => signCost G (signRound s t).1)
        (fun t => (A (signRound s t).2 : ℝ)) T B →
      D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤ B :=
  adaptive_sign_lower_bound hD hG hT A

open LeanOCO.Chapter10.Switching in
/-- 10.2. The lazy example uses [0,1] and two blocks of length n. -/
theorem lazyLinear {n : ℕ} {x : ℕ → ℝ}
    (hp : ∀ t < n+n, IsProjection (Set.Icc 0 1) (lazyState n (ogdRate 1 1) t) (x t)) :
    ∑ t ∈ Ico n (n+n), (slope n t * x t - slope n t * 1) = (n : ℝ) :=
  lazy_ogd_lower hp

open LeanOCO.Chapter10.Switching in
/-- 10.3. A concrete OGD run with schedule 1/t, loss x²/2 followed by
(x−1)²/2 and initialization zero. The final n rounds cost at least n/8. -/
theorem strongSwitch {n : ℕ} {x : ℕ → ℝ}
    (hn : 0 < n)
    (run : IsOGDRun (Set.Icc 0 1) (2*n+n) (ogdStrongRate 1) x
      (fun t => x t - target (2*n) t)) (hx : x 0 = 0) :
    (n : ℝ)/8 ≤
      ∑ t ∈ Ico (2*n) (2*n+n), (quadratic (2*n) t (x t) - quadratic (2*n) t 1) :=
  strong_ogd_lower hn run hx

open LeanOCO.Chapter10.Switching in
/-- The quadratic witnesses are 1-strongly convex with bounded gradients. -/
theorem quadraticSupport (m t : ℕ) (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    quadratic m t u + inner ℝ (u - target m t) (v - u) + ‖v-u‖^2/2 =
      quadratic m t v ∧ ‖u - target m t‖ ≤ 1 :=
  ⟨strong_support m t u v, gradient_bound m t hu⟩

/-- 10.3. The stronger conclusion used in the guide, for a deterministic
prefix ending at any x(0). Taking b opposite its sign gives L/8. Here time is
local to the last block, after m rounds. One can take m = ceil(4CL). -/
theorem slowAfterSwitch {m L : ℕ} {C b : ℝ} {x η : ℕ → ℝ}
    (hL : 0 < L) (hsize : 4 * (L : ℝ) * C ≤ m) (hb : b = -1 ∨ b = 1)
    (hx : ∀ t ≤ L, x t ∈ Set.Icc (-1 : ℝ) 1)
    (hrate : ∀ t < L, 0 ≤ η t ∧ η t ≤ C / ((m : ℝ) + t + 1))
    (hrun : ∀ t < L, IsProjection (Set.Icc (-1 : ℝ) 1)
      (x t - η t * (x t - b)) (x (t+1))) :
    (L : ℝ) / 8 - (L : ℝ) / 2 * b * x 0 ≤ ∑ t ∈ range L, (x t - b) ^ 2 / 2 := by
  have hbound : ∀ t ≤ L, 2 * (L : ℝ) * (b * x t - b * x 0) ≤ t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      have h := hx t (by omega)
      have hη := (hrate t ht).1
      have hsmall : 4 * (L : ℝ) * η t ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left (hrate t ht).2 (by positivity : 0 ≤ 4 * (L : ℝ))).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [hsize, Nat.cast_nonneg (α := ℝ) t]
      have hm := (hrun t ht).norm_sub_le (convex_Icc (-1 : ℝ) 1) h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_right_comm, sub_self, zero_sub,
        abs_neg, abs_mul, abs_of_nonneg hη] at hm
      have hgrad : |x t - b| ≤ 2 := by
        rw [abs_le]
        rcases hb with rfl | rfl <;> constructor <;> linarith only [h.1, h.2]
      have hmove : b * x (t+1) ≤ b * x t + 2 * η t := by
        have hstep := abs_le.mp (hm.trans (mul_le_mul_of_nonneg_left hgrad hη))
        rcases hb with rfl | rfl <;> linarith only [hstep.1, hstep.2]
      rw [Nat.cast_succ]
      linarith only [ih (by omega), hsmall,
        mul_le_mul_of_nonneg_left hmove (by positivity : 0 ≤ 2 * (L : ℝ))]
  calc
    _ = ∑ _t ∈ range L, (1/8 - b*x 0/2) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      have htl := (mem_range.mp ht).le
      have hhalf : b * x t - b * x 0 ≤ 1/2 := by
        apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (L : ℝ))
        linarith only [hbound t htl, (Nat.cast_le.mpr htl : (t : ℝ) ≤ L)]
      rcases hb with rfl | rfl
      · nlinarith only [hhalf, sq_nonneg (x t + 1/2)]
      · nlinarith only [hhalf, sq_nonneg (x t - 1/2)]


open MeasureTheory in
/-- 10.3. The prefix is common to both continuations. Pick the sign from
its mean, before seeing the seed. This avoids a seed-dependent adversary. -/
theorem randomSwitch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m L : ℕ} {C : ℝ} {x : ℝ → Ω → ℕ → ℝ} {η : ℕ → ℝ} {x₀ : Ω → ℝ}
    (hL : 0 < L) (hsize : 4 * (L : ℝ) * C ≤ m)
    (hrate : ∀ t < L, 0 ≤ η t ∧ η t ≤ C / ((m : ℝ) + t + 1))
    (h₀ : ∀ b : ℝ, b = -1 ∨ b = 1 → ∀ ω, x b ω 0 = x₀ ω)
    (hx : ∀ b : ℝ, b = -1 ∨ b = 1 → ∀ ω, ∀ t ≤ L, x b ω t ∈ Set.Icc (-1 : ℝ) 1)
    (hrun : ∀ b : ℝ, b = -1 ∨ b = 1 → ∀ ω, ∀ t < L, IsProjection (Set.Icc (-1 : ℝ) 1)
      (x b ω t - η t * (x b ω t - b)) (x b ω (t+1)))
    (hi : Integrable x₀ μ)
    (hloss : ∀ b : ℝ, b = -1 ∨ b = 1 →
      Integrable (fun ω => ∑ t ∈ range L, (x b ω t - b)^2 / 2) μ) :
    ∃ b : ℝ, (b = -1 ∨ b = 1) ∧
      (L : ℝ) / 8 ≤ ∫ ω, (∑ t ∈ range L, (x b ω t - b)^2 / 2) ∂μ := by
  obtain ⟨b,hb,hm⟩ : ∃ b : ℝ, (b = -1 ∨ b = 1) ∧ b * (∫ ω, x₀ ω ∂μ) ≤ 0 := by
    rcases le_total (∫ ω, x₀ ω ∂μ) 0 with h | h
    · exact ⟨1, Or.inr rfl, by simpa⟩
    · exact ⟨-1, Or.inl rfl, by simpa⟩
  refine ⟨b,hb,?_⟩
  have hbnd := integral_mono
    ((integrable_const ((L : ℝ)/8)).sub (hi.const_mul ((L : ℝ)/2 * b)))
    (hloss b hb) (fun ω => by
      have h := slowAfterSwitch hL hsize hb (hx b hb ω) hrate (hrun b hb ω)
      rw [h₀ b hb ω] at h
      exact h)
  simp only [Pi.sub_apply] at hbnd
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul] at hbnd
  linarith only [hbnd, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg L) hm]

/-- 10.4. Fixed Share with k/(2T) for all partitions and expert paths. -/
theorem knownBudget {E ι : Type*} {K : Set E} {T k : ℕ} {f : ℕ → E → ℝ}
    [AddCommGroup E] [Module ℝ E] {S : Finset ι} {α : ℝ}
    {a : ℕ → ι → E} (hα : 0 < α) (hk : 1 ≤ k) (hkT : k ≤ T)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ S, a t i ∈ K)
    (P : Segments T k) (i : ℕ → ι) (hi : ∀ j ∈ range k, i j ∈ S) :
    (∑ t ∈ Ico 1 (T+1), f t (fixedPlay S ((k : ℝ) / (2*T)) α f a t)) -
      (∑ j ∈ range k, ∑ t ∈ Ico (P.cut j) (P.cut (j+1)), f t (a t (i j))) ≤
      ((k : ℝ) / α) * (log (2 * (S.card : ℝ) * T / k) + 1) :=
  fixed_tracking hα hk hkT hf ha P i hi

/-- 10.5. The update mixes in weight 1/(t+1), without a horizon. -/
theorem unknownHorizon {ι E : Type*} [AddCommGroup E] [Module ℝ E] {S : Finset ι}
    {K : Set E} {α : ℝ} {r s : ℕ} {f : ℕ → E → ℝ} {a : ℕ → ι → E}
    (hα : 0 < α) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hf : ∀ t, r ≤ t → t ≤ s → ExpConcaveOn K α (f t))
    (ha : ∀ t, r ≤ t → t ≤ s → ∀ i ∈ S, a t i ∈ K) {i : ι} (hi : i ∈ S) :
    ∑ t ∈ Ico r (s+1), (f t (anytimePlay S α f a t) - f t (a t i)) ≤
      log ((S.card:ℝ) * s) / α :=
  anytime_interval hα hr hrs hf ha hi

/-- 10.6. FLH adds at most log(T)/α to the prefix bound for each restart. -/
theorem followHistory {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {f : ℕ → E → ℝ}
    {a : ℕ → ℕ → E} {B α : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hα : 0 < α)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ Icc 1 t, a t i ∈ K)
    (hbase : RestartBound K f a T B) :
    adaptiveRegret K f (historyPlay (fun t => Icc 1 t) α f a) T ≤ B + log T / α :=
  (flh_regret hα hf ha hbase).bound ⟨a 1 1, ha 1 le_rfl hT 1 (by simp)⟩ hT

/-- 10.7(a). With q the raw posterior, use t+1 as the new date. -/
theorem survivorLog {S : ℕ → Finset ℕ} {t i : ℕ} {q : ℕ → ℝ}
    (hS : Schedule S) (ht : 1 ≤ t) (hq : Weights (S t) q)
    (hi : i ∈ S t) (hi' : i ∈ S (t+1)) :
    log (q i) + log ((t : ℝ) / (t + 1)) ≤ log (insertExpert S t q i) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hne : i ≠ t+1 := by have := (mem_Icc.mp (hS.dates _ hi)).2; omega
  have h := hS.insert_lower ht hq hi'
  rw [augment, ite_eq_right hne, mul_comm (t : ℝ), mul_div_assoc] at h
  rw [← log_mul (hq.pos i hi).ne' (by positivity)]
  exact log_le_log (mul_pos (hq.pos i hi) (by positivity)) h

/-- 10.7(b). This includes the initialization at t = 1. -/
theorem birthLog {S : ℕ → Finset ℕ} {t : ℕ} (hS : Schedule S) (ht : 1 ≤ t)
    (α : ℝ) (l : ℕ → ℕ → ℝ) :
    -log (t : ℝ) ≤ log (history S α l t t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  simpa only [one_div, log_inv] using log_le_log (by positivity) (hS.birth_floor α l ht)

end Tracking

section BatchBoosting

open LeanOCO.Chapter03 LeanOCO.Chapter06.Explore

open LeanOCO.Chapter11 LeanOCO.Chapter09 LeanOCO.Chapter11.Gradient in
/-- 11.1. The anytime version of the algorithm in LeanRegret gives the full
sampling-tree guarantee after 36m/γ² rounds. -/
theorem ogdTraining {X : Type*} {m k T : ℕ} [NeZero m] {γ δ : ℝ}
    (W : Learner X k) (x : Fin m → X) (y : X → Bool)
    (hT : 0 < T) (hg : 0 < γ) (ht : 36 * (m : ℝ) / γ ^ 2 ≤ T)
    (hw : WeakOn W x y γ (δ / T)) :
    (policy m).tree W x y T (policy m).start (fun qs =>
      ind (∃ i, majority (fun t => call W x y (qs t)) (x i) ≠ y (x i))) ≤ δ :=
  training W x y hT hg ht hw

/-- 11.1. Fixed horizon as in the guide. The positive step η solves
η² m T = 2. On simultaneous weak success every example has a strict majority. -/
theorem fixedMargin {m T : ℕ} [NeZero m] {η γ : ℝ} {x r : ℕ → Point m}
    (hT : 0 < T) (hη : 0 < η) (hg : 0 < γ) (hsize : 8 * (m : ℝ) ≤ T * γ^2)
    (hstep : η ^ 2 * m * T = 2) (hx : x 0 = uniform m)
    (run : IsOGDRun (simplex m) T (fun _ => η) x r)
    (hr : ∀ t < T, ∀ i, r t i = 0 ∨ r t i = 1)
    (hedge : ∀ t < T, 1/2 + γ ≤ inner ℝ (r t) (x t)) (i : Fin m) :
    (T : ℝ) * (1/2 + γ/2) ≤ ∑ t ∈ range T, r t i := by
  have ht : (0 : ℝ) < T := by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hcost : η * m ≤ γ/2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_left _ ht
    linarith only [hsize, congrArg (fun z : ℝ => z * m) hstep]
  let V := fun t => ‖x t - arm i‖^2
  have hround (t : ℕ) (h : t ∈ range T) :
      2 * (1/2 + γ - r t i) ≤ η⁻¹ * (V t - V (t+1)) + η * m := by
    have ht' := mem_range.mp h
    have hn : ‖r t‖ ≤ Real.sqrt m := by
      rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          rcases hr t ht' j with hj | hj <;> norm_num [hj]
        _ = _ := by simp
    have hr' := run.two_inner_le simplex_convex (arm_mem i) ht' hn hη (mul_inv_cancel₀ hη.ne')
    have heq : inner ℝ (r t) (arm i) = r t i := by
      rw [real_inner_comm, arm, EuclideanSpace.inner_single_left]
      simp
    rw [inner_sub_right, heq, Real.sq_sqrt (by positivity)] at hr'
    unfold V
    linarith only [hr', hedge t ht']
  have htotal := sum_le_sum hround
  rw [← mul_sum, sum_sub_distrib, sum_const, sum_add_distrib, ← mul_sum, sum_range_sub',
    sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at htotal
  have hv : V 0 - V T ≤ 2 := by
    unfold V
    rw [hx]
    linarith only [uniform_distance i, sq_nonneg ‖x T - arm i‖]
  have heq : η⁻¹ * 2 = η * m * T := by
    rw [inv_mul_eq_div, div_eq_iff hη.ne']
    linarith only [hstep]
  linarith only [htotal, heq, mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hη.le),
    mul_le_mul_of_nonneg_right hcost ht.le]

/-- 11.1. For per-round costs W (call), mP (evaluation) and S (sorting and
projection), the ceiling changes the training cost by at most one round. -/
theorem trainingTime {m γ W P S : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ W)
    (hp : 0 ≤ P) (hs : 0 ≤ S) :
    (⌈8 * m / γ^2⌉₊ : ℝ) * (W + m * P + S) ≤
      (8 * m / γ^2 + 1) * (W + m * P + S) :=
  mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)

end BatchBoosting

section Agnostic

/-- 11.3. Signed margins are y times a prediction in {−1,1}. On the
simultaneous success event a weak call beats ρ times each comparator's
correlation, up to ρε. Unnormalized weights are allowed, including zero. -/
def WeakCorrelation {m : ℕ} (ρ ε : ℝ) (p u v : Fin m → ℝ) : Prop :=
  ρ * (∑ i, p i * v i) - ρ * ε * (∑ i, p i) ≤ ∑ i, p i * u i

/-- A thresholded vote should have empirical error at most that of any
comparator plus ε. This form multiplies both sides by the sample size. -/
def EmpiricalGoal {m : ℕ} (ε : ℝ) (mistakes : ℝ) (v : Fin m → ℝ) : Prop :=
  mistakes ≤ (∑ i, (1 - v i) / 2) + m * ε

/-- 11.3. Binary margins convert correlation directly to error. -/
theorem marginError {v : ℝ} (hv : v = -1 ∨ v = 1) :
    (1 - v) / 2 = if v = -1 then 1 else 0 := by
  rcases hv with rfl | rfl <;> norm_num

/-- 11.3. A uniform threshold in [−1,1] gives this clipped error for a
margin z, at most half its hinge loss. -/
theorem thresholdBound (z : ℝ) :
    min 1 (max 0 ((1 - z) / 2)) ≤ max 0 (1 - z) / 2 := by
  refine (min_le_right _ _).trans (max_le (by positivity) ?_)
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)

/-- 11.3. For every benchmark v, on the good event, the box regret
guarantee implies the target error bound. The rounding hypothesis uses
the average error of a uniform threshold as an upper bound on the chosen
threshold's mistakes. The exercise itself asks only for a formulation. -/
theorem agnosticReduction {m T : ℕ} {ρ ε mistakes : ℝ} {p u : ℕ → Fin m → ℝ}
    {v : Fin m → ℝ} (hρ : 0 < ρ) (he : 0 ≤ ε) (hT : 0 < T)
    (hp : ∀ t < T, ∀ i, p t i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, v i ≤ 1)
    (hw : ∀ t < T, WeakCorrelation ρ ε (p t) (u t) v)
    (hreg : ∀ q : Fin m → ℝ, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ t ∈ range T, ∑ i, p t i * (u t i / ρ - 1)) ≤
        (∑ t ∈ range T, ∑ i, q i * (u t i / ρ - 1)) + T * m * ε)
    (hround : mistakes ≤ ∑ i, min 1 (max 0 ((1 - (∑ t ∈ range T, u t i / ρ) / T) / 2))) :
    EmpiricalGoal ε mistakes v := by
  let z := fun i => (∑ t ∈ range T, u t i / ρ) / T
  let q := fun i => if z i < 1 then (1 : ℝ) else 0
  have hq (i : Fin m) : q i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold q
    split <;> constructor <;> norm_num
  have ht : (0 : ℝ) < T := by positivity
  have lower (t : ℕ) (ht' : t ∈ range T) :
      (∑ i, (v i - 1)) - ε * m ≤ ∑ i, p t i * (u t i / ρ - 1) := by
    have hpt := hp t (mem_range.mp ht')
    have hs : ∑ i, p t i ≤ (m : ℝ) := by simpa using sum_le_sum (s := univ) (fun i _ => (hpt i).2)
    have hvs : (∑ i, (v i - 1)) ≤ ∑ i, p t i * (v i - 1) := by
      refine sum_le_sum fun i _ => ?_
      nlinarith only [(hpt i).2, hv i]
    have h := hw t (mem_range.mp ht')
    unfold WeakCorrelation at h
    have h' : (∑ i, p t i * v i) - ε * (∑ i, p t i) ≤ (∑ i, p t i * u t i) / ρ := by
      rw [le_div_iff₀ hρ]
      linarith only [h]
    simp only [mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div] at hvs ⊢
    linarith only [hvs, h', mul_le_mul_of_nonneg_left hs he]
  have htotal := (sum_le_sum lower).trans (hreg q hq)
  have sharp (i : Fin m) :
      (∑ t ∈ range T, q i * (u t i / ρ - 1)) = -(T : ℝ) * max 0 (1 - z i) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hz : z i * T = ∑ t ∈ range T, u t i / ρ := div_mul_cancel₀ _ ht.ne'
    unfold q
    split
    next h => rw [max_eq_right (by linarith : 0 ≤ 1 - z i)]; linarith only [hz]
    next h => rw [max_eq_left (by linarith : 1 - z i ≤ 0), zero_mul, mul_zero]
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm (s := range T)] at htotal
  simp only [sharp, ← mul_sum] at htotal
  unfold EmpiricalGoal
  refine (hround.trans (sum_le_sum (fun i _ => thresholdBound (z i)))).trans ?_
  rw [← sum_div, ← sum_div, sum_sub_distrib]
  rw [sum_sub_distrib] at htotal
  apply le_of_mul_le_mul_left _ ht
  linarith only [htotal]

end Agnostic

noncomputable def clip (z : ℝ) : ℝ := max (-1) (min z 1)

section Threshold
open MeasureTheory LeanOCO.Chapter03

/-- 11.3. Vote with score z, using +1 for scores strictly above θ. -/
noncomputable def thresholdMistake (y z θ : ℝ) : ℝ :=
  if (if θ < z then (1 : ℝ) else -1) = y then 0 else 1

private def wrongSet (y z : ℝ) : Set ℝ :=
  if y = -1 then Set.Ico (-1) (clip z) else Set.Ico (clip z) 1

private theorem wrongSpec {y z θ : ℝ} (hy : y = -1 ∨ y = 1)
    (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) :
    (wrongSet y z).indicator (fun _ => (1 : ℝ)) θ = thresholdMistake y z θ := by
  have ht : θ < clip z ↔ θ < z := by
    simp [clip, lt_max_iff, lt_min_iff, not_lt.mpr hθ.1, hθ.2]
  have ht' : clip z ≤ θ ↔ z ≤ θ := by simpa only [not_lt] using not_congr ht
  rcases hy with rfl | rfl <;> by_cases h : θ < z <;>
    simp [wrongSet, Set.indicator, thresholdMistake, Set.mem_Ico, ht, ht',
      hθ.1, hθ.2, h, ← not_lt, (by norm_num : (1 : ℝ) ≠ -1), (by norm_num : (-1 : ℝ) ≠ 1)]

private theorem wrongVolume {y z : ℝ} (hy : y = -1 ∨ y = 1) :
    (⨍ θ in Set.Ico (-1 : ℝ) 1, (wrongSet y z).indicator (fun _ => (1 : ℝ)) θ) =
      min 1 (max 0 ((1 - y*z)/2)) := by
  have hl : -1 ≤ clip z := le_max_left _ _
  have hu : clip z ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have hm : MeasurableSet (wrongSet y z) := by unfold wrongSet; split <;> exact measurableSet_Ico
  have hs : wrongSet y z ⊆ Set.Ico (-1 : ℝ) 1 := by
    unfold wrongSet
    split
    · exact Set.Ico_subset_Ico le_rfl hu
    · exact Set.Ico_subset_Ico hl le_rfl
  rw [setAverage_eq, setIntegral_indicator hm, Set.inter_eq_right.mpr hs, setIntegral_const,
    smul_eq_mul, smul_eq_mul, Real.volume_real_Ico_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rcases hy with rfl | rfl
  · rw [wrongSet, ite_eq_left rfl, Real.volume_real_Ico_of_le hl]
    unfold clip
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [wrongSet, ite_eq_right (by norm_num : (1 : ℝ) ≠ -1), Real.volume_real_Ico_of_le hu]
    unfold clip
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- One common threshold does at least as well as the average, even though
the errors at different examples use the same draw. -/
theorem thresholdExists {m : ℕ} (y z : Fin m → ℝ) (hy : ∀ i, y i = -1 ∨ y i = 1) :
    ∃ θ ∈ Set.Ico (-1 : ℝ) 1, (∑ i, thresholdMistake (y i) (z i) θ) ≤
      ∑ i, min 1 (max 0 ((1 - y i * z i)/2)) := by
  let f := fun i => (wrongSet (y i) (z i)).indicator (fun _ => (1 : ℝ))
  let S := Set.Ico (-1 : ℝ) 1
  have h0 : volume S ≠ 0 := by unfold S; rw [Real.volume_Ico]; norm_num
  have hfin : volume S ≠ ⊤ := measure_Ico_lt_top.ne
  have hi (i : Fin m) (_ : i ∈ univ) : IntegrableOn (f i) S volume := by
    refine (integrableOn_const hfin).indicator ?_
    unfold wrongSet
    split <;> exact measurableSet_Ico
  have htot : IntegrableOn (∑ i, f i) S volume := by
    rw [show (∑ i, f i) = (fun a => ∑ i, f i a) by ext; simp, IntegrableOn]
    exact integrable_finsetSum _ hi
  obtain ⟨θ,hθ,h⟩ := exists_le_setAverage h0 hfin htot
  rw [setAverage_finsetSum hi, Finset.sum_apply] at h
  refine ⟨θ,hθ,?_⟩
  simpa only [f, S, wrongSpec (hy _) hθ, wrongVolume (hy _)] using h

/-- The OGD box problem is a product of m copies of [0,1]. Feed the
unnormalized gradients to each coordinate, with step ρ/(2√T). -/
theorem boxRegret {m T : ℕ} {ρ ε η : ℝ} {u : ℕ → Fin m → ℝ}
    {p : ℕ → Fin m → ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : 0 < ε) (hη : 0 < η)
    (hsize : 4 ≤ (T : ℝ) * ε^2 * ρ^2) (hstep : 4 * η^2 * T = ρ^2)
    (hrun : ∀ i, IsOGDRun (Set.Icc (0 : ℝ) 1) T (fun _ => η)
      (fun t => p t i) (fun t => u t i / ρ - 1))
    (hu : ∀ t < T, ∀ i, |u t i| ≤ 1)
    (q : Fin m → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ t ∈ range T, ∑ i, p t i * (u t i / ρ - 1)) ≤
      (∑ t ∈ range T, ∑ i, q i * (u t i / ρ - 1)) + T * m * ε := by
  have hs : 1 ≤ η * T * ε := by
    rw [← sq_le_sq₀ (by norm_num) (by positivity)]
    linarith only [hsize, congrArg (fun z : ℝ => z * T * ε^2) hstep]
  have hg (t : ℕ) (ht : t < T) (i : Fin m) : ‖u t i / ρ - 1‖ ≤ 2 / ρ := by
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨hl,hu'⟩ := abs_le.mp (hu t ht i)
    constructor <;> field_simp <;> linarith only [hl,hu',hρ,hρ']
  have hi (i : Fin m) (_ : i ∈ univ) :
      (∑ t ∈ range T, p t i * (u t i / ρ - 1)) ≤
        (∑ t ∈ range T, q i * (u t i / ρ - 1)) + T * ε := by
    let V := fun t => ‖p t i - q i‖^2
    have hpoint (t : ℕ) (ht : t ∈ range T) :
        2 * (p t i * (u t i / ρ - 1) - q i * (u t i / ρ - 1)) ≤
          η⁻¹ * (V t - V (t+1)) + η * (2/ρ)^2 := by
      have h := (hrun i).two_inner_le (convex_Icc _ _) (hq i)
        (mem_range.mp ht) (hg _ (mem_range.mp ht) i) hη (mul_inv_cancel₀ hη.ne')
      rw [Real.inner_apply] at h
      unfold V
      linarith only [h]
    have h := sum_le_sum hpoint
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum (a := η⁻¹), sum_range_sub',
      sum_const, card_range, nsmul_eq_mul] at h
    have hv : V 0 - V T ≤ 1 := by
      have h0 := (hrun i).start
      have hz : ‖p 0 i - q i‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith only [h0.1,h0.2,(hq i).1,(hq i).2]
      unfold V
      linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2, sq_nonneg ‖p T i - q i‖]
    have hc : (T : ℝ) * (η * (2/ρ)^2) = η⁻¹ := by field_simp; linarith only [hstep]
    have hs' : η⁻¹ ≤ T * ε := by rw [inv_le_iff_one_le_mul₀ hη]; linarith only [hs]
    linarith only [h, hc, hs', mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hη.le)]
  have h := sum_le_sum hi
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [sum_comm, sum_comm (s := range T)]
  linarith only [h]


/-- 11.3. A single threshold works against the entire benchmark class.
Here u and v are labeled margins, i.e. a prediction multiplied by the
true sign. The score z removes the labels by multiplying by them again.
The result is conditional on simultaneous weak success. -/
theorem agnosticVote {m T : ℕ} {ρ ε η : ℝ} {u p : ℕ → Fin m → ℝ}
    {y : Fin m → ℝ} {H : Set (Fin m → ℝ)}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : 0 < ε) (hη : 0 < η) (hT : 0 < T)
    (hsize : 4 ≤ (T : ℝ) * ε^2 * ρ^2) (hstep : 4 * η^2 * T = ρ^2)
    (hrun : ∀ i, IsOGDRun (Set.Icc (0 : ℝ) 1) T (fun _ => η)
      (fun t => p t i) (fun t => u t i / ρ - 1))
    (hy : ∀ i, y i = -1 ∨ y i = 1) (hu : ∀ t < T, ∀ i, |u t i| ≤ 1)
    (hv : ∀ v ∈ H, ∀ i, v i = -1 ∨ v i = 1)
    (hw : ∀ t < T, ∀ v ∈ H, WeakCorrelation ρ ε (p t) (u t) v) :
    let z := fun i => y i * ((∑ t ∈ range T, u t i / ρ) / T)
    ∃ θ ∈ Set.Ico (-1 : ℝ) 1, ∀ v ∈ H,
      EmpiricalGoal ε (∑ i, thresholdMistake (y i) (z i) θ) v := by
  intro z
  obtain ⟨θ,hθ,hround⟩ := thresholdExists y z hy
  refine ⟨θ,hθ,?_⟩
  intro v hV
  have hscore (i : Fin m) : y i * z i = (∑ t ∈ range T, u t i / ρ) / T := by
    unfold z
    rcases hy i with h | h <;> simp [h]
  simp only [hscore] at hround
  refine agnosticReduction hρ he.le hT (fun t ht i => (hrun i).mem _ ht.le)
    (fun i => ?_) (fun t ht => hw t ht v hV) (boxRegret hρ hρ' he hη hsize hstep hrun hu) hround
  rcases hv v hV i with h | h <;> norm_num [h]

end Threshold

/-- 11.4. Alternative sufficient condition for T calls in the solutions guide.
The internal EG parameter η represents learning rate 2η on accuracies. -/
theorem recordBound {X : Type*} [Fintype X] {m k T r : ℕ} [NeZero m] [NeZero r]
    {γ δ ε : ℝ} (p : LeanOCO.Chapter09.Law X) (y : X → Bool)
    (W : LeanOCO.Chapter11.Learner X k)
    (hr : r = LeanOCO.Chapter11.repeats T δ)
    (hT : 0 < T) (hg : 0 < γ) (hd : 0 < δ) (he : 0 ≤ ε)
    (hw : ∀ x : Fin m → X, LeanOCO.Chapter11.WeakOn W x y γ (1/2))
    (ht : 16 * Real.log (m : ℝ) ≤ T * γ^2) (hm : T*k < m)
    (hs : (↑(T*k) : ℝ) * (Real.log m + ε) + Real.log (1/δ) ≤ ε * m) :
    LeanOCO.Chapter11.sampleFailure p y (LeanOCO.Chapter11.fixed m (γ/8)) W
      (fun x => LeanOCO.Chapter11.bestLaw W x y r) T ε ≤ 2 * δ := by
  apply LeanOCO.Chapter11.amplified_generalization p y _ W r hr hT
    (LeanOCO.Chapter11.fixed_regret (by positivity)) _ hw hd he hm
  · rw [Nat.cast_sub hm.le]
    linarith only [hs]
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    linarith only [ht, show 0 < (T : ℝ) * γ^2 by positivity]

section Sample
open Real LeanOCO.Chapter11 LeanOCO.Chapter09

/-- 11.4. Invert the log-squared inequality without hiding the confidence
parameter in the logarithm. -/
theorem invertSamples {a M : ℝ} (ha : 68 ≤ a) (hm : 1 ≤ M)
    (hsize : 64 * a * log (2*a)^2 ≤ M) : 4 * a * log (2*M)^2 ≤ M := by
  have ha' : 0 < a := by linarith
  have hm' : 0 < M := by linarith
  let s := √(M / (4*a))
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s^2 = M / (4*a) := sq_sqrt (by positivity)
  have h1 : 4 * log (2*a) ≤ s := by
    have hl : 0 ≤ log (2*a) := log_nonneg (by linarith)
    rw [← sq_le_sq₀ (by positivity) hs.le, hs2, le_div_iff₀ (by positivity)]
    linarith only [hsize]
  have h2 : 6 * log 2 ≤ log (2*a) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2^6) (by linarith : (2 : ℝ)^6 ≤ 2*a)
    rw [log_pow] at h
    norm_num at h
    exact h
  have eq : 2*M = 2*a * 2^6 * (s/4)^2 := by
    rw [div_pow, hs2]
    field_simp
    ring
  have hu : log (2*M) ≤ s := by
    rw [eq, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow]
    norm_num
    linarith only [h1,h2,log_le_sub_one_of_pos (by positivity : 0 < s/4)]
  have hb := pow_le_pow_left₀ (log_nonneg (show 1 ≤ 2*M by linarith)) hu 2
  rw [hs2, le_div_iff₀ (by positivity), mul_comm] at hb
  exact hb

/-- 11.4. On finite populations the draft's explicit sample threshold
suffices using T = ceil(16 log(2m)/γ²) and the best of ceil(log₂(T/δ))
independent calls in each round. -/
theorem guideSample {X : Type*} [Fintype X] {m k : ℕ} [NeZero m]
    {γ δ ε : ℝ} (p : Law X) (y : X → Bool) (W : Learner X k)
    (hk : 1 ≤ k) (hg : 0 < γ) (hg' : γ ≤ 1/2) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hw : ∀ x : Fin m → X, WeakOn W x y γ (1/2))
    (hs : let a := 17 * (k : ℝ) / (ε * γ^2)
          max (64 * a * log (2*a)^2) (2/ε * log (1/δ)) ≤ (m : ℝ)) :
    let T := ⌈16 * log (2 * (m : ℝ)) / γ^2⌉₊
    ∃ (r : ℕ) (hr : NeZero r), r = repeats T δ ∧
      sampleFailure p y (fixed m (γ/8)) W
        (fun x => @bestLaw X m k W x y r hr) T ε ≤ 2 * δ := by
  intro T
  let a := 17 * (k : ℝ) / (ε * γ^2)
  have ha : 68 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk, pow_le_pow_left₀ hg.le hg' 2,
      mul_le_mul_of_nonneg_right he' (sq_nonneg γ)]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm' : (0 : ℝ) < m := by linarith
  have hm0 := invertSamples ha hm ((max_le_iff.mp hs).1)
  have hconf : 2 * log (1/δ) ≤ ε * m := by
    have h := (max_le_iff.mp hs).2
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at h
    linarith only [h]
  have hlm := log_nonneg hm
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h2
  have hlog := log_mul (by norm_num : (2 : ℝ) ≠ 0) hm'.ne'
  have hl : 0 < log (2 * (m : ℝ)) := log_pos (by linarith)
  have ht : 16 * log (2 * m) ≤ T * γ^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hT : 0 < T := by
    have h : (0 : ℝ) < T := lt_of_lt_of_le
      (by positivity : 0 < 16 * log (2 * (m : ℝ)) / γ^2) (Nat.le_ceil _)
    exact_mod_cast h
  have htu : (T : ℝ) * γ^2 ≤ 17 * log (2*m) := by
    have hi : (T : ℝ) < 16 * log (2*m) / γ^2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at hi
    linarith only [hi, hlog, h2, hlm, pow_le_pow_left₀ hg.le hg' 2]
  have hL : (↑(T*k) : ℝ) ≤ ε * a * log (2*m) := by
    unfold a
    rw [Nat.cast_mul]
    field_simp
    exact htu
  have hp : (↑(T*k) : ℝ) * (log m + ε) ≤ ε * m / 2 := by
    have ha' : 0 < a := by linarith
    have h := mul_le_mul hL (by linarith : log m + ε ≤ 2 * log (2*m))
      (by positivity) (by positivity)
    linarith only [h, mul_le_mul_of_nonneg_left hm0 he.le]
  have hk' : T*k < m := by
    have h : (↑(T*k) : ℝ) < m := by
      apply lt_of_mul_lt_mul_left _ he.le
      linarith only [hp, mul_nonneg (Nat.cast_nonneg (T*k)) hlm, mul_pos he hm']
    exact_mod_cast h
  let r := repeats T δ
  let : NeZero r := ⟨(repeats_pos hT hd hd').ne'⟩
  refine ⟨r, inferInstance, rfl, recordBound p y W rfl hT hg hd he.le hw ?_ hk' ?_⟩
  · linarith only [ht,hlog,h2]
  · linarith only [hp,hconf]

end Sample

section Online

open LeanOCO.Chapter12 LeanOCO.Chapter02 LeanOCO.Chapter06.Explore MeasureTheory
open scoped NNReal Gradient

variable {A : Type*} {T N : ℕ} {γ R : ℝ}


noncomputable def binarySlope (y z : ℝ) : ℝ :=
  -y + if z < -1 then -1 else if 1 < z then 1 else 0

/-- 12.1. The penalty supports the clipped reward at either sign, with
normalized feedback in the allowed interval. -/
theorem clipping {y z h : ℝ} (hy : y = -1 ∨ y = 1) (hh : h ∈ Set.Icc (-1 : ℝ) 1) :
    y * (h - clip z) ≤ binarySlope y z * (z - h) ∧ |binarySlope y z| ≤ 2 := by
  unfold binarySlope clip
  rcases lt_trichotomy z (-1) with hz | hz | hz
  · rw [ite_eq_left hz, min_eq_left (by linarith : z ≤ 1), max_eq_left hz.le]
    rcases hy with rfl | rfl <;> constructor <;> norm_num
    all_goals linarith only [hz, hh.1]
  · subst z
    rcases hy with rfl | rfl <;> norm_num
  · rw [ite_eq_right (not_lt.mpr hz.le)]
    by_cases h' : 1 < z
    · rw [ite_eq_left h', min_eq_right h'.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      rcases hy with rfl | rfl <;> constructor
      all_goals first | solve | norm_num | linarith only [h', hh.2]
    · rw [ite_eq_right h', min_eq_left (not_lt.mp h'), max_eq_right hz.le]
      rcases hy with rfl | rfl <;> norm_num

/-- 12.1. For one call the weak inequality must hold on feedback generated
from the current response w. Only the realized stream is needed. -/
theorem binarySingle {w y h : ℕ → ℝ} (hg : 0 < γ)
    (hy : ∀ t < T, y t = -1 ∨ y t = 1)
    (hh : ∀ t < T, h t ∈ Set.Icc (-1 : ℝ) 1)
    (hw : ∀ b : ℕ → ℝ, (∀ t < T, b t = -binarySlope (y t) (w t / γ) / 4) →
      (∀ t < T, |b t| ≤ 1) →
      γ * (∑ t ∈ range T, b t * h t) - R ≤ ∑ t ∈ range T, b t * w t) :
    (∑ t ∈ range T, y t * (h t - clip (w t / γ))) ≤ 4 * R / γ := by
  let g := fun t => binarySlope (y t) (w t / γ)
  let b := fun t => -(g t) / 4
  have hclip (t : ℕ) (ht : t < T) := clipping (z := w t / γ) (hy t ht) (hh t ht)
  have hb (t : ℕ) (ht : t < T) : |b t| ≤ 1 := by
    unfold b g
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [(hclip t ht).2]
  have hsum (t : ℕ) (ht : t ∈ range T) :
      γ * (y t * (h t - clip (w t / γ))) ≤ 4 * (γ * (b t * h t) - b t * w t) := by
    refine (mul_le_mul_of_nonneg_left (hclip t (mem_range.mp ht)).1 hg.le).trans_eq ?_
    unfold b g
    field_simp
    ring
  have hs := sum_le_sum hsum
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum] at hs
  rw [le_div_iff₀ hg, mul_comm]
  linarith only [hs, hw b (fun _ _ => rfl) hb]

/-- 12.1. Implement the single-call protocol causally, using the book's
weak-learner interface. Only the past normalized slopes enter the next call. -/
theorem binaryRun {H : Set (A → ℝ)} {h : A → ℝ} {W : Learner A ℝ} {y : ℕ → ℝ}
    (hw : IsWeak W (Set.Icc (-1 : ℝ) 1) 0 H γ R T)
    (hg : 0 < γ) (hy : ∀ t < T, y t = -1 ∨ y t = 1)
    (a : ℕ → A) (hh : h ∈ convexHull ℝ H)
    (hH : ∀ u ∈ H, ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) :
    let z := OneCall.scaled W a 0 γ 4 (fun t => binarySlope (y t))
    (∑ t ∈ range T, y t * (h (a t) - clip (z t))) ≤ 4 * R / γ := by
  intro z
  let g := fun t => binarySlope (y t) (z t)
  have hc (t : ℕ) (ht : t < T) :=
    clipping (z := z t) (hy t ht) (hull_mem (convex_Icc _ _) hH hh (a t))
  have hd (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
      ‖x-v‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx.1,hx.2,hv.1,hv.2]
  have hgr (t : ℕ) (ht : t < T) : ‖g t‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact (hc t ht).2
  have hb := hw.scaled hg (by norm_num : (0 : ℝ) < 2 * 2) hd a g hgr hh
  rw [show (2:ℝ)*2 = 4 by norm_num] at hb
  refine le_trans (sum_le_sum (fun t ht => (hc t (mem_range.mp ht)).1)) (le_trans (le_of_eq ?_) hb)
  refine sum_congr rfl fun t _ => ?_
  have heq : z t = amplify 0 γ (response W a (normalize 4 g) t) :=
    OneCall.scaled_eq W a 0 γ 4 (fun t => binarySlope (y t)) t
  rw [← heq, Real.inner_apply]

/-- 12.1. The conditional probability of a wrong randomized sign. -/
theorem signError {y x : ℝ} (hy : y = -1 ∨ y = 1) :
    (if y = -1 then (1+x)/2 else 1 - (1+x)/2) = (1-y*x)/2 := by
  rcases hy with rfl | rfl <;> norm_num
  ring

/-- Linear losses on a real inner product space. -/
noncomputable def rewardLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r x : E) : ℝ := -inner ℝ r x

theorem rewardConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : E) : ConvexOn ℝ Set.univ (rewardLoss r) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ _
  simp only [rewardLoss, inner_add_right, real_inner_smul_right, smul_eq_mul]
  exact le_of_eq (by ring)

theorem rewardLip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : ℝ≥0} {r : E} (hr : ‖r‖ ≤ G) : LipschitzWith G (rewardLoss r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, rewardLoss, rewardLoss, neg_sub_neg, ← inner_sub_right, norm_sub_rev x y]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

noncomputable def binaryProjection : ℝ → ℝ :=
  projection (K := Set.Icc (-1 : ℝ) 1) ⟨0, by constructor <;> norm_num⟩
    isClosed_Icc (convex_Icc _ _)

/-- 12.1. The n-copy algorithm. Each learner receives normalized gradients of
the uniformly smoothed distance penalty, evaluated at the previous stage.
IsWeak is the deterministic, sequence-wise form of the weak guarantee. -/
theorem binaryMany (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    {H : Set (A → ℝ)} {h : A → ℝ} {W : ℕ → Learner A ℝ} {y : ℕ → ℝ}
    (hw : ∀ i < N, IsWeak (W i) (Set.Icc (-1 : ℝ) 1) 0 H γ R T)
    (hg : 0 < γ) (hy : ∀ t < T, y t = -1 ∨ y t = 1)
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H)
    (hH : ∀ u ∈ H, ∀ x, u x ∈ Set.Icc (-1 : ℝ) 1) :
    let s := boost μ binaryProjection W a 0 γ 2 (2 / (γ * Real.sqrt N)) 1
      (fun t => rewardLoss (y t)) N
    (∑ t ∈ range T, y t * (h (a t) - s t)) ≤
      12 * T / (γ * Real.sqrt N) + 4 * R / γ := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
      ‖x-z‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx.1,hx.2,hz.1,hz.2]
  have hl (t : ℕ) (ht : t < T) : LipschitzWith 1 (rewardLoss (y t)) := by
    apply rewardLip
    rcases hy t ht with h | h <;> simp [h]
  have hb := boost_book μ hw (convex_Icc _ _) (by constructor <;> norm_num) isClosed_Icc hg
    (by norm_num) (by norm_num) hd (fun t _ => rewardConvex (y t)) hl a hN hh hH
  norm_num [Module.finrank_self] at hb
  rw [← sub_le_iff_le_add, ← sum_sub_distrib] at hb
  intro s
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun t _ => ?_
  change y t * (h (a t) - s t) = rewardLoss (y t) (s t) - rewardLoss (y t) (h (a t))
  simp only [rewardLoss, Real.inner_apply]
  ring

open LeanOCO.Chapter12.ProductLaw in
/-- 12.1–2. For independent random seeds and fixed input data the same
calculation holds in expectation under LeanRegret's integrability hypotheses. -/
theorem independentCopies {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    (μ : Measure E) [μ.IsAddHaarMeasure] {G : ℝ≥0} {f : ℕ → E → ℝ}
    {W : ℕ → S → Learner A E} {K : Set E} {c : E} {D : ℝ} {H : Set (A → E)} {h : A → E}
    (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ u ∈ H, ∀ x, u x ∈ K) :
    let δ := D * Real.sqrt (Module.finrank ℝ E) / (γ * Real.sqrt N)
    let proj := projection ⟨c,hc⟩ hcl hK
    let P := Measure.pi (fun _ : Fin N => ν)
    let F' := fun t => extension μ proj G δ (f t)
    let x := fun (ω : Fin N → S) => cascade (copies W ω) a c γ (2 * G * D) (feedback μ proj G δ f)
    let actual := fun ω => ∑ t ∈ range T, (f t (proj (x ω N t)) - f t (h (a t)))
    (∀ i ≤ N, Integrable (fun ω => ∑ t ∈ range T, (F' t (x ω i t) - F' t (h (a t)))) P) →
    Integrable actual P →
    (∫ ω, ∑ t ∈ range T, (f t (boost μ proj (copies W ω) a c γ D δ G f N t) -
      f t (h (a t))) ∂P) ≤
      6 * Real.sqrt (Module.finrank ℝ E) * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ :=
  boost_book_mean μ hw hK hc hcl hγ hG hD hd hf hl a hN hh hH

section Articles

variable {m : ℕ}

/-- 12.2. The simplex diameter in the Euclidean metric. -/
theorem simplexDiameter (x : Point m) (hx : x ∈ simplex m)
    (y : Point m) (hy : y ∈ simplex m) : ‖x-y‖ ≤ Real.sqrt 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ i, (x i + y i) := by
      refine sum_le_sum fun i _ => ?_
      have hx' := (single_le_sum (f := fun j => x j) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2
      have hy' := (single_le_sum (f := fun j => y j) (fun j _ => hy.1 j) (mem_univ i)).trans_eq hy.2
      rw [PiLp.sub_apply]
      nlinarith only [mul_nonneg (hx.1 i) (hy.1 i), mul_le_of_le_one_left (hx.1 i) hx',
        mul_le_of_le_one_left (hy.1 i) hy']
    _ = 2 := by rw [sum_add_distrib, hx.2, hy.2]; norm_num

theorem dotReward (r x : Point m) : inner ℝ r x = ∑ i, x i * r i := by
  simp only [PiLp.inner_apply, Real.inner_apply, mul_comm]

/-- 12.2. The weak learner's range test over the simplex is equivalent to
coordinate spread at most one. Both sides are invariant under negation. -/
theorem articleSpread (r : Point m) :
    (∀ x ∈ simplex m, ∀ y ∈ simplex m, inner ℝ r (x-y) ≤ 1) ↔
    ∀ i j, r i - r j ≤ 1 := by
  constructor
  · intro h i j
    have hw := h _ (arm_mem i) _ (arm_mem j)
    rw [inner_sub_right, real_inner_comm (arm i), real_inner_comm (arm j)] at hw
    simpa [arm, EuclideanSpace.inner_single_left] using hw
  intro h x hx y hy
  have hrow (i : Fin m) : r i ≤ 1 + inner ℝ r y := by
    have hsum := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (h i j) (hy.1 j)
    simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, hy.2, one_mul] at hsum
    rw [dotReward]
    linarith only [hsum]
  have hs := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hx.1 i)
  rw [← sum_mul, hx.2, one_mul] at hs
  rw [inner_sub_right, dotReward r x]
  linarith only [hs]

noncomputable def centerGain (r : Point m) : Point m :=
  WithLp.toLp 2 fun i => r i - 1/2

noncomputable def articleG (m : ℕ) : ℝ≥0 := ⟨Real.sqrt m / 2, by positivity⟩

theorem centerNorm {r : Point m} (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    ‖centerGain r‖ ≤ articleG m := by
  change _ ≤ Real.sqrt m / 2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), div_pow,
    Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin m, (1/4 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      change (r i - 1 / 2) ^ 2 ≤ 1 / 4
      nlinarith only [(hr i).1, (hr i).2]
    _ = _ := by simp; ring

theorem centeredLoss {p : Point m} (hp : p ∈ simplex m) (r : Point m) :
    rewardLoss (centerGain r) p = 1 / 2 - inner ℝ r p := by
  rw [rewardLoss, dotReward, dotReward]
  change -(∑ i, p i * (r i - 1 / 2)) = _
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2]
  ring

variable [NeZero m]

noncomputable def articleProjection (m : ℕ) [NeZero m] : Point m → Point m :=
  projection (K := simplex m) ⟨uniform m, uniform_mem⟩ simplex_closed simplex_convex

/-- 12.2. Use the uniform distribution as the reference point c. This is
equivalent to translating the simplex by −c. The policy comparator can
itself be a mixture. The reward is conditional on a draw from the play. -/
theorem articleBoost (μ : Measure (Point m)) [μ.IsAddHaarMeasure]
    {H : Set (A → Point m)} {h : A → Point m} {W : ℕ → Learner A (Point m)}
    {r : ℕ → Point m}
    (hw : ∀ i < N, IsWeak (W i) (simplex m) (uniform m) H γ R T)
    (hg : 0 < γ) (hr : ∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) 1)
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H)
    (hH : ∀ u ∈ H, ∀ x, u x ∈ simplex m) :
    let s := boost μ (articleProjection m) W a (uniform m) γ (Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt m / (γ * Real.sqrt N)) (articleG m)
      (fun t => rewardLoss (centerGain (r t))) N
    (∑ t ∈ range T, (inner ℝ (r t) (h (a t)) - inner ℝ (r t) (s t))) ≤
      3 * Real.sqrt 2 * m * T / (γ * Real.sqrt N) + Real.sqrt (2 * m) * R / γ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hG : 0 < articleG m := by change (0 : ℝ) < Real.sqrt m / 2; positivity
  have hb := boost_book μ hw simplex_convex uniform_mem simplex_closed hg hG
    (by positivity) simplexDiameter (fun t _ => rewardConvex (centerGain (r t)))
    (fun t ht => rewardLip (centerNorm (hr t ht))) a hN hh hH
  rw [show Module.finrank ℝ (Point m) = m from finrank_euclideanSpace_fin] at hb
  intro s
  have hp (x : Point m) : IsProjection (simplex m) x (articleProjection m x) :=
    projection_spec ⟨_,uniform_mem⟩ simplex_closed simplex_convex x
  refine le_trans (le_of_eq ?_) (hb.trans_eq ?_)
  · refine sum_congr rfl fun t _ => ?_
    have hs : s t ∈ simplex m := boost_mem μ hp W a _ _ _ _ _ _ _ _
    change _ = rewardLoss (centerGain (r t)) (s t) - rewardLoss (centerGain (r t)) (h (a t))
    rw [centeredLoss hs, centeredLoss (hull_mem simplex_convex hH hh (a t))]
    ring
  · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    change 6 * Real.sqrt m * (Real.sqrt m / 2) * Real.sqrt 2 * T / (γ * Real.sqrt N) +
      2 * (Real.sqrt m / 2) * Real.sqrt 2 * R / γ = _
    rw [show 6 * Real.sqrt m * (Real.sqrt m / 2) = 3 * m by
      linarith only [Real.sq_sqrt hm.le]]
    ring

end Articles

/-- 12.3. Combine the gradient, smoothness, Lipschitz and pointwise
error statements. The definition in LeanRegret uses a minimizing point.
The first conjunct checks its agreement with the infimum in the exercise. -/
theorem envelope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {τ : ℝ} {G : ℝ≥0} {f : E → ℝ}
    (hτ : 0 < τ) (hf : ConvexOn ℝ Set.univ f) (hl : LipschitzWith G f) :
    (∀ x, moreau f τ x = ⨅ y, (f y + ‖x-y‖^2 / (2*τ))) ∧
    (∀ x, HasGradientAt (moreau f τ) (proxGrad f τ x) x) ∧
    (∀ x y, ‖∇ (moreau f τ) x - ∇ (moreau f τ) y‖ ≤ (1/τ) * ‖x-y‖) ∧
    LipschitzWith G (moreau f τ) ∧
    (∀ x, |moreau f τ x - f x| ≤ τ * (G : ℝ)^2 / 2) := by
  refine ⟨?_, moreau_gradient hτ hf hl, moreau_smooth hτ hf hl, moreau_lipschitz hτ hf hl, ?_⟩
  · intro x
    exact (IsLeast.csInf_eq (s := Set.range (proxCost f τ x))
      ⟨⟨prox f τ x,rfl⟩, by rintro _ ⟨z,rfl⟩; exact prox_min hτ hl x z⟩).symm
  · intro x
    obtain ⟨hu,hlow⟩ := moreau_error hτ hl x
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [hlow]

/-- 12.4. This time use precisely the penalized loss and smoothing radius
in the guide. Adding the uniform offset does not change the gradients.
We therefore charge the offset once per round in the final comparison. -/
theorem penalizedBoost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {c : E} {D : ℝ} {G : ℝ≥0}
    {H : Set (A → E)} {h : A → E} {W : ℕ → Learner A E} {f : ℕ → E → ℝ}
    (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ p ∈ H, ∀ x, p x ∈ K) :
    let τ := D / (G * γ * Real.sqrt N)
    let p := projection ⟨c,hc⟩ hcl hK
    let g := fun t => proxGrad (penalize p G (f t)) τ
    (∑ t ∈ range T, (f t (predict p W a c γ (2*G*D) g N t) - f t (h (a t)))) ≤
      4 * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  intro τ p g
  have ht : 0 < τ := by unfold τ; positivity
  have hp : ∀ x, IsProjection K x (p x) := projection_spec ⟨_,hc⟩ hcl hK
  let F := fun t => penalize p G (f t)
  have hcF (t : ℕ) (h : t < T) : ConvexOn ℝ Set.univ (F t) := penalty_convex hp hK (hf t h) G
  have hlF (t : ℕ) (h : t < T) : LipschitzWith (G+G) (F t) := penalty_lipschitz hp (hl t h) G
  have hm : Models (fun t => moreau (F t) τ) g (2 * G) (1/τ) T := by
    refine ⟨fun t h => (moreau_models ht (hcF t h) (hlF t h)).1,
      fun t h => (moreau_models ht (hcF t h) (hlF t h)).2, ?_⟩
    intro t h x
    simpa only [NNReal.coe_add, two_mul] using proxGrad_bound ht (hcF t h) (hlF t h) x
  have hs := proxy_regret hw hK hc hγ (by positivity) hd (by positivity) hm a hN hh hH
    (proj := p) (f := f) (C₁ := 2*τ*(G : ℝ)^2) (C₂ := 0) (by
      intro t h x
      refine (projection_penalty p (hl t h) x).trans ?_
      have he := (moreau_error ht (hlF t h) x).2
      rw [NNReal.coe_add] at he
      exact he.trans_eq (by ring)) (by
      intro t h u hu
      refine (moreau_error ht (hlF t h) u).1.trans_eq ?_
      simp [F, penalize, distance_zero hp hu])
  refine hs.trans_eq ?_
  unfold τ
  field_simp
  linarith only [congrArg (fun z : ℝ => D * (G : ℝ) * (T : ℝ) * z)
    (Real.sq_sqrt (Nat.cast_nonneg N))]

open LeanOCO.Chapter12.ProductLaw in
/-- 12.4. Independent weak learners with guarantees in expectation.
The contexts, comparator and losses are fixed. We require integrability of
the actual regret and each stage's smoothed regret under the product law. -/
theorem penalizedMean {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {c : E} {D : ℝ} {G : ℝ≥0}
    [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {H : Set (A → E)} {h : A → E} {W : ℕ → S → Learner A E} {f : ℕ → E → ℝ}
    (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ p ∈ H, ∀ x, p x ∈ K) :
    let τ := D / (G * γ * Real.sqrt N)
    let p := projection ⟨c,hc⟩ hcl hK
    let g := fun t => proxGrad (penalize p G (f t)) τ
    let M := fun t => moreau (penalize p G (f t)) τ
    let P := Measure.pi (fun _ : Fin N => ν)
    let x := fun (ω : Fin N → S) => cascade (copies W ω) a c γ (2*G*D) g
    let actual := fun ω => ∑ t ∈ range T, (f t (p (x ω N t)) - f t (h (a t)))
    (∀ i ≤ N, Integrable (fun ω => ∑ t ∈ range T, (M t (x ω i t) - M t (h (a t)))) P) →
    Integrable actual P →
    (∫ ω, actual ω ∂P) ≤
      4 * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  intro τ p g M P x actual hint ha
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have ht : 0 < τ := by unfold τ; positivity
  have hp : ∀ z, IsProjection K z (p z) := projection_spec ⟨_,hc⟩ hcl hK
  let F := fun t => penalize p G (f t)
  have hcF (t : ℕ) (h : t < T) : ConvexOn ℝ Set.univ (F t) := penalty_convex hp hK (hf t h) G
  have hlF (t : ℕ) (h : t < T) : LipschitzWith (G+G) (F t) := penalty_lipschitz hp (hl t h) G
  have hm : Models M g (2 * G) (1/τ) T := by
    refine ⟨fun t h => (moreau_models ht (hcF t h) (hlF t h)).1,
      fun t h => (moreau_models ht (hcF t h) (hlF t h)).2, ?_⟩
    intro t h z
    simpa only [NNReal.coe_add, two_mul] using proxGrad_bound ht (hcF t h) (hlF t h) z
  let C := 2 * τ * (G : ℝ)^2
  let gap := fun ω => ∑ t ∈ range T, (M t (x ω N t) - M t (h (a t)))
  have hcomp (ω : Fin N → S) : actual ω ≤ gap ω + T * C := by
    have heq : (T : ℝ) * C = ∑ _t ∈ range T, C := by rw [sum_const,card_range,nsmul_eq_mul]
    unfold actual gap
    rw [heq, ← sum_add_distrib]
    refine sum_le_sum fun t ht' => ?_
    have hlt := mem_range.mp ht'
    have h₁ : f t (p (x ω N t)) ≤ M t (x ω N t) + C := by
      refine (projection_penalty p (hl t hlt) _).trans ?_
      have he := (moreau_error ht (hlF t hlt) (x ω N t)).2
      rw [NNReal.coe_add] at he
      change _ ≤ moreau (F t) τ (x ω N t) + 2 * τ * (G : ℝ)^2
      exact he.trans_eq (by ring)
    have h₂ : M t (h (a t)) ≤ f t (h (a t)) := by
      refine (moreau_error ht (hlF t hlt) _).1.trans_eq ?_
      simp [F,penalize,distance_zero hp (hull_mem hK hH hh (a t))]
    linarith only [h₁,h₂]
  have hs := smooth_regret_mean hw hK hc hγ (by positivity) hd (by positivity) hm a hN hh hint
  have hgi : Integrable gap P := hint N le_rfl
  have hb := integral_mono ha (hgi.add (integrable_const ((T : ℝ) * C))) hcomp
  simp only [Pi.add_apply] at hb
  rw [integral_add hgi (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  refine hb.trans ((add_le_add hs (le_refl ((T : ℝ)*C))).trans_eq ?_)
  unfold C τ
  field_simp
  linarith only [congrArg (fun z : ℝ => (T : ℝ) * z)
    (Real.sq_sqrt (Nat.cast_nonneg N))]

end Online
end OCOSolutions.Tracking
