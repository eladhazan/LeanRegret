module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.Prod
public import LeanOCO.Chapter03.MeasureLowerBound
public import LeanOCO.Chapter06.Centered
public import LeanOCO.Chapter06.FKMBound
public import LeanOCO.Chapter06.Radius
public import LeanOCO.Chapter13.Polar

@[expose] public section

/-!
# Bandit convex optimization and approachability

The sphere formula, projection and Blackwell reductions are imported
theorems. Histories in the sign game have newest sign first.
-/


namespace OCOSolutions.Geometry

open MeasureTheory Metric Finset
open scoped NNReal Gradient Pointwise Topology
open LeanOCO.Chapter02 LeanOCO.Chapter03 LeanOCO.Chapter06 LeanOCO.Chapter06.FKM
open LeanOCO.Chapter13

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Signs

/-- A unit direction reduces the entire ball to the interval of diameter two. -/
theorem direction_bound {e x : E} (he : ‖e‖ = 1) (hx : x ∈ closedBall (0 : E) 1) :
    inner ℝ e x ∈ Set.Icc (-(2 / 2 : ℝ)) (2 / 2) := by
  rw [mem_closedBall, dist_zero_right] at hx
  have h := abs_real_inner_le_norm e x
  rw [he, one_mul] at h
  have h' := abs_le.mp (h.trans hx)
  norm_num
  exact h'

/-- The comparator is a point of the original ball, and minimizes the
sum of linear losses there. Both endpoint signs are allowed. -/
theorem direction_comparator {e : E} (he : ‖e‖ = 1) (s : List Bool) :
    let z := bestEndpoint 2 s • e
    z ∈ closedBall (0 : E) 1 ∧
    inner ℝ e z = bestEndpoint 2 s ∧
    IsMinOn (fun x => fixedLoss 1 s (inner ℝ e x)) (closedBall (0 : E) 1) z := by
  dsimp only
  have hd := bestEndpoint_isMin (D := 2) (G := 1) (by norm_num) zero_le_one s
  have hz : inner ℝ e (bestEndpoint 2 s • e) = bestEndpoint 2 s := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  refine ⟨?_, hz, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, he, mul_one, Real.norm_eq_abs]
    have ha := hd.1
    norm_num at ha
    exact abs_le.mpr ha
  · intro x hx
    change fixedLoss 1 s (inner ℝ e (bestEndpoint 2 s • e)) ≤ _
    rw [hz]
    exact hd.2 (direction_bound he hx)

/-- 6.1. Even if the whole sign history is revealed, a fixed loss sequence
forces the stated expected regret. Bandit policies form a subclass.
The interval regret uses losses σ⟨e,x⟩ and the comparator just proved. -/
theorem unit_ball_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {e : E} (he : ‖e‖ = 1)
    (A : Ω → List Bool → ↥(closedBall (0 : E) 1)) (T : ℕ)
    (hi : ∀ s : List Bool, s.length = T →
      Integrable (fun ω => intervalRegret 1
        (D := 2) (fun h => ⟨inner ℝ e (A ω h : E), direction_bound he (A ω h).property⟩) s) μ) :
    ∃ s : List Bool, s.length = T ∧ Real.sqrt T / Real.sqrt 3 ≤
      ∫ ω, intervalRegret 1 (D := 2)
        (fun h => ⟨inner ℝ e (A ω h : E), direction_bound he (A ω h).property⟩) s ∂μ := by
  simpa using measure_regret_lower_bound (μ := μ) (D := 2) (G := 1)
    (by norm_num) zero_le_one
    (fun ω h => ⟨inner ℝ e (A ω h : E), direction_bound he (A ω h).property⟩) T hi

end Signs

section Information

/-- 6.2. A continuous common perturbation leaves all mixed observations
in [0,1]. Its slope is bounded below even for a pure action. -/
theorem mixed_observation {a z : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1/2))
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    z - a*z*(1-z) ∈ Set.Icc (0 : ℝ) 1 ∧
    HasDerivAt (fun t => t - a*t*(1-t)) (1 + a*(2*z-1)) z ∧
    1/2 ≤ 1 + a*(2*z-1) := by
  have h := mul_nonneg ha.1 hz.1
  have hp := mul_nonneg h (sub_nonneg.mpr hz.2)
  refine ⟨⟨?_, by linarith [hz.2]⟩, ?_, by nlinarith [ha.2]⟩
  · nlinarith [mul_le_mul_of_nonneg_right ha.2 hz.1, mul_nonneg h hz.1, hz.1]
  · convert (hasDerivAt_id' z).sub (((hasDerivAt_id' z).const_mul a).mul
      ((hasDerivAt_id' z).const_sub 1)) using 1
    ring

/-- The KL integrand is upper-bounded by a polynomial with an explicit
antiderivative. Its integral over the unit interval is at most a²/3. -/
theorem observation_entropy {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1/2)) :
    (∫ z in (0 : ℝ)..1, (1+a*(2*z-1))*Real.log (1+a*(2*z-1))) ≤ a^2/3 := by
  let p := fun z : ℝ => 1+a*(2*z-1)
  let F := fun z : ℝ => a*(z^2-z)+a^2*(4*z^3/3-2*z^2+z)
  have hp (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < p z := by
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (mixed_observation ha hz).2.2
  have hc : Continuous p := by unfold p; fun_prop
  have hi : ContinuousOn (fun z => p z * Real.log (p z)) (Set.Icc 0 1) :=
    hc.continuousOn.mul (hc.continuousOn.log fun z hz => (hp z hz).ne')
  have hj : Continuous (fun z => p z * (p z - 1)) := by fun_prop
  have hd (z : ℝ) : HasDerivAt F (p z * (p z - 1)) z := by
    have H := hasDerivAt_id' z
    convert (((H.pow 2).sub H).const_mul a).add
      (((((H.pow 3).const_mul 4).div_const 3).sub ((H.pow 2).const_mul 2) |>.add H).const_mul
        (a^2)) using 1
    unfold p
    ring
  refine (intervalIntegral.integral_mono_on (f := fun z => p z * Real.log (p z))
    (g := fun z => p z * (p z - 1)) zero_le_one
    (hi.intervalIntegrable_of_Icc zero_le_one) (hj.intervalIntegrable _ _) ?_).trans_eq ?_
  · intro z hz
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hp z hz)) (hp z hz).le
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
        (hj.intervalIntegrable _ _)]
    unfold F
    ring

/-- From the joint KL and Pinsker bounds, a least-visited coordinate in the
null environment suffices. N and M denote expected play masses in the null
and corresponding alternative, R expected regret. -/
theorem simplex_information_bound {d : ℕ} (hd : 2 ≤ d)
    {T ε : ℝ} (hT : 0 < T) (he : 0 ≤ ε) (htune : 4 * ε^2 * T ≤ d)
    (N M KL R : Fin d → ℝ) (hs : ∑ i, N i = T)
    (hkl : ∀ i, KL i ≤ ε^2 / 3 * N i)
    (hpinsker : ∀ i, 2 * ((M i - N i)/T)^2 ≤ KL i)
    (hr : ∀ i, R i = ε / 6 * (T - M i)) :
    ∃ i, ε * T / 24 ≤ R i := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hm : ∃ i, N i ≤ T / d := by
    by_contra! h
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hh := Finset.sum_lt_sum_of_nonempty hne (fun i _ => h i)
    rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hdpos.ne'] at hh
    exact lt_irrefl _ hh
  obtain ⟨i, hi⟩ := hm
  have hi' : N i ≤ T/2 := hi.trans (div_le_div_of_nonneg_left hT.le (by norm_num) hd')
  have hk : KL i ≤ 1/12 := by
    refine (hkl i).trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_)
    field_simp
    linarith
  have hb : (M i - N i)/T ≤ 1/4 := by
    nlinarith [hpinsker i, sq_nonneg ((M i - N i)/T - 1/4)]
  have hmi := (div_le_iff₀ hT).mp hb
  refine ⟨i, ?_⟩
  rw [hr]
  nlinarith [mul_le_mul_of_nonneg_left (show T/4 ≤ T - M i by linarith) he]

end Information

section Contraction

variable {K : Set E} {δ : ℝ}

/-- 6.3. The origin-centered contraction, including the endpoint δ = 1. -/
theorem contraction_convex (hc : Convex ℝ K) (δ : ℝ) :
    Convex ℝ ((1 - δ) • K) := hc.smul _

/-- 6.4. The entire closed query ball fits. -/
theorem query_ball (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) {x : E} (hx : x ∈ (1 - δ) • K) :
    closedBall x δ ⊆ K := by
  intro y hy
  have h : y - x ∈ closedBall (0 : E) δ := by
    simpa [mem_closedBall, dist_eq_norm] using hy
  simpa using query_mem hc hb hd hd' hx h

/-- The same claim for contraction toward 1/2 fails even on [-1,1]. -/
theorem shifted_counterexample (hd : 0 < δ) :
    (1 - δ) * 1 + δ * (1/2) + δ > 1 := by linarith

end Contraction

section VectorExample

local notation "Action" => Set.Icc (0 : ℝ) 1

/-- The two entries are probabilities of playing action 1. -/
def vectorPayoff (x y : ℝ) : Lift ℝ := WithLp.toLp 2 (x-y, y-x-x*y)

def targetSquare : Set (Lift ℝ) :=
  {z | z.fst ∈ Set.Icc (-1 : ℝ) 0 ∧ z.snd ∈ Set.Icc (-1 : ℝ) 0}

/-- This formula really is the mixed extension of a two-by-two vector game. -/
theorem binary_extension (x y : ℝ) :
    vectorPayoff x y =
      ((1-x)*(1-y)) • vectorPayoff 0 0 + ((1-x)*y) • vectorPayoff 0 1 +
      (x*(1-y)) • vectorPayoff 1 0 + (x*y) • vectorPayoff 1 1 := by
  apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [vectorPayoff] <;> ring

theorem target_convex : Convex ℝ targetSquare := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, convex_Icc _ _ hx.2 hy.2 ha hb hab⟩

/-- 13.1. The first component against 0 and the second component against
1 already preclude a single mixed response. -/
theorem no_fixed_strategy :
    ¬ ∃ x ∈ Action, ∀ y ∈ Action, vectorPayoff x y ∈ targetSquare := by
  rintro ⟨x, hx, h⟩
  have h₀ : x - 0 ≤ 0 := (h 0 (by simp)).1.2
  have h₁ : 1 - x - x * 1 ≤ 0 := (h 1 (by simp)).2.2
  linarith

def repeatLast (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => y t

theorem repeatLast_causal : Causal repeatLast := by
  intro y z t h
  cases t with
  | zero => rfl
  | succ t => exact h t (Nat.lt_succ_self _)

theorem repeatLast_mem {y : ℕ → ℝ} (hy : ∀ t, y t ∈ Action) :
    ∀ t, repeatLast y t ∈ Action
  | 0 => by simp [repeatLast]
  | t+1 => hy t

/-- The unnormalized coordinates telescope to (-x_T, x_T - sum x_t y_t).
The point formed by subtracting x_T/T from the second coordinate lies
in the square. -/
theorem repeatLast_rate {y : ℕ → ℝ} (hy : ∀ t, y t ∈ Action)
    {T : ℕ} (hT : 0 < T) :
    infDist (average (fun t => vectorPayoff (repeatLast y t) (y t)) T)
      targetSquare ≤ 1 / T := by
  let x := repeatLast y
  have hx := repeatLast_mem hy
  let p := fun n : ℕ => ∑ t ∈ range n, x t * y t
  have hp : p T ∈ Set.Icc (0 : ℝ) T := by
    constructor
    · exact sum_nonneg fun t _ => mul_nonneg (hx t).1 (hy t).1
    · calc
        p T ≤ ∑ _t ∈ range T, (1 : ℝ) := sum_le_sum fun t _ =>
          (mul_le_of_le_one_left (hy t).1 (hx t).2).trans (hy t).2
        _ = T := by simp
  have hs (n : ℕ) : ∑ t ∈ range n, vectorPayoff (x t) (y t) =
      WithLp.toLp 2 (-x n, x n - p n) := by
    induction n with
    | zero => apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [x, repeatLast, p]
    | succ n ih =>
      rw [sum_range_succ, ih]
      have hxs : x (n+1) = y n := rfl
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [p, sum_range_succ, vectorPayoff, hxs] <;> ring
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by positivity
  let q := WithLp.toLp 2 (-(x T / T), -(p T / T))
  have hq : q ∈ targetSquare := by
    have hi (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ T) : -(z / T) ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨neg_le_neg ((div_le_one hT0).mpr hz'), neg_nonpos.mpr (div_nonneg hz hT0.le)⟩
    exact ⟨hi _ (hx T).1 ((hx T).2.trans hT'), hi _ hp.1 hp.2⟩
  apply (infDist_le_dist_of_mem hq).trans
  rw [LeanOCO.Chapter13.average, dist_eq_norm]
  change ‖(T : ℝ)⁻¹ • ∑ t ∈ range T, vectorPayoff (x t) (y t) - q‖ ≤ _
  rw [hs, ← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  simp only [q, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  field_simp
  have hx' : x T ∈ Action := hx T
  nlinarith [hx'.1, hx'.2]

theorem square_approachable : Approachable Action Action vectorPayoff targetSquare := by
  refine ⟨repeatLast, repeatLast_causal, fun y hy => ⟨repeatLast_mem hy, ?_⟩⟩
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => infDist_nonneg)
    ((Filter.eventually_gt_atTop 0).mono fun _ hT => repeatLast_rate hy hT)
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end VectorExample

section Polar

/-- 13.2. Convexity of the original set is unnecessary. -/
theorem polar_convexity (K : Set E) :
    Convex ℝ {y | ∀ x ∈ K, inner ℝ x y ≤ 0} := by
  intro y hy z hz a b ha hb _ x hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hy x hx))
    (mul_nonpos_of_nonneg_of_nonpos hb (hz x hx))

/-- The supplementary closed-cone identity, in LeanRegret's argument order. -/
theorem cone_bipolar [CompleteSpace E] {K : Set E} (hn : K.Nonempty) (hcl : IsClosed K)
    (hc : Convex ℝ K) (hcone : ∀ u ∈ K, ∀ r : ℝ, 0 ≤ r → r • u ∈ K) :
    polarSet (polarSet K) = K := bipolar hn hcl hc hcone

end Polar

section Blackwell

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {X : Set A} {Y : Set B} {U : A → B → E} {S : Set E}

/-- 13.3. Fixing each column forever gives a pointwise response by
compactness (IsGame.necessary). Choose all these responses at once.
The oracle is total and returns a feasible action even off the domain. -/
theorem necessary_oracle (h : IsGame X Y U) (hn : S.Nonempty) (hcl : IsClosed S)
    (ha : Approachable X Y U S) :
    ∃ o : B → A, (∀ y, o y ∈ X) ∧ ∀ y ∈ Y, U (o y) y ∈ S := by
  have hresp := h.necessary hn hcl ha
  have hex (y : B) : ∃ x ∈ X, y ∈ Y → U x y ∈ S := by
    by_cases hy : y ∈ Y
    · obtain ⟨x, hx, hs⟩ := hresp y hy
      exact ⟨x, hx, fun _ => hs⟩
    · exact ⟨h.row.choose, h.row.choose_spec, fun h' => (hy h').elim⟩
  choose o ho hpay using hex
  exact ⟨o, ho, hpay⟩

/-- 13.4. Sion gives one row per direction, uniformly over columns.
Apply the OGD reduction to obtain a causal policy at all horizons. -/
theorem sufficient_rate [CompleteSpace E] (h : IsGame X Y U) (hn : S.Nonempty)
    (hk : IsCompact S) (hc : Convex ℝ S) (hr : Responsive X Y U S)
    {G : ℝ} (hG : 0 < G)
    (hb : ∀ x ∈ X, ∀ y ∈ Y, ∀ s ∈ S, ‖s - U x y‖ ≤ G) :
    ∃ a : (ℕ → B) → ℕ → A, Causal a ∧ ∀ y : ℕ → B, (∀ t, y t ∈ Y) →
      (∀ t, a y t ∈ X) ∧ ∀ T : ℕ, 0 < T →
        infDist (average (fun t => U (a y t) (y t)) T) S ≤ 3 * G / Real.sqrt T :=
  ogd_strategy h hn hk hc (h.separable hk hr) hG hb

/-- No external payoff bound is required for the qualitative conclusion.
Compactness and continuity supply one inside the OGD argument. -/
theorem oracle_sufficient [FiniteDimensional ℝ E] (h : IsGame X Y U)
    (hn : S.Nonempty) (hcl : IsClosed S) (hb : Bornology.IsBounded S) (hc : Convex ℝ S)
    (o : B → A) (ho : ∀ y ∈ Y, o y ∈ X ∧ U (o y) y ∈ S) :
    Approachable X Y U S := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  have hk := (isCompact_iff_isClosed_bounded).mpr ⟨hcl, hb⟩
  exact h.sufficient hn hk hc (h.separable hk (fun y hy => ⟨o y, ho y hy⟩))

end Blackwell

section BanditDescent

/-! The two oracles share the same update rule. In one-point mode the
perturbed point is played. In two-point mode the center is played and
its value is subtracted from the perturbed value before updating. -/

local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)

variable {K : Set E} {x u : E} {δ H D L M : ℝ} {G : ℝ≥0}

/-- The second query's loss is used for the gradient only. -/
def estimator (two : Bool) (δ : ℝ) (f : E → ℝ) (x : E) (v : Dir) : E :=
  if two then centeredEstimate δ f x (f x) v else estimate δ f x v

theorem estimator_formula (δ : ℝ) (f : E → ℝ) (x : E) (v : Dir) :
    estimator true δ f x v = (dimE / δ * (f (query δ x v) - f x)) • (v : E) :=
  centeredEstimate_eq δ f x (f x) v

theorem estimator_bound {f : E → ℝ} (hl : LipschitzWith G f) (hd : 0 < δ)
    (x : E) (v : Dir) : ‖estimator true δ f x v‖ ≤ dimE * G :=
  centeredEstimate_bound hl hd x v

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- 6.6(a). Both protocols use the gradient of the same ball average. -/
theorem estimator_unbiased {f : E → ℝ} (hf : Continuous f) (hd : 0 < δ)
    (two : Bool) (x : E) :
    HasGradientAt (ballSmooth μ δ f)
      (∫ v, estimator two δ f x v ∂uniformSphere μ) x := by
  cases two with
  | false => exact sphere_gradient μ hd hf x
  | true => exact centeredEstimate_unbiased μ hf hd x (f x)

/-- Conditional mean squared deviation is at most n²G², independent of δ. -/
theorem estimator_variance {f : E → ℝ} (hl : LipschitzWith G f) (hd : 0 < δ) (x : E) :
    (∫ v, ‖estimator true δ f x v - ∇ (ballSmooth μ δ f) x‖^2 ∂uniformSphere μ) ≤
      (dimE * G)^2 :=
  centeredEstimate_variance μ hl hd x

/-- The charged point in each protocol. -/
def played (two : Bool) (δ : ℝ) (x : E) (v : Dir) := if two then x else query δ x v

def inverseStep (H L : ℝ) (t : ℕ) := L + H * t

def nextPoint (two : Bool) (proj : E → E) (δ H L : ℝ) (t : ℕ) (f : E → ℝ)
    (x : E) (v : Dir) :=
  proj (x - (inverseStep H L (t+1))⁻¹ • estimator two δ f x v)

/-- Iterated integral over independent fresh directions. At t the current
center is known, but the future centers depend on all subsequent samples. -/
def expectedGap (two : Bool) (proj : E → E) (δ H L : ℝ) (f : ℕ → E → ℝ) (u : E) :
    ℕ → ℕ → E → ℝ
  | _, 0, _ => 0
  | t, k+1, x => ∫ v, f t (played two δ x v) - f t u +
      expectedGap two proj δ H L f u (t+1) k (nextPoint two proj δ H L t (f t) x v)
        ∂uniformSphere μ

variable {proj : E → E} {f : ℕ → E → ℝ}

private theorem continuous_gap (two : Bool) (hp : Continuous proj)
    (hf : ∀ t, Continuous (f t)) (δ H L : ℝ) (u : E) (t k : ℕ) :
    Continuous (expectedGap μ two proj δ H L f u t k) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  induction k generalizing t with
  | zero =>
    rw [show expectedGap μ two proj δ H L f u t 0 = fun _ => 0 by funext; rw [expectedGap]]
    exact continuous_const
  | succ k ih =>
    let r := fun (x : E) (v : Dir) => f t (played two δ x v) - f t u +
      expectedGap μ two proj δ H L f u (t+1) k (nextPoint two proj δ H L t (f t) x v)
    have hc : Continuous (Function.uncurry r) := by
      unfold r Function.uncurry played nextPoint estimator centeredEstimate estimate query
      cases two <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    have hr := continuous_parametric_integral_of_continuous (μ := uniformSphere μ)
      hc isCompact_univ
    simp only [Measure.restrict_univ] at hr
    convert hr using 1
    funext x
    rw [expectedGap]

private theorem integrable_gap (two : Bool) (hp : Continuous proj) (hf : ∀ t, Continuous (f t))
    (δ H L : ℝ) (u : E) (t k : ℕ) (x : E) :
    Integrable (fun v => f t (played two δ x v) - f t u +
      expectedGap μ two proj δ H L f u (t+1) k (nextPoint two proj δ H L t (f t) x v))
        (uniformSphere μ) := by
  have hc := continuous_gap μ two hp hf δ H L u (t+1) k
  apply integrable_direction
  unfold played nextPoint estimator centeredEstimate estimate query
  cases two <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

omit [Nontrivial E] in
/-- Jensen in symmetric pairs. -/
private theorem center_comparison (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hx : x ∈ shrink K δ)
    {F : E → ℝ} (hcv : ConvexOn ℝ K F) (hf : Continuous F) :
    F x ≤ ballSmooth μ δ F x := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) δ
  let g := fun z => F (x+z)
  let gn := fun z => F (x+ -z)
  have hi {w : E → ℝ} (hw : Continuous w) : IntegrableOn w S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hg : Continuous g := by unfold g; fun_prop
  have hgn : Continuous gn := by unfold gn; fun_prop
  have hn : (fun z : E => -z) ⁻¹' S = S := by
    ext z; simp [S, mem_closedBall]
  have he : (∫ z in S, gn z ∂μ) = ∫ z in S, g z ∂μ := by
    have h := (Measure.measurePreserving_neg μ).setIntegral_preimage_emb
      measurableEmbedding_neg g S
    rw [hn] at h
    exact h
  have hh : (∫ _ in S, 2 * F x ∂μ) ≤ ∫ z in S, g z + gn z ∂μ := by
    apply setIntegral_mono_on (hi continuous_const) (hi (hg.add hgn)) measurableSet_closedBall
    intro z hz
    have hm : -z ∈ S := by change z ∈ (fun z : E => -z) ⁻¹' S; rwa [hn]
    have h := hcv.2 (query_mem hc hb hd hd' hx hz) (query_mem hc hb hd hd' hx hm)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ,
      smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul, smul_eq_mul, smul_eq_mul] at h
    change 2 * F x ≤ F (x + z) + F (x + -z)
    linarith
  rw [integral_add (hi hg) (hi hgn), he, setIntegral_const, smul_eq_mul] at hh
  rw [ballSmooth_center, le_div_iff₀ (ball_volume_pos μ hd)]
  unfold S g at hh
  linarith only [hh]

omit [Nontrivial E] in
/-- A comparator shrunk toward zero pays only 2δ under bounded losses. -/
private theorem comparator_comparison (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hu : u ∈ K)
    {F : E → ℝ} (hcv : ConvexOn ℝ K F) (hf : Continuous F) (hunit : ∀ z ∈ K, |F z| ≤ 1) :
    ballSmooth μ δ F ((1-δ) • u) ≤ F u + 2*δ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) δ
  let w := (1-δ) • u
  have hi {g : E → ℝ} (hw : Continuous g) : IntegrableOn g S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hw.continuousOn
  have hg : Continuous (fun z => F (w+z)) := by fun_prop
  have hh : (∫ z in S, F (w+z) ∂μ) ≤ ∫ _ in S, F u + 2*δ ∂μ := by
    apply setIntegral_mono_on (hi hg) (hi continuous_const) measurableSet_closedBall
    intro z hz
    have hv : δ⁻¹ • z ∈ K := by
      apply hb
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hd, inv_mul_le_iff₀ hd, mul_one]
      simpa [S, mem_closedBall] using hz
    have h := hcv.2 hu hv (sub_nonneg.mpr hd') hd.le (by ring)
    rw [smul_inv_smul₀ hd.ne', smul_eq_mul, smul_eq_mul] at h
    exact h.trans (by nlinarith [(abs_le.mp (hunit _ hv)).2, (abs_le.mp (hunit _ hu)).1])
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hh
  rw [ballSmooth_center, div_le_iff₀ (ball_volume_pos μ hd)]
  exact hh

def smoothingCharge (two : Bool) (δ : ℝ) (G : ℝ≥0) :=
  (if two then 0 else (G : ℝ)*δ) + 2*δ

omit [Nontrivial E] in
/-- One-point and two-point comparison with the gradient of the ball
average. The only difference is which of the two losses is charged. -/
private theorem charged_gap (two : Bool) (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hx : x ∈ shrink K δ) (hu : u ∈ K) (hH : 0 ≤ H)
    {F : E → ℝ} (hsc : StrongConvexOn K H F) (hl : LipschitzWith G F) (hunit : ∀ z ∈ K, |F z| ≤ 1)
    (v : Dir) :
    F (played two δ x v) - F u + H/2 * ‖x - (1-δ) • u‖^2 ≤
      inner ℝ (x - (1-δ) • u) (∇ (ballSmooth μ δ F) x) + smoothingCharge two δ G := by
  have hs := ballSmooth_strongOn μ hd hl (shrink_convex hc δ) hsc
    (fun _ ha _ hz => query_mem hc hb hd hd' ha hz)
  have hg := lowerModel_of_strong hs (ballSmooth_smooth μ hd hl).2.2 x hx _ (shrink_mem hu δ)
  unfold LeanOptimization.SupportsAt at hg
  rw [inner_sub_right, norm_sub_rev] at hg
  have hq : F (played two δ x v) - F x ≤ (if two then 0 else (G : ℝ)*δ) := by
    cases two with
    | true =>
      simp [played]
    | false =>
      have h := hl.norm_sub_le (query δ x v) x
      rw [query, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hd.le, Real.norm_eq_abs] at h
      exact (abs_le.mp h).2
  rw [real_inner_comm, inner_sub_right]
  have hcv := hsc.convexOn (fun r => mul_nonneg (div_nonneg hH (by norm_num)) (sq_nonneg r))
  unfold smoothingCharge
  linarith only [hq, hg, center_comparison μ hc hb hd hd' hx hcv hl.continuous,
    comparator_comparison μ hb hd hd' hu hcv hl.continuous hunit]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem projected_change {z w g : E} {a : ℝ} (ha : 0 < a)
    (hd : ‖z-w‖ ≤ ‖x - a⁻¹ • g - w‖) (hg : ‖g‖ ≤ M) :
    a/2 * ‖z-w‖^2 + inner ℝ (x-w) g ≤ a/2 * ‖x-w‖^2 + M^2 / (2*a) := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [show x - a⁻¹ • g - w = x - w - a⁻¹ • g by abel,
      norm_sub_sq_real (x-w) (a⁻¹ • g), norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), real_inner_smul_right] at hs
  have hb := pow_le_pow_left₀ (norm_nonneg _) hg 2
  field_simp at hs ⊢
  linarith only [hs, hb]

private def budget (H L M : ℝ) (t : ℕ) :=
  ∑ j ∈ range t, M^2 / (2 * inverseStep H L (j+1))

private theorem budget_step (H L M : ℝ) (t : ℕ) :
    budget H L M (t+1) = budget H L M t + M^2 / (2 * inverseStep H L (t+1)) :=
  sum_range_succ _ _

/-- One potential argument with reciprocal step L + H(t+1), where for
ordinary convexity H = 0 and for strong convexity L = 0. -/
private theorem gap_bound (two : Bool) (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hu : u ∈ K) (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (ha : ∀ t, 0 < inverseStep H L (t+1))
    (hp : ∀ y, IsProjection (shrink K δ) y (proj y))
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hM : ∀ t, ∀ z ∈ shrink K δ, ∀ v : Dir, ‖estimator two δ (f t) z v‖ ≤ M)
    (t k : ℕ) (hx : x ∈ shrink K δ) :
    expectedGap μ two proj δ H L f u t k x ≤
      inverseStep H L t / 2 * ‖x - (1-δ) • u‖^2 + budget H L M (t+k) -
      budget H L M t + k*(smoothingCharge two δ G) := by
  induction k generalizing t x with
  | zero =>
    rw [expectedGap, Nat.add_zero, add_sub_cancel_right, Nat.cast_zero, zero_mul, add_zero]
    unfold inverseStep
    positivity
  | succ k ih =>
    let w := (1-δ) • u
    let a := inverseStep H L t / 2 * ‖x-w‖^2 + budget H L M (t+(k+1)) -
      budget H L M t + ((k : ℝ)+1)*(smoothingCharge two δ G) +
      inner ℝ (x-w) (∇ (ballSmooth μ δ (f t)) x)
    let ℓ := InnerProductSpace.toDual ℝ E (x-w)
    have hfc := fun t => (hl t).continuous
    have hg : Continuous (estimator two δ (f t) x) := by
      unfold estimator centeredEstimate estimate query
      cases two <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    have hi := integrable_direction (uniformSphere μ) hg
    have hj : Integrable (fun v => ℓ (estimator two δ (f t) x v)) (uniformSphere μ) :=
      integrable_direction _ (ℓ.continuous.comp hg)
    rw [expectedGap]
    refine le_trans (integral_mono
      (integrable_gap μ two (projection_continuous (shrink_convex hc δ) hp) hfc δ H L u t k x)
      ((integrable_const a).sub hj) ?_) ?_
    · intro v
      have hstep : IsProjection (shrink K δ)
          (x - (inverseStep H L (t+1))⁻¹ • estimator two δ (f t) x v)
          (nextPoint two proj δ H L t (f t) x v) := hp _
      have hnext := ih (t+1) hstep.mem
      rw [show t+1+k = t+(k+1) by omega, budget_step H L M t] at hnext
      have hd₁ := projected_change (ha t)
        (hstep.norm_sub_le (shrink_convex hc δ) (shrink_mem hu δ)) (hM t _ hx v)
      have hq := charged_gap μ two hc hb hd hd' hx hu hH (hsc t) (hl t) (hunit t) v
      change _ ≤ a - ℓ (estimator two δ (f t) x v)
      unfold a ℓ w
      rw [InnerProductSpace.toDual_apply_apply]
      have ha' : inverseStep H L (t+1) = inverseStep H L t + H := by
        simp only [inverseStep, Nat.cast_succ]
        ring
      rw [ha'] at hd₁ hnext
      linarith only [hnext, hd₁, hq]
    · simp only [Pi.sub_apply]
      rw [integral_sub (integrable_const a) hj, ℓ.integral_comp_comm hi, integral_const,
        probReal_univ, one_smul, Nat.cast_succ]
      unfold a ℓ
      rw [InnerProductSpace.toDual_apply_apply,
        (estimator_unbiased μ (hfc t) hd two x).gradient, add_sub_cancel_right]

/-- 6.6(b). Take radius 1/T and step size D/(nG√T). All loss queries
are feasible, and the rate includes the additive constant 2. -/
theorem two_query_regret (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) {T : ℕ} (hT : 0 < T)
    (hu : u ∈ K) (hD : ‖u‖ ≤ D) (hD' : 0 < D) (hG : 0 < (G : ℝ))
    (hcv : ∀ t, ConvexOn ℝ K (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1) :
    expectedGap μ true (projector hk hc hb (1/T)) (1/T) 0 (dimE*G*Real.sqrt T/D)
      f u 0 T 0 ≤ dimE*G*D*Real.sqrt T + 2 := by
  let b := dimE * G
  let r := Real.sqrt T
  let L := b*r/D
  have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
  have hb' : 0 < b := mul_pos hn hG
  have hr : 0 < r := by unfold r; positivity
  have hr' : (T : ℝ) = r^2 := (Real.sq_sqrt (by positivity)).symm
  have hL : 0 < L := by unfold L; positivity
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd : 0 < 1/(T : ℝ) := by positivity
  have hd' : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hT'
  have h := gap_bound μ true hc hb hd hd' hu hunit (H := 0) le_rfl hL.le
    (by simp [inverseStep, hL]) (proj := projector hk hc hb (1/T))
    (fun _ => projection_spec _ _ _ _) (fun t => strongConvexOn_zero.mpr (hcv t)) hl
    (M := b) (fun t z _ => estimator_bound (hl t) hd z) 0 T (zero_mem hb _)
  have hx : ‖(0 : E) - (1 - 1/(T : ℝ)) • u‖ ≤ D := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hd')]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hD
  have hcost : (T : ℝ) * smoothingCharge true (1/T) G = 2 := by
    simp only [smoothingCharge, ite_true, zero_add]; field_simp
  have hbudget : budget 0 L b T = (T : ℝ) * (b^2 / (2*L)) := by
    simp [budget, inverseStep]
  rw [hcost, Nat.zero_add, hbudget, show budget 0 L b 0 = 0 by simp [budget],
    sub_zero, show inverseStep 0 L 0 = L by simp [inverseStep]] at h
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (half_pos hL).le
  refine h.trans ((add_le_add_left (add_le_add_left hh _) _).trans_eq ?_)
  change L/2 * D^2 + T*(b^2/(2*L)) + 2 = b*D*r + 2
  unfold L
  rw [hr']
  field_simp
  ring

/-- The fixed-radius one-point estimate before choosing δ. A projection
extension in FixedRadius.lean removes the global Lipschitz assumption. -/
theorem one_query_radius_global (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) {T : ℕ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1) :
    expectedGap μ false (projector hk hc hb δ) δ H 0 f u 0 T 0 ≤
      (G + 2 : ℝ) * T * δ + dimE^2 * (1 + Real.log T) / (2*H*δ^2) := by
  have h := gap_bound μ false hc hb hd hd' hu hunit hH.le (L := 0) le_rfl
    (fun t => by unfold inverseStep; positivity) (proj := projector hk hc hb δ)
    (fun _ => projection_spec _ _ _ _) hsc hl
    (M := dimE / δ) (fun t z hz v => estimate_bound hd (f t) z v
      (hunit t _ (query_feasible hc hb hd hd' hz v))) 0 T (zero_mem hb _)
  let b := dimE / δ
  have hbnd : budget H 0 b T ≤ b^2 / (2*H) * (1 + Real.log T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T)
      (show 0 ≤ b^2 / (2*H) by positivity))
    simp only [budget, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    apply sum_le_sum
    intro t ht
    simp only [inverseStep, zero_add, Nat.cast_succ]
    apply le_of_eq
    field_simp
  rw [Nat.zero_add, show budget H 0 (dimE/δ) 0 = 0 by simp [budget],
    show inverseStep H 0 0 = 0 by simp [inverseStep], zero_div, zero_mul, zero_add, sub_zero] at h
  refine h.trans ((add_le_add_left hbnd _).trans_eq ?_)
  unfold b
  simp only [smoothingCharge, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- 6.5 under the chapter's FKM Lipschitz assumptions. One evaluation per
round, shrinking by the inverse cube root, and step 1/(H(t+1)). -/
theorem one_query_regret (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) {T : ℕ} (hT : 0 < T)
    (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hl : ∀ t, LipschitzWith G (f t))
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1) :
    let r := (T : ℝ)^(1/3 : ℝ)
    expectedGap μ false (projector hk hc hb (1/r)) (1/r) H 0 f u 0 T 0 ≤
      (dimE^2 / (2*H) * (1 + Real.log T) + G + 2) * r^2 := by
  let r := (T : ℝ)^(1/3 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have hr' : 0 < r := by linarith
  have hrT : (T : ℝ) = r^3 := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hd : 0 < 1/r := by positivity
  have hd' : 1/r ≤ 1 := (div_le_one hr').mpr hr
  refine (one_query_radius_global μ hk hc hb (T := T) hd hd' hu hH hsc hl hunit).trans_eq ?_
  conv_lhs => lhs; lhs; rhs; rw [hrT]
  field_simp
  ring

end BanditDescent

/-!
## A bounded-only one-point analysis for Exercise 6.5

Here the estimator is still the ordinary sphere estimator. Its mean
is the gradient of the ball average B. The learner pays the surface
average A instead. The difference A-B is the radius derivative of B
times δ/n. Increase the smoothing radius while contracting the center.
Convexity gives the bound in shell_bound, with the extra term involving
the inner product of the gradient and the center. Moving the comparator
toward zero absorbs that term into the OGD potential. An additional
contraction keeps the cost evaluations in the interior, even for losses
that are discontinuous on the boundary.
-/

section Radial
open Filter
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
local notation "Dir" => sphere (0 : E) 1
local notation "dimE" => (Module.finrank ℝ E : ℝ)
variable {δ : ℝ} {F : E → ℝ} {x : E}

theorem radius_derivative (hd : 0 < δ) (hf : Continuous F) (x : E) :
    HasDerivAt (fun r => ballSmooth μ r F x) (dimE / δ *
      (sphereAverage μ δ F x - ballSmooth μ δ F x)) δ :=
  ballSmooth_radius_deriv μ hd hf x

variable {K : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem rescaled_mem (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hx : x ∈ shrink K (2*δ)) {t : ℝ} (ht : t ≤ δ) :
    (1-t)⁻¹ • x ∈ shrink K δ := by
  obtain ⟨u, hu, rfl⟩ := hx
  let a := (1-2*δ)/((1-t)*(1-δ))
  have ht' : 0 < 1-t := by linarith
  have hδ : 0 < 1-δ := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h := hc hu (hb (mem_closedBall_self zero_le_one)) ha (sub_nonneg.mpr ha') (by ring)
  rw [smul_zero, add_zero] at h
  refine ⟨a • u, h, ?_⟩
  change (1-δ) • (a • u) = (1-t)⁻¹ • ((1-2*δ) • u)
  rw [smul_smul, smul_smul]
  unfold a
  congr 1
  field_simp

omit [Nontrivial E] in
private theorem radial_compare (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hx : x ∈ shrink K (2*δ))
    (hf : Continuous F) (hcv : ConvexOn ℝ K F) (hunit : ∀ y ∈ K, |F y| ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ δ) :
    ballSmooth μ (δ+t*(1-δ)) F x ≤ (1-t)*ballSmooth μ δ F ((1-t)⁻¹ • x) + t := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := closedBall (0 : E) 1
  let w := (1-t)⁻¹ • x
  have hw : w ∈ shrink K δ := rescaled_mem hc hb hd hd' hx ht'
  have h1 : 0 < 1-t := by linarith
  have hr : 0 < δ+t*(1-δ) := by nlinarith
  have hi {g : E → ℝ} (hg : Continuous g) : IntegrableOn g S μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hg.continuousOn
  have hcont (q : E) (r : ℝ) : Continuous (fun z => F (q+r • z)) := by fun_prop
  have hh : (∫ z in S, F (x+(δ+t*(1-δ)) • z) ∂μ) ≤
      ∫ z in S, (1-t)*F (w+δ • z) + t ∂μ := by
    apply setIntegral_mono_on (hi (hcont _ _))
      (hi (((hcont w δ).const_mul _).add continuous_const)) measurableSet_closedBall
    intro z hz
    have hz' : δ • z ∈ closedBall (0 : E) δ := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_le_of_le_one_right hd.le (by simpa [S, mem_closedBall] using hz)
    have h := hcv.2 (query_mem hc hb hd (by linarith) hw hz') (hb hz) h1.le ht.le (by ring)
    rw [smul_add, smul_smul _ δ z, add_assoc, ← add_smul, show (1-t)*δ+t = δ+t*(1-δ) by ring,
        show (1-t) • w = x by exact smul_inv_smul₀ h1.ne' x, smul_eq_mul, smul_eq_mul] at h
    exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right ht.le (abs_le.mp (hunit _ (hb hz))).2))
  rw [integral_add (hi ((hcont w δ).const_mul _)) (hi continuous_const),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hh
  rw [ballSmooth_unitBall μ hr, ballSmooth_unitBall μ hd]
  have hp := ball_volume_pos μ (E := E) (δ := 1) (by norm_num)
  unfold S w at hh
  field_simp
  simp only [one_div] 
  linarith only [hh]

theorem shell_bound (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hx : x ∈ shrink K (2*δ))
    (hf : Continuous F) (hcv : ConvexOn ℝ K F) (hunit : ∀ y ∈ K, |F y| ≤ 1) :
    sphereAverage μ δ F x - ballSmooth μ δ F x ≤
      δ/(dimE*(1-δ)) * (1 - ballSmooth μ δ F x + inner ℝ (∇ (ballSmooth μ δ F) x) x) := by
  let B := ballSmooth μ δ F
  let r := fun t : ℝ => δ+t*(1-δ)
  let a := fun t : ℝ => ballSmooth μ (r t) F x
  let b := fun t : ℝ => (1-t)*B ((1-t)⁻¹ • x)+t
  let g := ∇ B x
  have hr : HasDerivAt r (1-δ) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (1-δ)).const_add δ)
  have ha : HasDerivAt a (dimE/δ * (sphereAverage μ δ F x - B x) * (1-δ)) 0 := by
    have h : HasDerivAt (fun y => ballSmooth μ y F x)
        (dimE/δ*(sphereAverage μ δ F x - B x)) (r 0) := by
      rw [show r 0 = δ by simp [r]]
      exact radius_derivative μ hd hf x
    exact h.comp 0 hr
  have hx' : HasDerivAt (fun t : ℝ => (1-t)⁻¹ • x) x 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_sub 1).inv (by norm_num)).smul_const x)
  have hgrad : HasGradientAt B g ((1-(0:ℝ))⁻¹ • x) := by
    simp only [sub_zero, inv_one, one_smul]
    have h := sphere_gradient μ hd hf x
    unfold g B
    rw [h.gradient]
    exact h
  have hb' : HasDerivAt b (1-B x + inner ℝ g x) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul
      (hgrad.hasFDerivAt.comp_hasDerivAt 0 hx')).add (hasDerivAt_id' (0:ℝ))
    convert h using 1
    · rfl 
    simp only [Function.comp_apply, sub_zero, inv_one, one_smul,
      InnerProductSpace.toDual_apply_apply]
    ring
  have h0 : a 0 = b 0 := by simp [a,b,r,B]
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hb'.sub ha)
  have hle : 0 ≤ 1-B x + inner ℝ g x - dimE/δ * (sphereAverage μ δ F x - B x) * (1-δ) := by
    apply ge_of_tendsto (h.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    simp only [zero_add, Pi.sub_apply, h0, sub_self, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le)
      (sub_nonneg.mpr (radial_compare μ hc hb hd hd' hx hf hcv hunit ht.1 ht.2.le))
  have hn : 0 < dimE := by exact_mod_cast Module.finrank_pos
  have hδ : 0 < 1-δ := by linarith
  unfold g B at hle
  field_simp at hle ⊢
  linarith

variable {H : ℝ} {u : E}

def buffer (δ : ℝ) := 1 - (1+4*δ)⁻¹ * (1-δ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem buffer_mem (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hx : x ∈ shrink K (buffer δ)) :
    x ∈ shrink K (2*δ) := by
  obtain ⟨y,hy,hx⟩ := hx
  change (1 - buffer δ) • y = x at hx
  rw [← hx]
  let a := (1 - buffer δ)/(1-2*δ)
  have h2 : 0 < 1-2*δ := by linarith
  have ha : 0 ≤ a := by
    unfold a buffer
    rw [sub_sub_cancel]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) h2.le
  have ha' : a ≤ 1 := by
    unfold a buffer
    rw [div_le_one h2, sub_sub_cancel, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have h := hc hy (hb (mem_closedBall_self zero_le_one)) ha (sub_nonneg.mpr ha') (by ring)
  rw [smul_zero, add_zero] at h
  refine ⟨a • y, h, ?_⟩
  change (1-2*δ) • (a • y) = _
  rw [smul_smul, show (1-2*δ) * a = 1-buffer δ by unfold a; field_simp]

set_option maxHeartbeats 1200000 in
/-- A bounded loss comparison. To absorb the radial derivative, use the
two strong convexity inequalities at w and (1+4δ)w. No Lipschitz constant
appears in this bound. -/
private theorem bounded_comparison (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hx : x ∈ shrink K (buffer δ))
    (hu : u ∈ K) (hH : 0 < H)
    {G : ℝ≥0} (hl : LipschitzWith G F) (hsc : StrongConvexOn K H F)
    (hunit : ∀ y ∈ K, |F y| ≤ 1) :
    let w := (1-buffer δ) • u
    (sphereAverage μ δ F x - F u) / (1+2*δ) + (H/4)/2 * ‖x-w‖^2 ≤
      inner ℝ (x-w) (∇ (ballSmooth μ δ F) x) + 12*δ := by
  let B := ballSmooth μ δ F
  let g := ∇ B x
  let z := (1-δ) • u
  let w := (1-buffer δ) • u
  let a := (1+4*δ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hw : w = a • z := by unfold w a z buffer; rw [sub_sub_cancel, smul_smul]
  have hzw : z = (1+4*δ) • w := by rw [hw]; exact (smul_inv_smul₀ (by positivity) _).symm
  have h1 : δ ≤ 1 := by linarith
  have hcv := hsc.convexOn (fun r => mul_nonneg (by positivity) (sq_nonneg r))
  have h₀ : (0:E) ∈ K := hb (mem_closedBall_self zero_le_one)
  have hs := ballSmooth_strongOn μ hd hl (shrink_convex hc δ) hsc
    (fun _ ha _ hz => query_mem hc hb hd h1 ha hz)
  have hbconv := hs.convexOn (fun r => mul_nonneg (by positivity) (sq_nonneg r))
  have hx2 := buffer_mem hc hb hd hd' hx
  have hx1 : x ∈ shrink K δ := by simpa using rescaled_mem hc hb hd hd' hx2 hd.le
  have hxK : x ∈ K := by simpa using query_mem hc hb hd h1 hx1 (mem_closedBall_self hd.le)
  have hz : z ∈ shrink K δ := shrink_mem hu _
  have hw' := hbconv.1 hz (zero_mem hb δ) ha (sub_nonneg.mpr ha') (by ring)
  rw [smul_zero, add_zero, ← hw] at hw'
  have hB0 : B 0 ≤ 1 + 2*δ := by
    have h := comparator_comparison μ hb hd h1 h₀ hcv hl.continuous hunit
    rw [smul_zero] at h
    exact h.trans (add_le_add (abs_le.mp (hunit _ h₀)).2 le_rfl)
  have hBz : B z ≤ F u + 2*δ := comparator_comparison μ hb hd h1 hu hcv hl.continuous hunit
  have hBw : B w ≤ F u + 10*δ := by
    have hwc := hbconv.2 hz (zero_mem hb δ) ha (sub_nonneg.mpr ha') (by ring)
    rw [smul_zero, add_zero, ← hw, smul_eq_mul, smul_eq_mul] at hwc
    have ha4 : 1-a ≤ 4*δ := by unfold a; field_simp; nlinarith
    change B w ≤ a * B z + (1-a) * B 0 at hwc
    linarith only [hwc, mul_le_mul_of_nonneg_left hBz ha,
      mul_le_mul_of_nonneg_left hB0 (sub_nonneg.mpr ha'),
      mul_le_mul_of_nonneg_left (abs_le.mp (hunit u hu)).1 (sub_nonneg.mpr ha'), ha4]
  have hBx : -1 ≤ B x := (abs_le.mp (hunit _ hxK)).1.trans
    (center_comparison μ hc hb hd h1 hx1 hcv hl.continuous)
  have hmodel (v : E) (hv : v ∈ shrink K δ) :
      B x + H / 2 * ‖x-v‖^2 ≤ B v + inner ℝ g x - inner ℝ g v := by
    have h := lowerModel_of_strong hs (ballSmooth_smooth μ hd hl).2.2 x hx1 v hv
    unfold LeanOptimization.SupportsAt at h
    rw [inner_sub_right, norm_sub_rev] at h
    unfold g B
    linarith
  have hg : 0 ≤ 2 - B x + inner ℝ g x := by
    have h := hmodel 0 (zero_mem hb _)
    rw [inner_zero_right] at h
    linarith only [h, hB0, hd', mul_nonneg hH.le (sq_nonneg ‖x-(0:E)‖)]
  have hlam : δ/(dimE*(1-δ)) ≤ 2*δ := by
    have hn : 1 ≤ dimE := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
    have hk : 1/2 ≤ dimE*(1-δ) := by nlinarith
    rw [div_le_iff₀ (by linarith : 0 < dimE*(1-δ))]
    nlinarith
  have hshell : sphereAverage μ δ F x - B x ≤ 2*δ*(2 - B x + inner ℝ g x) := by
    refine (shell_bound μ hc hb hd hd' hx2 hl.continuous hcv hunit).trans ?_
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-B x + inner ℝ g x ≤ 2-B x + inner ℝ g x)
      (div_nonneg hd.le (mul_nonneg (by positivity) (by linarith)))).trans
      (mul_le_mul_of_nonneg_right hlam hg)
  have hz' := hmodel z hz
  rw [show inner ℝ g z = (1+4*δ) * inner ℝ g w by rw [hzw, real_inner_smul_right]] at hz'
  change (sphereAverage μ δ F x - F u)/(1+2*δ) + (H/4)/2 * ‖x-w‖^2 ≤ inner ℝ (x-w) g + 12*δ
  rw [real_inner_comm, inner_sub_right, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  have hsq : 0 ≤ H * ‖x-w‖^2 := by positivity
  linarith only [hmodel w hw', hz', hBz, hBw, hshell, hsq, mul_nonneg hH.le (sq_nonneg ‖x-z‖),
    mul_le_mul_of_nonneg_left hBx hd.le, mul_le_mul_of_nonneg_right hd' hsq, sq_nonneg δ]

variable {f : ℕ → E → ℝ} {proj : E → E}
set_option maxHeartbeats 1500000 in
private theorem bounded_recursion (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hu : u ∈ K) (hH : 0 < H)
    (hp : ∀ y, IsProjection (shrink K (buffer δ)) y (proj y))
    (hsc : ∀ t, StrongConvexOn K H (f t)) (hl : ∀ t, ∃ G, LipschitzWith G (f t))
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1)
    (t k : ℕ) (hx : x ∈ shrink K (buffer δ)) :
    expectedGap μ false proj δ (H/4) 0 f u t k x ≤
      (1+2*δ)*(inverseStep (H/4) 0 t / 2 * ‖x - (1-buffer δ) • u‖^2 +
        budget (H/4) 0 (dimE/δ) (t+k) - budget (H/4) 0 (dimE/δ) t + k*(12*δ)) := by
  induction k generalizing t x with
  | zero =>
    rw [expectedGap, Nat.add_zero, add_sub_cancel_right, Nat.cast_zero, zero_mul, add_zero]
    unfold inverseStep
    positivity
  | succ k ih =>
    let w := (1-buffer δ) • u
    let C := 1+2*δ
    have hC : 0 < C := by unfold C; positivity
    let a := inverseStep (H/4) 0 (t+1) / 2 * ‖x-w‖^2 +
      budget (H/4) 0 (dimE/δ) (t+(k+1)) - budget (H/4) 0 (dimE/δ) t + k*(12*δ)
    let ℓ := InnerProductSpace.toDual ℝ E (x-w)
    have hfc := fun j => (hl j).choose_spec.continuous
    have hg : Continuous (estimator false δ (f t) x) := by
      unfold estimator centeredEstimate estimate query
      simp only [Bool.false_eq_true, ite_false]
      fun_prop
    have hi := integrable_direction (uniformSphere μ) hg
    have hj : Integrable (fun v => ℓ (estimator false δ (f t) x v)) (uniformSphere μ) :=
      integrable_direction _ (ℓ.continuous.comp hg)
    have hiq : Integrable (fun v => f t (query δ x v)) (uniformSphere μ) := by
      apply integrable_direction
      unfold query
      fun_prop
    have hin := (integrable_const a).sub hj
    have hif := hiq.sub (integrable_const (f t u))
    rw [expectedGap]
    refine le_trans (integral_mono
      (integrable_gap μ false (projection_continuous (shrink_convex hc _) hp) hfc
        δ (H/4) 0 u t k x) (hif.add (hin.const_mul C)) ?_) ?_
    · intro v
      have hstep : IsProjection (shrink K (buffer δ))
          (x - (inverseStep (H/4) 0 (t+1))⁻¹ • estimator false δ (f t) x v)
          (nextPoint false proj δ (H/4) 0 t (f t) x v) := hp _
      have hnext := ih (t+1) hstep.mem
      rw [show t+1+k = t+(k+1) by omega, budget_step (H/4) 0 (dimE/δ) t] at hnext
      have hx1 : x ∈ shrink K δ := by
        simpa using rescaled_mem hc hb hd hd' (buffer_mem hc hb hd hd' hx) hd.le
      have hM : ‖estimator false δ (f t) x v‖ ≤ dimE / δ :=
        estimate_bound hd (f t) x v (hunit t _
          (query_feasible hc hb hd (by linarith) hx1 v))
      have hd₁ := projected_change (by unfold inverseStep; positivity :
          0 < inverseStep (H/4) 0 (t+1))
        (hstep.norm_sub_le (shrink_convex hc _) (shrink_mem hu _)) hM
      apply add_le_add le_rfl
      refine hnext.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      change _ ≤ a - ℓ (estimator false δ (f t) x v)
      unfold a ℓ w
      rw [InnerProductSpace.toDual_apply_apply]
      linarith only [hd₁]
    · simp only [Pi.add_apply]
      rw [integral_add hif (hin.const_mul C), integral_const_mul]
      simp only [Pi.sub_apply]
      rw [
        integral_sub hiq (integrable_const (f t u)), integral_sub (integrable_const a) hj,
        ℓ.integral_comp_comm hi, integral_const, integral_const, probReal_univ, one_smul, one_smul,
        Nat.cast_succ]
      let m := ∇ (ballSmooth μ δ (f t)) x
      rw [← (estimator_unbiased μ (hfc t) hd false x).gradient]
      have hcomp := bounded_comparison μ hc hb hd hd' hx hu hH (hl t).choose_spec
        (hsc t) (hunit t)
      change (sphereAverage μ δ (f t) x - f t u) / C + H/4/2 * ‖x-w‖^2 ≤
        inner ℝ (x-w) m + 12*δ at hcomp
      rw [← le_sub_iff_add_le, div_le_iff₀ hC] at hcomp
      have hstep : inverseStep (H/4) 0 (t+1) = inverseStep (H/4) 0 t + H/4 := by
        simp only [inverseStep, Nat.cast_succ]
        ring
      unfold ℓ a
      rw [InnerProductSpace.toDual_apply_apply, hstep]
      unfold m w C sphereAverage at *
      linarith only [hcomp]

/-- Play a point strictly inside the feasible set. The projection in this
map is only a continuous extension outside K, where it does not affect play. -/
def interiorPlay (P : E → E) (δ : ℝ) (y : E) := (1-δ) • P y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem interior_feasible (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hp : ∀ y, IsProjection K y (proj y)) (hd : 0 < δ) (hd' : δ ≤ 1/4) (y : E) :
    interiorPlay proj δ y ∈ K :=
  query_ball hc hb hd (by linarith) (shrink_mem (hp y).mem δ) (mem_closedBall_self hd.le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem interior_eq (hp : ∀ y, IsProjection K y (proj y))
    {y : E} (hy : y ∈ K) : interiorPlay proj δ y = (1-δ) • y := by
  have h := (hp y).minimizes y hy
  rw [sub_self, norm_zero] at h
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  rw [interiorPlay, ← he]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem interior_lipschitz (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) (hp : ∀ y, IsProjection K y (proj y))
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hcv : ConvexOn ℝ K F) :
    ∃ G, LipschitzWith G (fun y => F (interiorPlay proj δ y)) := by
  have hsub : shrink K δ ⊆ interior K := fun y hy => mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds y hd) (query_ball hc hb hd (by linarith) hy))
  obtain ⟨G, hG⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact (shrink K δ) from hk.smul _) (hcv.locallyLipschitzOn_interior.mono hsub)
  refine ⟨G, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have hmem (v : E) : interiorPlay proj δ v ∈ shrink K δ := shrink_mem (hp v).mem _
  refine (hG.dist_le_mul _ (hmem y) _ (hmem z)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [dist_eq_norm, interiorPlay, interiorPlay, ← smul_sub, norm_smul, dist_eq_norm,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1-δ)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
    ((hp y).nonexpansive (hp z) hc)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem interior_strong (hc : Convex ℝ K) (hb : closedBall (0 : E) 1 ⊆ K)
    (hp : ∀ y, IsProjection K y (proj y)) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hH : 0 < H) (hsc : StrongConvexOn K H F) :
    StrongConvexOn K (H/4) (fun y => F (interiorPlay proj δ y)) := by
  refine ⟨hc, ?_⟩
  intro y hy z hz a b ha hb' hab
  have h := hsc.2 (interior_feasible hc hb hp hd hd' y) (interior_feasible hc hb hp hd hd' z)
    ha hb' hab
  rw [interior_eq hp hy, interior_eq hp hz, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1-δ)] at h
  dsimp only
  rw [interior_eq hp (hc hy hz ha hb' hab), interior_eq hp hy, interior_eq hp hz,
    smul_add, smul_comm (1-δ) a, smul_comm (1-δ) b]
  refine h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha hb')) _)
  have hq : (1:ℝ)/4 ≤ (1-δ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hq
    (show 0 ≤ H * ‖y-z‖^2 by positivity)]

/-- The actual regret is the regret on the transformed losses plus the
difference in comparator values. Evaluation of the transformed loss needs
exactly one evaluation of the original loss at interiorPlay. -/
def interiorRegret (P Q : E → E) (δ H : ℝ) (f : ℕ → E → ℝ) (u : E) (T : ℕ) :=
  let f' := fun t y => f t (interiorPlay P δ y)
  expectedGap μ false Q δ (H/4/4) 0 f' u 0 T 0 +
    ∑ t ∈ range T, (f' t u - f t u)

set_option maxHeartbeats 1000000 in
/-- 6.5 with only a loss bound. No Lipschitz hypothesis, including at the
boundary. Shrink the original decision by 1-δ before evaluation. The sphere
radius is δ, and the OGD centers use an extra buffer to compensate for the
difference between the surface and volume averages. -/
theorem bounded_one_query_regret (hk : IsCompact K) (hc : Convex ℝ K)
    (hb : closedBall (0 : E) 1 ⊆ K) {T : ℕ} (hT : 0 < T)
    (hu : u ∈ K) (hH : 0 < H)
    (hsc : ∀ t, StrongConvexOn K H (f t))
    (hunit : ∀ t, ∀ z ∈ K, |f t z| ≤ 1) :
    let r := (T : ℝ) ^ (1/3 : ℝ)
    let d := 1/(4*r)
    let P := projection (K := K) ⟨0,hb (mem_closedBall_self zero_le_one)⟩ hk.isClosed hc
    interiorRegret μ P (projector hk hc hb (buffer d)) d H f u T ≤
      (256 * dimE^2 / H * (1 + Real.log T) + 13/2) * r^2 := by
  let r := (T : ℝ) ^ (1/3 : ℝ)
  let d := 1/(4*r)
  let P := projection ⟨0,hb (mem_closedBall_self zero_le_one)⟩ hk.isClosed hc
  have hp : ∀ y, IsProjection K y (P y) := projection_spec _ _ _
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have hr' : 0 < r := by linarith
  have hrT : (T : ℝ) = r^3 := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/4 := by unfold d; field_simp; linarith
  let f' := fun t y => f t (interiorPlay P d y)
  have hcv (t) := (hsc t).convexOn (fun a => mul_nonneg (by positivity) (sq_nonneg a))
  have hsc' (t) : StrongConvexOn K (H/4) (f' t) :=
    interior_strong hc hb hp hd hd' hH (hsc t)
  have hl (t) : ∃ G, LipschitzWith G (f' t) :=
    interior_lipschitz hk hc hb hp hd hd' (hcv t)
  have hunit' (t) : ∀ z ∈ K, |f' t z| ≤ 1 :=
    fun z _ => hunit t _ (interior_feasible hc hb hp hd hd' z)
  have h := bounded_recursion μ hc hb hd hd' hu (by positivity : 0 < H/4)
    (proj := projector hk hc hb (buffer d)) (projection_spec _ _ _)
    hsc' hl hunit' 0 T (zero_mem hb _)
  have he : (∑ t ∈ range T, (f' t u - f t u)) ≤ T*(2*d) := by
    calc
      _ ≤ ∑ _ ∈ range T, 2*d := by
        apply sum_le_sum
        intro t _
        have hf0 := hb (mem_closedBall_self zero_le_one)
        have hbnd := (hcv t).2 hu hf0 (by linarith : 0 ≤ 1-d) hd.le (by ring)
        rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul] at hbnd
        unfold f'
        rw [interior_eq hp hu]
        nlinarith only [hbnd, hd, (abs_le.mp (hunit t _ hf0)).2, (abs_le.mp (hunit t _ hu)).1]
      _ = _ := by simp
  let b := dimE/d
  have hbnd : budget (H/4/4) 0 b T ≤ b^2 / (2*(H/4/4)) * (1 + Real.log T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T)
      (show 0 ≤ b^2 / (2*(H/4/4)) by positivity))
    simp only [budget, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    apply sum_le_sum
    intro t ht
    simp only [inverseStep, zero_add, Nat.cast_succ]
    apply le_of_eq
    field_simp
  rw [Nat.zero_add, show budget (H/4/4) 0 (dimE/d) 0 = 0 by simp [budget],
    show inverseStep (H/4/4) 0 0 = 0 by simp [inverseStep], zero_div, zero_mul, zero_add,
    sub_zero] at h
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hC : 1 + 2*d ≤ 2 := by linarith
  refine (add_le_add h he).trans
    ((add_le_add_left (mul_le_mul hC (add_le_add_left hbnd _) ?_ (by norm_num)) _).trans_eq ?_)
  · unfold budget inverseStep
    positivity
  · unfold b d
    conv_lhs =>
      arg 1; arg 2; arg 2; arg 1; rw [hrT]
    conv_lhs => arg 2; arg 1; rw [hrT]
    change _ = (256 * dimE^2 / H * (1 + Real.log T) + 13/2) * r^2
    field_simp
    ring

end Radial

end
end OCOSolutions.Geometry
