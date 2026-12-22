module

public import LeanControl.Kalman
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration

/-!
# From independent disturbances to the Kalman predictor

Theorem 10.3 of *Introduction to Online Control*. The information space
contains a constant and all past measurements. Affine feedback is exactly
membership in this space, including the latest measurement at the time of
the action. Pairwise independence across times and between the two noise
sequences is enough. The argument also derives the gain and covariance
equations from the prediction error, with matrices acting on directions.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Kalman

open MeasureTheory ProbabilityTheory Quadratic

noncomputable section

variable {H X U D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup D] [Module ℝ D]

/-- The scalar affine functions of the observations strictly before time t. -/
def history (one : H) (y : ℕ → U →ₗ[ℝ] H) : ℕ → Submodule ℝ H
  | 0 => Submodule.span ℝ {one}
  | n+1 => history one y n ⊔ LinearMap.range (y n)

/-- Linear combinations of the observed inputs and outputs, with no intercept. -/
def records (u : ℕ → D →ₗ[ℝ] H) (y : ℕ → U →ₗ[ℝ] H) : ℕ → Submodule ℝ H
  | 0 => ⊥
  | n+1 => (records u y n ⊔ LinearMap.range (y n)) ⊔ LinearMap.range (u n)

variable {one : H} {x w : ℕ → X →ₗ[ℝ] H} {y v : ℕ → U →ₗ[ℝ] H}
  {u : ℕ → D →ₗ[ℝ] H}

/-- Each past control was affine in the measurements then available. -/
theorem records_le_history (policy : ∀ n d, u n d ∈ history one y (n+1)) (t : ℕ) :
    records u y t ≤ history one y t := by
  induction t with
  | zero => rw [records]; exact bot_le
  | succ t ih =>
    rw [records]
    refine sup_le ?_ ?_
    · rw [history]
      exact sup_le_sup ih le_rfl
    · rintro _ ⟨d, rfl⟩
      exact policy t d

/-- A fresh scalar disturbance is orthogonal to both the past and the
state. This follows by unrolling the dynamics only as far as needed. -/
private theorem past_noise (A : X →ₗ[ℝ] X) (B : X →ₗ[ℝ] D) (C : U →ₗ[ℝ] X)
    (init : x 0 = 0)
    (obs : ∀ n b, y n b = x n (C b) + v n b)
    (dyn : ∀ n a, x (n+1) a = x n (A a) + u n (B a) + w n a)
    (policy : ∀ n d, u n d ∈ history one y (n+1))
    (z : H) (h0 : inner ℝ z one = 0) (t : ℕ)
    (hw : ∀ n < t, ∀ a, inner ℝ z (w n a) = 0)
    (hv : ∀ n < t, ∀ b, inner ℝ z (v n b) = 0) :
    (∀ r ∈ history one y t, inner ℝ z r = 0) ∧ ∀ a, inner ℝ z (x t a) = 0 := by
  induction t with
  | zero =>
    constructor
    · intro r hr
      rw [history, Submodule.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      rw [real_inner_smul_right, h0, mul_zero]
    · intro a
      rw [init, LinearMap.zero_apply, inner_zero_right]
  | succ t ih =>
    obtain ⟨past, state⟩ := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))
      (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    have extended (r : H) (hr : r ∈ history one y (t+1)) : inner ℝ z r = 0 := by
      rw [history] at hr
      obtain ⟨s, hs, q, hq, rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hq
      rw [obs, inner_add_right, past s hs, inner_add_right, state, hv t (Nat.lt_succ_self t),
        zero_add, zero_add]
    refine ⟨extended, fun a => ?_⟩
    rw [dyn, inner_add_right, inner_add_right, state, extended _ (policy t (B a)),
      hw t (Nat.lt_succ_self t), zero_add, zero_add]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A centered disturbance has zero cross moment with an independent scalar. -/
private theorem independent_inner {z r : Lp ℝ 2 P} (hz : ∫ ω, z ω ∂P = 0)
    (h : IndepFun (fun ω => z ω) (fun ω => r ω) P) : inner ℝ z r = 0 := by
  rw [L2.inner_def]
  simp_rw [Real.inner_apply]
  exact (h.integral_fun_mul_eq_mul_integral (Lp.aestronglyMeasurable z)
    (Lp.aestronglyMeasurable r)).trans (by rw [hz, zero_mul])

private theorem intercept [IsProbabilityMeasure P] {z c : Lp ℝ 2 P}
    (hz : ∫ ω, z ω ∂P = 0) (hc : (fun ω => c ω) =ᵐ[P] fun _ => (1 : ℝ)) :
    inner ℝ z c = 0 :=
  independent_inner hz ((indepFun_const_right (μ := P) (fun ω => z ω) (1 : ℝ)).congr
    Filter.EventuallyEq.rfl hc.symm)

/-- The innovation normal equation and the Riccati recursion on the
error forms. Since the innovation Gram map is bijective, these equations
determine the next gain and error covariance from second moments alone. -/
def Moments (A : X →ₗ[ℝ] X) (C : U →ₗ[ℝ] X) (L : X →ₗ[ℝ] U)
    (E E' W : Form X) (V : Form U) : Prop :=
  (∀ a b, V (L a) b + E (C (L a)) (C b) = E (A a) (C b)) ∧
  ∀ a d, E' a d = E (A a) (A d) + W a d - E (A a) (C (L d))

private theorem moments_step [FiniteDimensional ℝ U] {I : Submodule ℝ H}
    {s m s' m' b w₀ : X →ₗ[ℝ] H} {y₀ v₀ : U →ₗ[ℝ] H}
    (A : X →ₗ[ℝ] X) (C : U →ₗ[ℝ] X) (L : X →ₗ[ℝ] U)
    (old : Projects I s m) (hs : Sensor I s v₀)
    (hw : ∀ a z, z ∈ I → inner ℝ (w₀ a) z = 0)
    (hx : ∀ a d, inner ℝ (w₀ a) (s d) = 0)
    (hv : ∀ a d, inner ℝ (w₀ a) (v₀ d) = 0)
    (obs : ∀ d, y₀ d = s (C d) + v₀ d)
    (dyn : ∀ a, s' a = s (A a) + b a + w₀ a)
    (update : m' = m.comp A + b + (y₀ - m.comp C).comp L)
    (proj : Projects (I ⊔ LinearMap.range y₀) s' m') :
    Function.Bijective (gram (y₀ - m.comp C)) ∧
    Moments A C L (gram (s - m)) (gram (s' - m')) (gram w₀) (gram v₀) := by
  refine ⟨(gram_pd_iff.mpr (innovation_injective old hs obs)).bijective, ?_⟩
  let e := s - m
  let e' := s' - m'
  let Z := y₀ - m.comp C
  have zin (d : U) : Z d ∈ I ⊔ LinearMap.range y₀ :=
    (I ⊔ LinearMap.range y₀ : Submodule ℝ H).sub_mem
      (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨d, rfl⟩))
      (Submodule.mem_sup_left (old _).1)
  have normal (a : X) (d : U) : inner ℝ (e' a) (Z d) = 0 := (proj a).2 _ (zin d)
  have err (a : X) : e' a = e (A a) + w₀ a - Z (L a) := by
    change s' a - m' a = s (A a) - m (A a) + w₀ a - Z (L a)
    rw [dyn, update]
    change s (A a) + b a + w₀ a - (m (A a) + b a + Z (L a)) = _
    abel
  have meas (d : U) : Z d = e (C d) + v₀ d := by
    change y₀ d - m (C d) = s (C d) - m (C d) + v₀ d
    rw [obs]
    abel
  have we (a d : X) : inner ℝ (w₀ a) (e d) = 0 := by
    change inner ℝ (w₀ a) (s d - m d) = 0
    rw [inner_sub_right, hx, hw _ _ (old _).1, sub_zero]
  have ve (b : U) (d : X) : inner ℝ (v₀ b) (e d) = 0 := by
    change inner ℝ (v₀ b) (s d - m d) = 0
    rw [inner_sub_right, hs.state, hs.past _ _ (old _).1, sub_zero]
  have cross (a : X) (d : U) :
      inner ℝ (e (A a) + w₀ a) (Z d) = inner ℝ (e (A a)) (e (C d)) := by
    rw [meas, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (v₀ d),
      ve, we, hv, add_zero, add_zero, add_zero]
  constructor
  · intro a d
    change inner ℝ (v₀ (L a)) (v₀ d) + inner ℝ (e (C (L a))) (e (C d)) =
      inner ℝ (e (A a)) (e (C d))
    have eq := normal a d
    rw [err, inner_sub_left, cross, sub_eq_zero] at eq
    rw [eq, meas, meas, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (v₀ d) (e (C (L a))), ve, ve, add_zero, zero_add, add_comm]
  · intro a d
    change inner ℝ (e' a) (e' d) = inner ℝ (e (A a)) (e (A d)) +
      inner ℝ (w₀ a) (w₀ d) - inner ℝ (e (A a)) (e (C (L d)))
    rw [real_inner_comm (e' d) (e' a), err a, inner_sub_right, normal, sub_zero,
      err d, inner_sub_left, real_inner_comm (e (A a) + w₀ a) (Z (L d)), cross,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (w₀ a) (e (A d)), we, we, add_zero, zero_add,
      real_inner_comm (e (A a)) (e (A d)), real_inner_comm (w₀ a) (w₀ d)]

/-- Theorem 10.3, including the moment recursions. A scalar projection
of a random vector lives in L². The policies may use a constant, while
the predictor itself is linear in the joint input-output record. -/
theorem independent_filter [IsProbabilityMeasure P] [FiniteDimensional ℝ U]
    (A : X →ₗ[ℝ] X) (B : X →ₗ[ℝ] D) (C : U →ₗ[ℝ] X)
    (x w : ℕ → X →ₗ[ℝ] Lp ℝ 2 P) (y v : ℕ → U →ₗ[ℝ] Lp ℝ 2 P)
    (u : ℕ → D →ₗ[ℝ] Lp ℝ 2 P) (c : Lp ℝ 2 P)
    (hc : (fun ω => c ω) =ᵐ[P] fun _ => (1 : ℝ))
    (init : x 0 = 0)
    (obs : ∀ n b, y n b = x n (C b) + v n b)
    (dyn : ∀ n a, x (n+1) a = x n (A a) + u n (B a) + w n a)
    (policy : ∀ n d, u n d ∈ history c y (n+1))
    (mw : ∀ n a, ∫ ω, w n a ω ∂P = 0) (mv : ∀ n b, ∫ ω, v n b ω ∂P = 0)
    (ww : ∀ t n, n < t → ∀ a d, IndepFun (fun ω => w t a ω) (fun ω => w n d ω) P)
    (wv : ∀ t n a b, IndepFun (fun ω => w t a ω) (fun ω => v n b ω) P)
    (vv : ∀ t n, n < t → ∀ a d, IndepFun (fun ω => v t a ω) (fun ω => v n d ω) P)
    (pd : ∀ n, PD (gram (v n))) :
    ∃ (m : ℕ → X →ₗ[ℝ] Lp ℝ 2 P) (L : ℕ → X →ₗ[ℝ] U), m 0 = 0 ∧ ∀ n,
      m (n+1) = (m n).comp A + (u n).comp B + (y n - (m n).comp C).comp (L n) ∧
      (∀ a, m n a ∈ records u y n) ∧
      (∀ a z, z ∈ records u y n → ‖x n a - m n a‖^2 ≤ ‖x n a - z‖^2) ∧
      Function.Bijective (gram (y n - (m n).comp C)) ∧
      Moments A C (L n) (gram (x n - m n)) (gram (x (n+1) - m (n+1)))
        (gram (w n)) (gram (v n)) := by
  have hs (n : ℕ) : Sensor (history c y n) (x n) (v n) := by
    have h (a : U) := past_noise A B C init obs dyn policy (v n a) (intercept (mv n a) hc) n
      (fun j _ d => independent_inner (mv n a) (wv j n d a).symm)
      (fun j hj d => independent_inner (mv n a) (vv n j hj a d))
    exact ⟨fun a => (h a).1, fun a => (h a).2, gram_pd_iff.mp (pd n)⟩
  have hw (n : ℕ) (a : X) := past_noise A B C init obs dyn policy (w n a) (intercept (mw n a) hc) n
    (fun j hj d => independent_inner (mw n a) (ww n j hj a d))
    (fun j _ b => independent_inner (mw n a) (wv n j a b))
  have cross (n : ℕ) (a : X) (b : U) : inner ℝ (w n a) (v n b) = 0 :=
    independent_inner (mw n a) (wv n n a b)
  have fresh (n : ℕ) (a : X) (z : Lp ℝ 2 P) (hz : z ∈ history c y (n+1)) :
      inner ℝ (w n a) z = 0 := by
    rw [history] at hz
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨d, rfl⟩ := LinearMap.mem_range.mp hq
    rw [obs, inner_add_right, (hw n a).1 _ hp, inner_add_right, (hw n a).2, cross,
      zero_add, zero_add]
  have start : Projects (history c y 0) (x 0) 0 := by
    intro a
    rw [init, LinearMap.zero_apply]
    exact ⟨Submodule.zero_mem _, fun z _ => by rw [sub_zero, inner_zero_left]⟩
  obtain ⟨m, L, m0, good⟩ := kalman_filter A C (history c y) x (fun i => (u i).comp B) w y v
    0 start (fun _ => rfl) hs obs dyn (fun n a => policy n (B a)) fresh
  have linear (n : ℕ) (a : X) : m n a ∈ records u y n := by
    induction n generalizing a with
    | zero =>
      rw [m0, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | succ n ih =>
      let J := (records u y n ⊔ LinearMap.range (y n)) ⊔ LinearMap.range (u n)
      have prev (d : X) : m n d ∈ J :=
        Submodule.mem_sup_left (Submodule.mem_sup_left (ih d))
      have input : u n (B a) ∈ J :=
        Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨B a, rfl⟩)
      have out : y n (L n a) ∈ J :=
        Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨L n a, rfl⟩))
      rw [(good n).1]
      exact J.add_mem (J.add_mem (prev (A a)) input) (J.sub_mem out (prev (C (L n a))))
  refine ⟨m, L, m0, fun n => ⟨(good n).1, linear n,
    fun a z hz => (good n).2.2 a z (records_le_history policy n hz), ?_⟩⟩
  exact moments_step (b := (u n).comp B) (w₀ := w n) A C (L n) (good n).2.1 (hs n)
    (fun a => (hw n a).1) (fun a => (hw n a).2) (cross n) (obs n) (dyn n)
    (good n).1 (good (n+1)).2.1

/-- The normal equations determine the gain uniquely. No nonsingularity
of the state covariance or the past measurement history is needed. -/
theorem Moments.gain_unique {A : X →ₗ[ℝ] X} {C : U →ₗ[ℝ] X}
    {L J : X →ₗ[ℝ] U} {e : X →ₗ[ℝ] H} {E' W : Form X} {V : Form U}
    (h : Moments A C L (gram e) E' W V) (pd : PD V)
    (other : ∀ a b, V (J a) b + gram e (C (J a)) (C b) = gram e (A a) (C b)) :
    L = J := by
  apply LinearMap.ext
  intro a
  by_contra ne
  let z := L a - J a
  have hp : 0 < V z z := pd.2 _ (sub_ne_zero.mpr ne)
  have hn : 0 ≤ gram e (C z) (C z) := by
    change 0 ≤ inner ℝ (e (C z)) (e (C z))
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have sub (u v t : U) :
      V (u - v) t + gram e (C (u - v)) (C t) =
        (V u t + gram e (C u) (C t)) - (V v t + gram e (C v) (C t)) := by
    rw [map_sub V, LinearMap.sub_apply, map_sub C, map_sub (gram e), LinearMap.sub_apply]
    ring
  have eq : V z z + gram e (C z) (C z) = 0 := by
    rw [sub (L a) (J a) z, h.1 a z, other a z, sub_self]
  exact (add_pos_of_pos_of_nonneg hp hn).ne' eq

private theorem expected_square_sum {ι : Type*} [Fintype ι] (p q : ι → Lp ℝ 2 P) :
    (∫ ω, ∑ i, (p i ω - q i ω)^2 ∂P) = ∑ i, ‖p i - q i‖^2 := by
  have eq (i : ι) :
      (fun ω => inner ℝ ((p i - q i) ω) ((p i - q i) ω)) =ᵐ[P]
      (fun ω => (p i ω - q i ω)^2) := by
    filter_upwards [Lp.coeFn_sub (p i) (q i)] with ω he
    rw [Real.inner_apply, he, Pi.sub_apply, sq]
  rw [integral_finsetSum _ (fun i _ =>
    (L2.integrable_inner (𝕜 := ℝ) (p i - q i) (p i - q i)).congr (eq i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (eq i).symm

/-- Sum the direction-wise comparison over the coordinate directions.
Every component of a linear estimator is in the span of the records. -/
theorem expected_error {ι : Type*} [Fintype ι]
    {I : Submodule ℝ (Lp ℝ 2 P)} {s m : X →ₗ[ℝ] Lp ℝ 2 P}
    (best : ∀ a z, z ∈ I → ‖s a - m a‖^2 ≤ ‖s a - z‖^2)
    (coord : ι → X) (z : ι → Lp ℝ 2 P) (hz : ∀ i, z i ∈ I) :
    (∫ ω, ∑ i, (s (coord i) ω - m (coord i) ω)^2 ∂P) ≤
    ∫ ω, ∑ i, (s (coord i) ω - z i ω)^2 ∂P := by
  rw [expected_square_sum (fun i => s (coord i)) (fun i => m (coord i)),
    expected_square_sum (fun i => s (coord i)) z]
  exact Finset.sum_le_sum fun i _ => best (coord i) _ (hz i)

end
end LeanOptimization.OnlineControl.Kalman
