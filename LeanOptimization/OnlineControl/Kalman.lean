module

public import LeanOptimization.OnlineControl.Quadratic

/-!
# Online linear estimation by innovations

For Theorem 10.3 of Hazan and Singh's *Introduction to Online Control*,
think of H as the real Hilbert space of square-integrable random variables.
A random vector is represented by the linear map sending a direction to its
scalar projection. A, C and the gain in this file are therefore the transposes
of the matrices in the state-space equation. Including constants in the
initial information space allows affine controls and a nonzero prior mean.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Kalman

open Quadratic

variable {H U X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- The predictor is formed from the information available before this round
and its error is orthogonal to every statistic in that linear space. -/
def Projects (I : Submodule ℝ H) (x m : X →ₗ[ℝ] H) : Prop :=
  ∀ a, m a ∈ I ∧ ∀ z ∈ I, inner ℝ (x a - m a) z = 0

variable {I : Submodule ℝ H} {x m : X →ₗ[ℝ] H} {y : U →ₗ[ℝ] H}

/-- Optimality holds in every direction and hence for total squared error. -/
theorem Projects.optimal (h : Projects I x m) (a : X) {z : H} (hz : z ∈ I) :
    ‖x a - m a‖ ^ 2 ≤ ‖x a - z‖ ^ 2 := by
  rw [show x a - z = x a - m a - (z - m a) by abel, norm_sub_sq_real (x a - m a),
    (h a).2 _ (I.sub_mem hz (h a).1), mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Orthogonality of the fresh sensor noise to the state and the past.
Injectivity means that the sensor noise covariance is positive definite. -/
structure Sensor (I : Submodule ℝ H) (x : X →ₗ[ℝ] H) (v : U →ₗ[ℝ] H) : Prop where
  past : ∀ u z, z ∈ I → inner ℝ (v u) z = 0
  state : ∀ u a, inner ℝ (v u) (x a) = 0
  full : Function.Injective v

variable {C : U →ₗ[ℝ] X} {v : U →ₗ[ℝ] H}

/-- Observation prediction from the state estimate (Exercise on predicting
the observation). The sensor disturbance is orthogonal to the history. -/
theorem observation_projection (h : Projects I x m) (hs : Sensor I x v)
    (obs : ∀ u, y u = x (C u) + v u) :
    Projects I y (m.comp C) := by
  intro u
  refine ⟨(h _).1, fun z hz => ?_⟩
  change inner ℝ (y u - m (C u)) z = 0
  rw [obs, inner_sub_left, inner_add_left, hs.past _ _ hz, add_zero,
    ← inner_sub_left, (h _).2 _ hz]

/-- The innovation contains a fresh noise component in every direction. -/
theorem innovation_injective (h : Projects I x m) (hs : Sensor I x v)
    (obs : ∀ u, y u = x (C u) + v u) :
    Function.Injective (y - m.comp C) := by
  intro a b eq
  let u := a - b
  have hu : (y - m.comp C) u = 0 := by rw [show u = a - b from rfl, map_sub, eq, sub_self]
  change y u - m (C u) = 0 at hu
  have hzero : inner ℝ (v u) (v u) = 0 := by
    have aux := congrArg (fun z => inner ℝ (v u) z) hu
    rw [obs, inner_sub_right, inner_add_right, hs.state, hs.past u _ (h _).1,
      inner_zero_right, zero_add, sub_zero] at aux
    exact aux
  exact sub_eq_zero.mp (hs.full ((inner_self_eq_zero.mp hzero).trans (map_zero v).symm))

/-- The gain solves the innovation normal equations and depends only on
second moments. It is linear in the desired output direction. -/
theorem innovation_gain [FiniteDimensional ℝ U] (Z : U →ₗ[ℝ] H)
    (inj : Function.Injective Z) (target : X →ₗ[ℝ] H) :
    ∃ L : X →ₗ[ℝ] U, ∀ a u, inner ℝ (target a - Z (L a)) (Z u) = 0 := by
  let e := LinearEquiv.ofBijective (gram Z) (gram_pd_iff.mpr inj).bijective
  let L := e.symm.toLinearMap.comp (Z.dualMap.comp ((innerₗ H).comp target))
  refine ⟨L, fun a u => ?_⟩
  have eq : gram Z (L a) = Z.dualMap (innerₗ H (target a)) := e.apply_symm_apply _
  rw [inner_sub_left, sub_eq_zero]
  exact (DFunLike.congr_fun eq u).symm

/-- One Kalman prediction step. The known forcing b may depend on the
current observation. The process disturbance is orthogonal to the enlarged
information space. The old observation history may be singular. -/
theorem next_estimate [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X)
    (x' b w : X →ₗ[ℝ] H) (h : Projects I x m) (hs : Sensor I x v)
    (obs : ∀ u, y u = x (C u) + v u)
    (dyn : ∀ a, x' a = x (A a) + b a + w a)
    (known : ∀ a, b a ∈ I ⊔ LinearMap.range y)
    (fresh : ∀ a z, z ∈ I ⊔ LinearMap.range y → inner ℝ (w a) z = 0) :
    ∃ L : X →ₗ[ℝ] U, Projects (I ⊔ LinearMap.range y) x'
      (m.comp A + b + (y - m.comp C).comp L) := by
  let Z := y - m.comp C
  have past (u : U) (s : H) (hs' : s ∈ I) : inner ℝ (Z u) s = 0 := by
    exact (observation_projection h hs obs u).2 s hs'
  obtain ⟨L, normal⟩ := innovation_gain Z (innovation_injective h hs obs) ((x - m).comp A)
  refine ⟨L, fun a => ⟨?_, ?_⟩⟩
  · let J := I ⊔ LinearMap.range y
    exact J.add_mem (J.add_mem (Submodule.mem_sup_left (h _).1) (known a))
      (J.sub_mem (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨L a, rfl⟩))
        (Submodule.mem_sup_left (h _).1))
  · intro z hz
    change inner ℝ (x' a - (m (A a) + b a + Z (L a))) z = 0
    have resid : x' a - (m (A a) + b a + Z (L a)) =
        x (A a) - m (A a) - Z (L a) + w a := by rw [dyn]; abel
    rw [resid, inner_add_left, fresh a z hz, add_zero]
    have ortho (s : H) (hs' : s ∈ I) :
        inner ℝ (x (A a) - m (A a) - Z (L a)) s = 0 := by
      rw [inner_sub_left, (h _).2 _ hs', past _ _ hs', sub_zero]
    obtain ⟨s, hsi, r, hr, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hr
    have eq : s + y u = (s + m (C u)) + Z u := by
      change s + y u = (s + m (C u)) + (y u - m (C u))
      abel
    rw [eq, inner_add_right, ortho _ (I.add_mem hsi (h _).1), zero_add]
    exact normal a u

/-- Kalman filtering for every horizon (Theorem 10.3). New observations
extend the information space by their linear span. Given the initial
projection, a sequence of linear innovation gains simultaneously achieves
minimum squared prediction error in all directions and at all times. -/
theorem kalman_filter [FiniteDimensional ℝ U] (A : X →ₗ[ℝ] X) (C : U →ₗ[ℝ] X)
    (I : ℕ → Submodule ℝ H) (x b w : ℕ → X →ₗ[ℝ] H) (y v : ℕ → U →ₗ[ℝ] H) (m₀ : X →ₗ[ℝ] H)
    (init : Projects (I 0) (x 0) m₀)
    (history : ∀ n, I (n+1) = I n ⊔ LinearMap.range (y n))
    (hs : ∀ n, Sensor (I n) (x n) (v n))
    (obs : ∀ n u, y n u = x n (C u) + v n u)
    (dyn : ∀ n a, x (n+1) a = x n (A a) + b n a + w n a)
    (known : ∀ n a, b n a ∈ I (n+1))
    (fresh : ∀ n a z, z ∈ I (n+1) → inner ℝ (w n a) z = 0) :
    ∃ (m : ℕ → X →ₗ[ℝ] H) (L : ℕ → X →ₗ[ℝ] U), m 0 = m₀ ∧ ∀ n,
      m (n+1) = (m n).comp A + b n + (y n - (m n).comp C).comp (L n) ∧
      Projects (I n) (x n) (m n) ∧
      ∀ a z, z ∈ I n → ‖x n a - m n a‖^2 ≤ ‖x n a - z‖^2 := by
  let P (n : ℕ) := {m : X →ₗ[ℝ] H // Projects (I n) (x n) m}
  have step (n : ℕ) (p : P n) :
      ∃ L : X →ₗ[ℝ] U, Projects (I (n+1)) (x (n+1))
         (p.val.comp A + b n + (y n - p.val.comp C).comp L) := by
    rw [history n]
    have hknown := known n
    have hfresh := fresh n
    rw [history n] at hknown hfresh
    exact next_estimate A (x (n+1)) (b n) (w n) p.property (hs n) (obs n) (dyn n) hknown hfresh
  let update (n : ℕ) (p : P n) : P (n+1) :=
    ⟨p.val.comp A + b n + (y n - p.val.comp C).comp (step n p).choose, (step n p).choose_spec⟩
  let seq : ∀ n, P n := Nat.rec (motive := P) ⟨m₀, init⟩ update
  exact ⟨fun n => (seq n).val, fun n => (step n (seq n)).choose, rfl, fun n =>
    ⟨rfl, (seq n).property, fun a _ hz => (seq n).property.optimal a hz⟩⟩

end LeanOptimization.OnlineControl.Kalman

