module

public import LeanControl.VectorPrediction
public import LeanControl.Kalman
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import LeanOptimization.SecondOrder.OnlineRun

/-! Exercises 9.2–9.5 and 10.2. Hilbert-space mean prediction and online square loss. -/
@[expose] public section
namespace ControlSolutions.Filters

open Finset Matrix LeanOptimization LeanOptimization.OnlineControl
open scoped RealInnerProductSpace

/-- 9.2. Work in L². The subspace I is the space of constants.
Vectors are represented by scalar projections, so A acts on directions.
The fixed inputs are absorbed in b. No independence of the noises is used. -/
theorem open_loop_mean {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup X] [Module ℝ X] (I : Submodule ℝ H)
    (A : X →ₗ[ℝ] X) (x m b w v : ℕ → X →ₗ[ℝ] H)
    (start : x 0 = m 0) (fixed : ∀ a, m 0 a ∈ I) (known : ∀ n a, b n a ∈ I)
    (dyn : ∀ n a, x (n+1) a = x n (A a) + b n a + w n a)
    (run : ∀ n a, m (n+1) a = m n (A a) + b n a)
    (process : ∀ n a z, z ∈ I → ⟪w n a, z⟫ = 0)
    (sensor : ∀ n a z, z ∈ I → ⟪v n a, z⟫ = 0)
    (t : ℕ) (a : X) (z : H) (hz : z ∈ I) :
    ‖x t a + v t a - m t a‖ ^ 2 ≤ ‖x t a + v t a - z‖ ^ 2 := by
  have proj (n : ℕ) : Kalman.Projects I (x n) (m n) := by
    induction n with
    | zero => exact fun d => ⟨fixed d, fun _ _ => by rw [start, sub_self, inner_zero_left]⟩
    | succ n ih =>
      intro d
      rw [run, dyn]
      refine ⟨I.add_mem (ih _).1 (known _ _), fun y hy => ?_⟩
      rw [inner_sub_left, inner_add_left, inner_add_left, inner_add_left, process n d y hy]
      have h := (ih (A d)).2 y hy
      rw [inner_sub_left] at h
      linarith
  have out : Kalman.Projects I (x t + v t) (m t) := by
    intro d
    refine ⟨(proj t d).1, fun y hy => ?_⟩
    simp only [LinearMap.add_apply, inner_sub_left, inner_add_left, sensor t d y hy, add_zero]
    simpa only [inner_sub_left] using (proj t d).2 y hy
  exact out.optimal a hz

/-- 9.3. An empty list of output blocks and the given input blocks. -/
theorem fir {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : ℕ}
    (H : Fin h → U →L[ℝ] Y) :
    ∃ (M : Fin 0 → Y →L[ℝ] Y) (N : Fin h → U →L[ℝ] Y),
      (∑ i, ‖M i‖) + (∑ i, ‖N i‖) ≤ ∑ i, ‖H i‖ ∧
      ∀ (y : Fin 0 → Y) (u : Fin h → U),
        (∑ i, M i (y i)) + (∑ i, N i (u i)) = ∑ i, H i (u i) :=
  ⟨0, H, by simp, by simp⟩

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {T : ℕ} {D B R : ℝ}

/-- 9.4. B bounds the norm of the history, R the norm of the residual.
Testing the adjoint at the gradient gives its norm bound. -/
theorem gradient_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x g : ℕ → E} (z : ℕ → E →ₗ[ℝ] Y) (y : ℕ → Y)
    (run : IsProjectedRun K T (convexRate D (2 * R * B)) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hR : 0 < R) (hB : 0 < B)
    (diam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (res : ∀ t < T, ‖z t (x t) - y t‖ ≤ R)
    (feat : ∀ t < T, ∀ v, ‖z t v‖ ≤ B * ‖v‖)
    (adj : ∀ t < T, ∀ v, ⟪g t, v⟫ = 2 * ⟪z t (x t) - y t, z t v⟫) :
    (∑ t ∈ range T, ‖y t - z t (x t)‖ ^ 2) -
      (⨅ u : K, ∑ t ∈ range T, ‖y t - z t u.val‖ ^ 2) ≤ 4 * R * B * D * Real.sqrt T := by
  have grad (t : ℕ) (ht : t < T) : ‖g t‖ ≤ 2 * R * B := by
    rcases (norm_nonneg (g t)).eq_or_lt with he|hp
    · rw [← he]; positivity
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = 2 * ⟪z t (x t) - y t, z t (g t)⟫ := by rw [← adj t ht, real_inner_self_eq_norm_mul_norm]
      _ ≤ 2 * (‖z t (x t) - y t‖ * ‖z t (g t)‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (by norm_num)
      _ ≤ 2 * (R * (B * ‖g t‖)) := by gcongr; exact res t ht; exact feat t ht _
      _ = _ := by ring
  exact (vector_filter_regret z y run hK hD (by positivity) diam grad adj).trans_eq (by ring)

open OnlineNewton

/-- 9.5. The exact curvature of vector square loss gives the ONS inequality. -/
theorem curvature (r d : Y) (hr : ‖r‖ ≤ R) (hR : 0 < R) :
    ‖r‖^2 - ‖r - d‖^2 ≤ 2 * ⟪r, d⟫ - (1 / (2 * R^2)) / 2 * (2 * ⟪r, d⟫)^2 := by
  have h := (abs_real_inner_le_norm r d).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg d))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at h2
  rw [norm_sub_sq_real]
  field_simp
  nlinarith only [h2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No input bound is needed. Test the prediction cap along each coordinate
of the parameter domain, where κ times a coordinate vector is feasible. -/
theorem coordinate_bound {κ P : ℝ} {g : ι → ℝ} {z : (ι → ℝ) →ₗ[ℝ] Y} {r : Y}
    (hκ : 0 < κ) (hR : 0 ≤ R) (hr : ‖r‖ ≤ R)
    (cap : ∀ i, ‖z (Pi.single i κ)‖ ≤ P)
    (adj : ∀ v, g ⬝ᵥ v = 2 * ⟪r, z v⟫) :
    g ⬝ᵥ g ≤ Fintype.card ι * (2 * R * P / κ)^2 := by
  calc
    _ ≤ ∑ _i : ι, (2 * R * P / κ)^2 := by
      apply sum_le_sum
      intro i _
      have h : |g i| ≤ 2 * R * P / κ := by
        rw [le_div_iff₀ hκ, ← abs_of_pos hκ, ← abs_mul, ← dotProduct_single, adj, abs_mul]
        rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hr (cap i) (norm_nonneg _) hR)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
          (by ring)
      simpa only [sq_abs, ← sq] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp

/-- 9.5. ONS with the identity prior and a vector-valued linear predictor.
The gradient-square bound can be obtained from coordinate_bound. -/
theorem newton [Nonempty ι] {K : Set (ι → ℝ)} {x g : ℕ → ι → ℝ}
    {A : ℕ → Matrix ι ι ℝ} {G : ℝ} (z : ℕ → (ι → ℝ) →ₗ[ℝ] Y) (y : ℕ → Y)
    (run : IsONSRun K (1 / (2 * R^2)) 1 T x g A)
    (hK : Convex ℝ K) (hR : 0 < R)
    (diam : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D^2)
    (res : ∀ t < T, ‖z t (x t) - y t‖ ≤ R)
    (grad : ∀ t < T, g t ⬝ᵥ g t ≤ G^2)
    (adj : ∀ t < T, ∀ v, g t ⬝ᵥ v = 2 * ⟪z t (x t) - y t, z t v⟫)
    (u : ι → ℝ) (hu : u ∈ K) :
    (∑ t ∈ range T, (‖z t (x t) - y t‖^2 - ‖z t u - y t‖^2)) ≤
      D^2 / (4 * R^2) + R^2 * Fintype.card ι * Real.log (1 + T * G^2) := by
  let f (t : ℕ) (v : ι → ℝ) := ‖z t v - y t‖^2
  have h := run.regret_le_potential (f := f) hK (by positivity) (by norm_num) hu
    (fun t ht => by
      rw [adj t ht]
      have c := curvature _ (z t (x t - u)) (res t ht) hR
      rw [map_sub, show z t (x t) - y t - (z t (x t) - z t u) = z t u - y t by abel] at c
      rw [map_sub]
      exact c)
  have hl := ons_leverage_sum (by norm_num) run.initial run.update grad
  rw [div_one] at hl
  have hc := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (diam _ run.start _ hu) (by positivity)) hl)
  unfold regret f at hc
  field_simp at hc ⊢
  linarith only [hc]

open Quadratic in
/-- 10.2. A best fit exists and its predictions are unique, even for
singular Gram matrices. For injective features this also gives unique coefficients. -/
theorem fit {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Y : V →ₗ[ℝ] H) (x : H) :
    ∃ a : V, (∀ u, ‖x - Y a‖ ^ 2 ≤ ‖x - Y u‖ ^ 2) ∧
      ∀ b, (∀ u, ‖x - Y b‖ ^ 2 ≤ ‖x - Y u‖ ^ 2) → Y b = Y a := by
  let K := LinearMap.range Y
  obtain ⟨a, ha⟩ := K.starProjection_apply_mem x
  refine ⟨a, least_squares_iff.mpr (fun v => ?_), fun b hb => ?_⟩
  · rw [ha]
    exact K.starProjection_inner_eq_zero x _ ⟨v, rfl⟩
  · rw [ha]
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show Y b ∈ K from ⟨b, rfl⟩)
    rintro _ ⟨v,rfl⟩
    exact least_squares_iff.mp hb v

/-- 9.4. Stacking output and input lags can involve different spaces.
The Frobenius block sizes fᵢ need only dominate the operator norms. -/
theorem stacked {J : Type*} [Fintype J] {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (v : ∀ j, E j) (M : ∀ j, E j →L[ℝ] Y) (f : J → ℝ)
    (hf : ∀ j, ‖M j‖ ≤ f j) :
    ‖∑ j, M j (v j)‖ ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt _ f
    (fun j => ‖v j‖)))
  exact sum_le_sum fun j _ => ((M j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hf j) (norm_nonneg _))

/-- The residual bound for the sum-of-block-norms domain. -/
theorem residual {J : Type*} [Fintype J] {E : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    (v : ∀ j, E j) (M : ∀ j, E j →L[ℝ] Y) (y : Y) {κ : ℝ}
    (hb : 0 ≤ B) (hv : ∀ j, ‖v j‖ ≤ B) (budget : ∑ j, ‖M j‖ ≤ κ) (hy : ‖y‖ ≤ R) :
    ‖(∑ j, M j (v j)) - y‖ ≤ R + κ * B := by
  rw [add_comm R]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hy)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖M j‖ * B :=
      sum_le_sum fun j _ => ((M j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right budget hb

end ControlSolutions.Filters
