module

public import LeanOCO.Chapter03.MeasureSGD
public import LeanOCO.Chapter03.MeasureLowerBound
public import LeanOCO.Chapter04.NewtonBound
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Exercises on online gradient descent and online Newton steps

The trajectories, indexing, finite conditional expectations, and matrix
updates are the ones in LeanRegret. Indices start at zero throughout.
-/
set_option autoImplicit false
noncomputable section
namespace OCOSolutions.Gradient

open Finset LeanOCO.Chapter03 LeanOCO.Chapter04 Matrix

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {D G α : ℝ} {u : E}

/-- 3.1. Finite distributions of entire trajectories, with unbiasedness only
conditional on the query. Apply the strongly convex regret bound to quadratic
surrogates centered at the iterates, then replace only the linear terms. -/
theorem strongSGD {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {x g : Ω → ℕ → E}
    {f : E → ℝ} {grad : E → E}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (run : ∀ ω, IsOGDRun K T (ogdStrongRate α) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T)
    (hsub : ∀ y ∈ K, ∀ z ∈ K,
      f y + inner ℝ (grad y) (z - y) + α / 2 * ‖z - y‖ ^ 2 ≤ f z)
    (hunb : ∀ t < T, UnbiasedAt p (fun ω => x ω t) (fun ω => g ω t) grad)
    (hg : ∀ ω, ∀ t < T, ‖g ω t‖ ≤ G) (hu : u ∈ K) :
    ∑ ω, p ω * (f (sgdAverage T (x ω)) - f u) ≤
      (G ^ 2 / (2 * α) * (1 + Real.log T)) / (T : ℝ) := by
  let q (ω : Ω) (t : ℕ) (z : E) :=
    inner ℝ (g ω t) (z - x ω t) + α / 2 * ‖z - x ω t‖ ^ 2
  have hz (ω : Ω) (t : ℕ) : q ω t (x ω t) = 0 := by simp [q]
  have path (ω : Ω) :
      (∑ t ∈ range T, -q ω t u) ≤ G ^ 2 / (2 * α) * (1 + Real.log T) := by
    have h := (run ω).regret_le_log (f := q ω) hf.1 hα hT (hg ω)
      (fun t _ z _ => by rw [hz, zero_add]) hu
    simpa only [hz, zero_sub] using h
  have oneStep (t : ℕ) (ht : t < T) :
      (∑ ω, p ω * (f (x ω t) - f u)) ≤ ∑ ω, p ω * (-q ω t u) := by
    calc
      _ ≤ ∑ ω, p ω * (-(inner ℝ (grad (x ω t)) (u - x ω t) +
          α / 2 * ‖u - x ω t‖ ^ 2)) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        linarith only [hsub (x ω t) ((run ω).mem t ht.le) u hu]
      _ = _ := by
        simp only [q, mul_neg, mul_add, sum_neg_distrib, sum_add_distrib]
        rw [(hunb t ht).pairing (fun z => u - z)]
  apply (le_div_iff₀' (show 0 < (T : ℝ) by positivity)).mpr
  calc
    _ = ∑ ω, p ω * (T * (f (sgdAverage T (x ω)) - f u)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ ω, p ω * ∑ t ∈ range T, (f (x ω t) - f u) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (jensen_gap (x := x ω) hf hT (fun t ht => (run ω).mem t ht.le) u) (hp ω)
    _ ≤ ∑ ω, p ω * ∑ t ∈ range T, -q ω t u := by
      simp_rw [mul_sum]
      rw [sum_comm, sum_comm (s := univ) (t := range T)]
      exact sum_le_sum fun t ht => oneStep t (mem_range.mp ht)
    _ ≤ ∑ ω, p ω * (G ^ 2 / (2 * α) * (1 + Real.log T)) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (path ω) (hp ω)
    _ = _ := by rw [← sum_mul, hp1, one_mul]

/-- 3.2(a). The step at t uses the *observed* squared norms through t.
At zero accumulated energy the step is zero by the division convention. -/
def energy (g : ℕ → E) (t : ℕ) : ℝ := ∑ i ∈ range t, ‖g i‖ ^ 2

def adaptiveRate (D : ℝ) (g : ℕ → E) (t : ℕ) : ℝ :=
  D / Real.sqrt (energy g (t + 1))

/-- The induction invariant keeps the unspent distance budget on the left. -/
theorem adaptiveOGD {x g : ℕ → E} {f : ℕ → E → ℝ}
    (run : IsOGDRun K T (adaptiveRate D g) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hu : u ∈ K) :
    (∑ t ∈ range T, (f t (x t) - f t u)) ≤ 3 / 2 * D * Real.sqrt (energy g T) := by
  let B (t : ℕ) := Real.sqrt (energy g t)
  have henergy (t : ℕ) : 0 ≤ energy g t :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hb (t : ℕ) : 0 ≤ B t := Real.sqrt_nonneg _
  have hsq (t : ℕ) : B t ^ 2 = energy g t := Real.sq_sqrt (henergy t)
  have inv (t : ℕ) (ht : t ≤ T) :
      2 * D * (∑ i ∈ range t, (f i (x i) - f i u)) + B t * ‖x t - u‖ ^ 2 ≤
        3 * D ^ 2 * B t := by
    induction t with
    | zero => simp [B, energy]
    | succ t ih =>
      have hstep : energy g (t+1) = energy g t + ‖g t‖ ^ 2 := sum_range_succ _ _
      have hmono : B t ≤ B (t+1) := Real.sqrt_le_sqrt (by rw [hstep]; exact le_add_of_nonneg_right (sq_nonneg _))
      have hs := hsub t ht
      rw [show u - x t = -(x t - u) by abel, inner_neg_right] at hs
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      rw [sum_range_succ]
      rcases (hb (t+1)).eq_or_lt with hzero | hpos
      · have hz : B t = 0 := le_antisymm (hmono.trans hzero.ge) (hb t)
        have hg : g t = 0 := norm_eq_zero.mp (by
          have e := hsq (t+1)
          rw [← hzero, hstep, ← hsq t, hz] at e
          nlinarith)
        rw [hg, inner_zero_left] at hs
        have hi := ih ht'
        rw [hz] at hi
        rw [← hzero]
        linarith only [hi, mul_le_mul_of_nonneg_left hs hD.le]
      · have hη : adaptiveRate D g t = D / B (t+1) := rfl
        have hpair := run.two_inner_le hK hu ht (le_refl ‖g t‖)
          (by rw [hη]; exact div_pos hD hpos)
          (w := B (t+1) / D) (by rw [hη]; field_simp)
        have hcost : ‖g t‖ ^ 2 / B (t+1) ≤ 2 * (B (t+1) - B t) := by
          apply (div_le_iff₀ hpos).mpr
          linarith only [hsq (t+1), hsq t, hstep, sq_nonneg (B (t+1) - B t)]
        have hpair' : 2 * D * inner ℝ (g t) (x t - u) ≤
            B (t+1) * (‖x t - u‖ ^ 2 - ‖x (t+1) - u‖ ^ 2) +
              D ^ 2 * (2 * (B (t+1) - B t)) := by
          rw [hη] at hpair
          apply le_trans _ (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hcost (sq_nonneg D)))
          convert mul_le_mul_of_nonneg_left hpair hD.le using 1 <;> field_simp
        have hdist := pow_le_pow_left₀ (norm_nonneg _) (hd _ (run.mem t ht') u hu) 2
        linarith only [ih ht', hpair', mul_le_mul_of_nonneg_left hs hD.le,
          mul_le_mul_of_nonneg_left hdist (sub_nonneg.mpr hmono)]
  apply le_of_mul_le_mul_left _ hD
  linarith only [inv T le_rfl, mul_nonneg (hb T) (sq_nonneg ‖x T - u‖)]

end Hilbert


section RandomWalk

/-- 3.3(a). Complement the fourth-moment estimate in the book library
with an upper bound, by averaging a pointwise quadratic majorant. -/
theorem walk_estimates (T : ℕ) :
    Real.sqrt T / Real.sqrt 3 ≤ signMean T (fun s => |walk s|) ∧
    signMean T (fun s => |walk s|) ≤ Real.sqrt T := by
  refine ⟨signMean_walk_abs T, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  have hm : signMean T (fun s => 2 * Real.sqrt T * |walk s|) ≤
      signMean T (fun s => walk s ^ 2 + (T : ℝ)) := by
    apply signMean_mono
    intro s _
    have h := sq_nonneg (|walk s| - Real.sqrt (T : ℝ))
    rw [sub_sq, sq_abs, Real.sq_sqrt (by positivity)] at h
    linarith
  rw [signMean_mul, signMean_add, signMean_walk_sq, signMean_const] at hm
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt T by positivity)
  linarith only [hm, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]

/-- 3.3(b). Encode a distribution (p, 1-p) by its signed imbalance. -/
def expertPlay (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) : IntervalPlayer 2 :=
  fun s => ⟨2 * (p s : ℝ) - 1, by
    constructor <;> linarith only [(p s).property.1, (p s).property.2]⟩

theorem expertLoss (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (s : List Bool) (b : Bool) :
    signCost 1 b (expertPlay p s) =
      (p s : ℝ) * coin b + (1 - (p s : ℝ)) * (-coin b) := by
  simp only [signCost, expertPlay]
  ring

theorem experts_regret (p : List Bool → ↥(Set.Icc (0 : ℝ) 1)) (T : ℕ) :
    signMean T (intervalRegret 1 (expertPlay p)) = signMean T (fun s => |walk s|) := by
  rw [show intervalRegret 1 (expertPlay p) =
       fun s => playerLoss 1 (expertPlay p) s + (2 : ℝ) * 1 / 2 * |walk s|
       from funext (intervalRegret_eq _ _),
      signMean_add, signMean_playerLoss, signMean_mul]
  ring

/-- 3.3(b,c). A single sequence works in expectation over a finite seed
distribution. Specializing to an interval of length 2 and G=1 gives the
experts construction via expertPlay. Any diameter D is realized in 1D. -/
theorem oblivious_lower_bound {ι : Type*} [Fintype ι] {D G : ℝ}
    (hD : 0 ≤ D) (hG : 0 ≤ G) (A : ι → IntervalPlayer D) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (T : ℕ) :
    (∀ b x, ‖gradient (signCost G b) x‖ = G) ∧
    (∀ b, ConvexOn ℝ Set.univ (signCost G b)) ∧
    ∃ s : List Bool, s.length = T ∧ D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      ∑ i, p i * intervalRegret G (A i) s :=
  ⟨signCost_gradient_norm hG, signCost_convexOn G,
    randomized_regret_lower_bound hD hG A p hp hsum T⟩

end RandomWalk

section Exponential

/-- 4.1. The two remainders add to at most a*b*q². -/
private theorem two_exp {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hq : |q| ≤ 1) :
    a * Real.exp (-b*q) + b * Real.exp (a*q) ≤ 1 + a*b*q^2 := by
  have hu : |-b*q| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : b ≤ 1)).trans hq
  have hv : |a*q| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : a ≤ 1)).trans hq
  have hu' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  have hv' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2
  have hm : a*b*q^2*(a+b) = a*b*q^2 := by rw [hab, mul_one]
  linarith only [hab, mul_le_mul_of_nonneg_left hu' ha,
    mul_le_mul_of_nonneg_left hv' hb, hm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 4.1. An alternative argument with a smaller parameter. No derivatives
are needed. The two scale constraints control the Taylor remainder and
absorb its quadratic part into the strong convexity gap. -/
theorem strong_to_exp {K : Set E} {f : E → ℝ} {μ G D α : ℝ}
    (hsc : StrongConvexOn K μ f)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ G * ‖x - y‖)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hG : 0 ≤ G) (hα : 0 < α) (hscale : α * (G * D) ≤ 1)
    (hμ : α * G^2 ≤ μ / 2) : ConcaveOn ℝ K (fun z => Real.exp (-α * f z)) := by
  refine ⟨hsc.1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let m := a * f x + b * f y
  let q := α * (f x - f y)
  have hq : |q| ≤ 1 := by
    unfold q
    rw [abs_mul, abs_of_pos hα]
    exact le_trans (mul_le_mul_of_nonneg_left ((hlip x hx y hy).trans
      (mul_le_mul_of_nonneg_left (hd x hx y hy) hG)) hα.le) hscale
  have hq2 : q^2 ≤ α * (μ/2 * ‖x-y‖^2) := by
    calc
      q^2 = α^2 * |f x - f y|^2 := by rw [sq_abs, ← mul_pow]
      _ ≤ α^2 * (G * ‖x-y‖)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hlip x hx y hy) _) (sq_nonneg _)
      _ = (α * G^2) * (α * ‖x-y‖^2) := by ring
      _ ≤ (μ/2) * (α * ‖x-y‖^2) := mul_le_mul_of_nonneg_right hμ (by positivity)
      _ = _ := by ring
  have hm := hsc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hm
  have hx' : -α * f x = -α * m + -b*q := by
    dsimp [m, q]
    have hh : α * f x * (a+b) = α * f x := by rw [hab, mul_one]
    linarith only [hh]
  have hy' : -α * f y = -α * m + a*q := by
    dsimp [m, q]
    have hh : α * f y * (a+b) = α * f y := by rw [hab, mul_one]
    linarith only [hh]
  calc
    _ = Real.exp (-α*m) * (a * Real.exp (-b*q) + b * Real.exp (a*q)) := by
      rw [hx', hy', Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (-α*m) * Real.exp (a*b*q^2) := by
      have h := two_exp ha hb hab hq
      rw [add_comm 1] at h
      exact mul_le_mul_of_nonneg_left (h.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      dsimp [m]
      linarith only [mul_le_mul_of_nonneg_left hm hα.le,
        mul_le_mul_of_nonneg_left hq2 (mul_nonneg ha hb)]

theorem strong_has_exp {K : Set E} {f : E → ℝ} {μ G D : ℝ}
    (hsc : StrongConvexOn K μ f)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ G * ‖x - y‖)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hμ : 0 < μ) :
    ∃ α : ℝ, 0 < α ∧ ConcaveOn ℝ K (fun z => Real.exp (-α * f z)) := by
  let α := min (1 / (1 + G * D)) ((μ/2) / (1 + G^2))
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, strong_to_exp hsc hlip hd hG hα ?_ ?_⟩
  · have h : α * (1 + G*D) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    linarith
  · have h : α * (1 + G^2) ≤ μ/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith

/-- 4.1. A constant function on a nontrivial interval disproves the converse. -/
theorem constant_counterexample (α μ : ℝ) (hμ : 0 < μ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ => Real.exp (-α * 0)) ∧
    ¬ StrongConvexOn (Set.Icc (0 : ℝ) 1) μ (fun _ => 0) := by
  refine ⟨concaveOn_const _ (convex_Icc _ _), ?_⟩
  intro h
  have hh := h.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hh
  linarith

end Exponential


/-- 4.2. The quadratic-form version of the Hessian test, using the
LeanRegret theorem on second directional derivatives on an open set. -/
theorem hessian_test {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → ι → ℝ} {α : ℝ}
    {H : (ι → ℝ) → Matrix ι ι ℝ} (hK : Convex ℝ K) (ho : IsOpen K) (hα : 0 < α)
    (hd : ∀ x v : ι → ℝ, ∀ t : ℝ, x + t • v ∈ K →
      HasDerivAt (fun s : ℝ => f (x + s • v)) (grad (x + t • v) ⬝ᵥ v) t)
    (hd' : ∀ x v : ι → ℝ, ∀ t : ℝ, x + t • v ∈ K →
      HasDerivAt (fun s : ℝ => grad (x + s • v) ⬝ᵥ v) (v ⬝ᵥ (H (x + t • v) *ᵥ v)) t) :
    ExpConcaveOn K α f ↔ ∀ x ∈ K, ∀ v, 0 ≤ v ⬝ᵥ (H x *ᵥ v) - α * (grad x ⬝ᵥ v) ^ 2 := by
  simp only [sub_nonneg]
  exact expConcave_iff_hessian hK ho hα hd hd'

/-- 4.5. Both identities hold without positive definiteness. Lean's
total inverse also assigns zero to the inverse of a singular matrix. -/
theorem determinant_identities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) : (A * B).det = A.det * B.det ∧ A⁻¹.det = 1 / A.det := by
  refine ⟨Matrix.det_mul A B, ?_⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, one_div]

/-- 4.6. Monotonicity is needed just to pass through the inner inequality. -/
theorem concave_composition {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {g : E → ℝ} {h : ℝ → ℝ} (hg : ConcaveOn ℝ K g)
    (hh : ConcaveOn ℝ Set.univ h) (hm : Monotone h) : ConcaveOn ℝ K (h ∘ g) := by
  refine ⟨hg.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (hh.2 (Set.mem_univ (g x)) (Set.mem_univ (g y)) ha hb hab).trans
    (hm (hg.2 hx hy ha hb hab))


section Search

open LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {P : E → E} {a : E} {V : Set E} {D r : ℝ}

/-- A finite search set independent of the unknown feasible set. -/
def HalfNet (V : Set E) : Prop :=
  V.Finite ∧ (∀ v ∈ V, ‖v‖ = 1) ∧ ∀ w : E, ‖w‖ = 1 → ∃ v ∈ V, ‖w - v‖ ≤ 1/2

theorem net_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] : ∃ V : Set E, HalfNet V := by
  obtain ⟨V, hs, hf, hn⟩ :=
    (isCompact_sphere (0 : E) 1).finite_cover_balls (by norm_num : (0:ℝ) < 1/2)
  refine ⟨V, hf, fun v hv => ?_, fun w hw => ?_⟩
  · simpa [Metric.mem_sphere] using hs hv
  · have h := hn (show w ∈ Metric.sphere (0 : E) 1 by simpa [Metric.mem_sphere] using hw)
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at h
    obtain ⟨v,hv,hwv⟩ := h
    exact ⟨v,hv,hwv.le⟩

/-- A finite pass/fail test using only projections, given the center a = P 0. -/
def probe (V : Set E) (P : E → E) (a : E) (r : ℝ) : Prop :=
  ∃ v ∈ V, r / 2 ≤ ‖P (a + r • v) - a‖

private theorem unit_direction {x : E} (hne : x ≠ 0) :
    ∃ w : E, ‖w‖ = 1 ∧ ‖x‖ • w = x := by
  have hx := norm_pos_iff.mpr hne
  refine ⟨‖x‖⁻¹ • x, ?_, smul_inv_smul₀ hx.ne' x⟩
  rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne']

/-- Projecting each one-unit probe to the center certifies a singleton. -/
theorem singleton_certificate (hK : Convex ℝ K) (hV : HalfNet V)
    (hp : ∀ y, IsProjection K y (P y)) (hz : ∀ v ∈ V, P (a + v) = a) :
    ∀ x ∈ K, x = a := by
  intro x hx
  by_contra hne
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨w, hw, hdir⟩ := unit_direction (sub_ne_zero.mpr hne)
  obtain ⟨v, hv, hwv⟩ := hV.2.2 w hw
  have h := (hp (a+v)).inner_le_zero hK hx
  rw [hz v hv, add_sub_cancel_left] at h
  have h' : inner ℝ v (‖x - a‖ • w) ≤ 0 := hdir.symm ▸ h
  rw [real_inner_smul_right] at h'
  have hlow := real_inner_le_norm (w - v) w
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hw] at hlow
  have : 0 < inner ℝ v w := by linarith
  exact (mul_pos hpos this).not_ge h'

/-- Whenever the center has a feasible point at distance at least r,
the radius-r test succeeds. -/
theorem probe_of_far (hK : Convex ℝ K) (hV : HalfNet V)
    (hp : ∀ y, IsProjection K y (P y)) (ha : a ∈ K) (hr : 0 < r)
    {x : E} (hx : x ∈ K) (hfar : r ≤ ‖x - a‖) : probe V P a r := by
  have hpos := hr.trans_le hfar
  obtain ⟨w, hw, hdir⟩ := unit_direction (norm_pos_iff.mp hpos)
  obtain ⟨v, hv, hwv⟩ := hV.2.2 w hw
  have hy : a + r • w ∈ K := by
    let s := r / ‖x - a‖
    have hs : s ≤ 1 := (div_le_one hpos).mpr hfar
    have h := hK ha hx (sub_nonneg.mpr hs) (show 0 ≤ s by unfold s; positivity)
      (by ring)
    have heq : (1-s) • a + s • x = a + r • w := by
      calc
        _ = a + s • (x-a) := by rw [sub_smul, one_smul, smul_sub]; abel
        _ = _ := by rw [← hdir, smul_smul, show s * ‖x-a‖ = r by unfold s; field_simp]
    rwa [heq] at h
  refine ⟨v, hv, ?_⟩
  have hm := (hp (a+r • v)).norm_sub_le hK hy
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul_of_nonneg hr.le, norm_sub_rev v w] at hm
  have htri := norm_sub_le_norm_sub_add_norm_sub (a+r • w) (P (a+r • v)) a
  rw [add_sub_cancel_left, norm_smul_of_nonneg hr.le, hw,
    norm_sub_rev (a+r • w)] at htri
  linarith only [htri, hm, mul_le_mul_of_nonneg_left hwv hr.le]

/-- Search from 1, doubling to the first failure or halving to the first
success. The proof needs no monotonicity of the pass/fail outcomes. -/
theorem find_scale (hK : Convex ℝ K) (hV : HalfNet V)
    (hp : ∀ y, IsProjection K y (P y)) (ha : a ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hnz : ¬ ∀ v ∈ V, P (a + v) = a) :
    ∃ n : ℕ, ∃ r : ℝ, (r = 2^n ∨ r = (1/2)^n) ∧
      0 < r ∧ probe V P a r ∧ ¬ probe V P a (2*r) := by
  classical
  by_cases h : probe V P a 1
  · have hex : ∃ n : ℕ, ¬ probe V P a (2^n) := by
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*D) (by norm_num : (1:ℝ)<2)
      refine ⟨n, ?_⟩
      rintro ⟨v,_,hv⟩
      linarith only [hn, hv, hd _ (hp (a + (2:ℝ)^n • v)).mem a ha]
    have hs := Nat.find_spec hex
    cases heq : Nat.find hex with
    | zero => rw [heq, pow_zero] at hs; exact (hs h).elim
    | succ n =>
      have hm := Nat.find_min hex (show n < Nat.find hex by rw [heq]; exact Nat.lt_succ_self _)
      rw [heq, pow_succ, mul_comm] at hs
      exact ⟨n, 2^n, Or.inl rfl, by positivity, not_not.mp hm, hs⟩
  · push Not at hnz
    obtain ⟨v,_,hv⟩ := hnz
    have hex : ∃ n : ℕ, probe V P a ((1/2)^n) := by
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1:ℝ)/2 < 1)
      exact ⟨n, probe_of_far hK hV hp ha (by positivity) (hp _).mem hn.le⟩
    have hs := Nat.find_spec hex
    cases heq : Nat.find hex with
    | zero => rw [heq, pow_zero] at hs; exact (h hs).elim
    | succ n =>
      have hm := Nat.find_min hex (show n < Nat.find hex by rw [heq]; exact Nat.lt_succ_self _)
      rw [heq] at hs
      refine ⟨n+1, (1/2)^(n+1), Or.inr rfl, by positivity, hs, ?_⟩
      rwa [show 2 * (1/2 : ℝ)^(n+1) = (1/2)^n by rw [pow_succ]; ring]

theorem scale_guarantee (hK : Convex ℝ K) (hV : HalfNet V)
    (hp : ∀ y, IsProjection K y (P y)) (ha : a ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hr : 0 < r) (hs : probe V P a r) (hf : ¬ probe V P a (2*r)) :
    (∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 4*r) ∧ 4*r ≤ 8*D := by
  have hdist (x : E) (hx : x ∈ K) : ‖x-a‖ < 2*r :=
    lt_of_not_ge (fun h => hf (probe_of_far hK hV hp ha (by positivity) hx h))
  constructor
  · intro x hx y hy
    have ht := norm_sub_le_norm_sub_add_norm_sub x a y
    rw [norm_sub_rev a y] at ht
    linarith only [ht, hdist x hx, hdist y hy]
  · obtain ⟨v,_,hv⟩ := hs
    linarith only [hv, hd _ (hp (a + r • v)).mem a ha]

omit [InnerProductSpace ℝ E] in
theorem energy_bound {T : ℕ} {G : ℝ} {g : ℕ → E} (hG : 0 ≤ G)
    (hg : ∀ t < T, ‖g t‖ ≤ G) :
    Real.sqrt (energy g T) ≤ G * Real.sqrt T := by
  have h : energy g T ≤ ∑ _ ∈ range T, G^2 :=
    sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hg i (mem_range.mp hi)) _
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  rw [mul_comm G, ← Real.sqrt_sq hG, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ T)]
  exact Real.sqrt_le_sqrt h

/-- 3.2(b). Combining the projection certificate with the adaptive schedule.
Only r is needed to set the update, so G and D are both unknown. -/
theorem unknown_scales (hK : Convex ℝ K) (hV : HalfNet V)
    (hp : ∀ y, IsProjection K y (P y)) (ha : a ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hr : 0 < r) (hs : probe V P a r) (hf : ¬ probe V P a (2*r))
    {x g : ℕ → E} {T : ℕ} {G : ℝ} {f : ℕ → E → ℝ} {u : E}
    (run : IsOGDRun K T (adaptiveRate (4*r) g) x g)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hu : u ∈ K) (hG : 0 ≤ G) (hg : ∀ t < T, ‖g t‖ ≤ G) :
    (∑ t ∈ range T, (f t (x t) - f t u)) ≤ 12 * D * G * Real.sqrt T := by
  obtain ⟨hdiam,hbound⟩ := scale_guarantee hK hV hp ha hd hr hs hf
  refine (adaptiveOGD run hK (by positivity) hdiam hsub hu).trans ?_
  calc
    _ ≤ 3/2 * (8*D) * (G * Real.sqrt T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbound (by norm_num))
        (energy_bound hG hg) (Real.sqrt_nonneg _) (by linarith only [hbound, hr])
    _ = _ := by ring

end Search


section Portfolios

variable {ι : Type*} [Fintype ι] {r x z : ι → ℝ} {ρ : ℝ}

def portfolioSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem portfolio_convex (ι : Type*) [Fintype ι] : Convex ℝ (portfolioSet ι) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx.2, hy.2, mul_one, hab]

/-- 4.3. The spread constraint without division, valid even if the
lowest-return coordinate changes every day. -/
def Spread (ρ : ℝ) (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ ∀ i j, r i ≤ ρ * r j

def logLoss (r x : ι → ℝ) : ℝ := -Real.log (r ⬝ᵥ x)

def logGrad (r x : ι → ℝ) : ι → ℝ := (-(r ⬝ᵥ x)⁻¹) • r

theorem spread_bound (hr : Spread ρ r) (hx : x ∈ portfolioSet ι) (i : ι) :
    r i ≤ ρ * (r ⬝ᵥ x) := by
  calc
    r i = ∑ j, r i * x j := by rw [← mul_sum, hx.2, mul_one]
    _ ≤ ∑ j, ρ * (r j * x j) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr.2 i j) (hx.1 j)
    _ = _ := by rw [← mul_sum]; rfl

theorem portfolio_diameter (hx : x ∈ portfolioSet ι) (hz : z ∈ portfolioSet ι) :
    (x - z) ⬝ᵥ (x - z) ≤ (Real.sqrt 2)^2 := by
  have hcoord {w : ι → ℝ} (hw : w ∈ portfolioSet ι) (i : ι) : w i ≤ 1 := by
    rw [← hw.2]
    exact single_le_sum (fun j _ => hw.1 j) (mem_univ i)
  calc
    _ ≤ ∑ i, (x i + z i) := by
      refine sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      nlinarith [hx.1 i, hz.1 i, hcoord hx i, hcoord hz i]
    _ = _ := by rw [sum_add_distrib, hx.2, hz.2, Real.sq_sqrt (by norm_num)]; norm_num

variable [Nonempty ι]

theorem gain_pos (hr : Spread ρ r) (hx : x ∈ portfolioSet ι) (hρ : 0 < ρ) :
    0 < r ⬝ᵥ x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact pos_of_mul_pos_right ((hr.1 i).trans_le (spread_bound hr hx i)) hρ.le

theorem portfolio_exp (hr : Spread ρ r) (hρ : 0 < ρ) :
    ExpConcaveOn (portfolioSet ι) 1 (logLoss r) := by
  have h (w : ι → ℝ) (hw : w ∈ portfolioSet ι) :
      Real.exp (-1 * logLoss r w) = r ⬝ᵥ w := by
    simp only [logLoss, neg_mul_neg, one_mul, Real.exp_log (gain_pos hr hw hρ)]
  refine ⟨portfolio_convex ι, ?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [h x hx, h y hy, h _ (portfolio_convex ι hx hy ha hb hab),
    dotProduct_add, dotProduct_smul, dotProduct_smul]

theorem portfolio_subgradient (hr : Spread ρ r) (hx : x ∈ portfolioSet ι)
    (hz : z ∈ portfolioSet ι) (hρ : 0 < ρ) :
    logLoss r x + logGrad r x ⬝ᵥ (z - x) ≤ logLoss r z := by
  have h1 := gain_pos hr hx hρ
  have h2 := gain_pos hr hz hρ
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h
  rw [logLoss, logLoss, logGrad, smul_dotProduct, smul_eq_mul, dotProduct_sub,
    neg_mul, inv_mul_eq_div, sub_div, div_self h1.ne']
  linarith

theorem portfolio_grad_sq (hr : Spread ρ r) (hx : x ∈ portfolioSet ι) (hρ : 0 < ρ) :
    logGrad r x ⬝ᵥ logGrad r x ≤ (Real.sqrt (Fintype.card ι) * ρ)^2 := by
  have hp := gain_pos hr hx hρ
  calc
    _ ≤ ∑ _ : ι, ρ^2 := by
      refine sum_le_sum fun i _ => ?_
      have hu := (div_le_iff₀ hp).mpr (spread_bound hr hx i)
      simp only [logGrad, Pi.smul_apply, smul_eq_mul, neg_mul, inv_mul_eq_div,
        ← pow_two, neg_sq]
      exact pow_le_pow_left₀ (div_pos (hr.1 i) hp).le hu _
    _ = _ := by simp [mul_pow, Real.sq_sqrt]

variable {T : ℕ} {R : ℕ → ι → ℝ} {u : ι → ℝ}

/-- Change from sums of losses to the ratio of terminal wealths. -/
theorem log_wealth {X : ℕ → ι → ℝ} (hr : ∀ t < T, Spread ρ (R t))
    (hρ : 0 < ρ) (hx : ∀ t < T, X t ∈ portfolioSet ι) (hu : u ∈ portfolioSet ι) :
    Real.log ((∏ t ∈ range T, R t ⬝ᵥ u) / (∏ t ∈ range T, R t ⬝ᵥ X t)) =
      ∑ t ∈ range T, (logLoss (R t) (X t) - logLoss (R t) u) := by
  have h1 (t : ℕ) (ht : t ∈ range T) := gain_pos (hr t (mem_range.mp ht)) hu hρ
  have h2 (t : ℕ) (ht : t ∈ range T) :=
    gain_pos (hr t (mem_range.mp ht)) (hx t (mem_range.mp ht)) hρ
  rw [Real.log_div (prod_pos h1).ne' (prod_pos h2).ne',
      Real.log_prod (fun i hi => (h1 i hi).ne'),
      Real.log_prod (fun i hi => (h2 i hi).ne'), ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold logLoss; ring

theorem wealth_short {X : ℕ → ι → ℝ} (hr : ∀ t < T, Spread ρ (R t))
    (hρ : 0 < ρ) (hx : ∀ t < T, X t ∈ portfolioSet ι) (hu : u ∈ portfolioSet ι) :
    Real.log ((∏ t ∈ range T, R t ⬝ᵥ u) / (∏ t ∈ range T, R t ⬝ᵥ X t)) ≤
      T * Real.log ρ := by
  rw [log_wealth hr hρ hx hu]
  calc
    _ ≤ ∑ _ ∈ range T, Real.log ρ := by
      refine sum_le_sum fun t ht => ?_
      have h1 := hr t (mem_range.mp ht)
      have h2 := hx t (mem_range.mp ht)
      have ha := gain_pos h1 hu hρ
      have hb := gain_pos h1 h2 hρ
      have hg : R t ⬝ᵥ u ≤ ρ * (R t ⬝ᵥ X t) := by
        calc
          _ ≤ ∑ i, (ρ * (R t ⬝ᵥ X t)) * u i :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (spread_bound h1 h2 i) (hu.1 i)
          _ = _ := by rw [← mul_sum, hu.2, mul_one]
      have hm := Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).mpr hg)
      rw [Real.log_div ha.ne' hb.ne'] at hm
      unfold logLoss
      linarith
    _ = _ := by simp

/-- ONS on negative log wealth with the book's tuned parameters. -/
theorem portfolio_ONS [DecidableEq ι] {X : ℕ → ι → ℝ} {A : ℕ → Matrix ι ι ℝ}
    (hρ : 0 < ρ) (hr : ∀ t < T, Spread ρ (R t))
    (run : IsONSRun (portfolioSet ι)
      (onsGamma 1 (Real.sqrt (Fintype.card ι) * ρ) (Real.sqrt 2))
      (onsEpsilon 1 (Real.sqrt (Fintype.card ι) * ρ) (Real.sqrt 2))
      T X (fun t => logGrad (R t) (X t)) A)
    (hT : 4 ≤ T) (hu : u ∈ portfolioSet ι) :
    Real.log ((∏ t ∈ range T, R t ⬝ᵥ u) / (∏ t ∈ range T, R t ⬝ᵥ X t)) ≤
      2 * (1 + Real.sqrt (Fintype.card ι) * ρ * Real.sqrt 2) *
        Fintype.card ι * Real.log T := by
  rw [log_wealth hr hρ (fun t ht => run.mem t ht.le) hu]
  have hcard := Fintype.card_pos (α := ι)
  simpa only [div_one] using run.regret_le_of_subgradient (f := fun t => logLoss (R t))
    (portfolio_convex ι) (by norm_num) (by positivity) (by positivity)
    (fun _ ha _ hb => portfolio_diameter ha hb)
    (fun t ht => portfolio_grad_sq (hr t ht) (run.mem t ht.le) hρ)
    (fun t ht => portfolio_exp (hr t ht) hρ)
    (fun t ht _ hz => portfolio_subgradient (hr t ht) (run.mem t ht.le) hz hρ) hT hu

/-- OGD uses the Euclidean inner product on portfolios. -/
def simplex₂ (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | x.ofLp ∈ portfolioSet ι}

theorem portfolio_OGD {X : ℕ → EuclideanSpace ℝ ι} (hρ : 0 < ρ)
    (hr : ∀ t < T, Spread ρ (R t))
    (run : IsOGDRun (simplex₂ ι) T (ogdRate (Real.sqrt 2) (Real.sqrt (Fintype.card ι) * ρ))
      X (fun t => WithLp.toLp 2 (logGrad (R t) (X t).ofLp)))
    (hu : u ∈ portfolioSet ι) :
    Real.log ((∏ t ∈ range T, R t ⬝ᵥ u) / (∏ t ∈ range T, R t ⬝ᵥ (X t).ofLp)) ≤
      3 / 2 * (Real.sqrt (Fintype.card ι) * ρ) * Real.sqrt 2 * Real.sqrt T := by
  have hcard := Fintype.card_pos (α := ι)
  have hinner (a b : EuclideanSpace ℝ ι) :
      inner ℝ a b = a.ofLp ⬝ᵥ b.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hconv : Convex ℝ (simplex₂ ι) := by
    intro a ha b hb p q hp hq hpq
    exact portfolio_convex ι (x := a.ofLp) (y := b.ofLp) ha hb hp hq hpq
  have hmem (t : ℕ) (ht : t < T) : (X t).ofLp ∈ portfolioSet ι := run.mem t ht.le
  rw [log_wealth (X := fun t => (X t).ofLp) hr hρ hmem hu]
  apply run.regret_le (u := WithLp.toLp 2 u) (f := fun t z => logLoss (R t) z.ofLp)
    hconv (by positivity) (by positivity) _ _ _ hu
  · intro a ha b hb
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      ← real_inner_self_eq_norm_sq, hinner, WithLp.ofLp_sub]
    exact portfolio_diameter ha hb
  · intro t ht
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
      ← real_inner_self_eq_norm_sq, hinner, WithLp.ofLp_toLp]
    exact portfolio_grad_sq (hr t ht) (hmem t ht) hρ
  · intro t ht z hz
    rw [hinner, WithLp.ofLp_toLp, WithLp.ofLp_sub]
    exact portfolio_subgradient (hr t ht) (hmem t ht) hz hρ

end Portfolios


section Stochastic

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {G α : ℝ} {u : E}

/-- 3.1 on a general probability space. The assumptions on integrability
concern only the output and the scalar errors tested in the proof. -/
theorem strongSGD_measure {x g : Ω → ℕ → E} {f : E → ℝ} {grad : E → E}
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdStrongRate α) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T)
    (hsub : ∀ y ∈ K, ∀ z ∈ K,
      f y + inner ℝ (grad y) (z - y) + α / 2 * ‖z - y‖ ^ 2 ≤ f z)
    (hunb : ∀ t < T, LeanOCO.Chapter06.UnbiasedAt P (fun ω => x ω t)
      (fun ω => g ω t) (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hg : ∀ᵐ ω ∂P, ∀ t < T, ‖g ω t‖ ≤ G) (hu : u ∈ K) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) - f u ≤
      (G ^ 2 / (2 * α) * (1 + Real.log T)) / (T : ℝ) := by
  let err := fun t ω => inner ℝ (g ω t - grad (x ω t)) (x ω t - u)
  let gap := fun ω => (T : ℝ) * (f (sgdAverage T (x ω)) - f u)
  let B := G ^ 2 / (2 * α) * (1 + Real.log T)
  have path : ∀ᵐ ω ∂P, gap ω + ∑ t ∈ range T, err t ω ≤ B := by
    filter_upwards [run, hg] with ω hrun hgrad
    let q (t : ℕ) (z : E) :=
      inner ℝ (g ω t) (z - x ω t) + α / 2 * ‖z - x ω t‖ ^ 2
    have hz (t : ℕ) : q t (x ω t) = 0 := by simp [q]
    have h := hrun.regret_le_log (f := q) hf.1 hα hT hgrad
      (fun t _ z _ => by rw [hz, zero_add]) hu
    have hj : gap ω ≤ ∑ t ∈ range T, (f (x ω t) - f u) :=
      jensen_gap (x := x ω) hf hT (fun t ht => hrun.mem t ht.le) u
    refine (add_le_add_left hj _).trans (le_trans ?_ h)
    rw [← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hs := hsub (x ω t) (hrun.mem t (mem_range.mp ht).le) u hu
    rw [hz]
    unfold q err
    rw [show x ω t - u = -(u - x ω t) by abel, inner_neg_right, inner_sub_left]
    linarith only [hs]
  have herr (t : ℕ) (ht : t ∈ range T) : Integrable (err t) P := he t (mem_range.mp ht)
  have he0 (t : ℕ) (ht : t ∈ range T) : (∫ ω, err t ω ∂P) = 0 :=
    hunb t (mem_range.mp ht) (fun y => y-u) (continuous_id.sub continuous_const) (herr t ht)
  have ig : Integrable gap P := (hi.sub (integrable_const _)).const_mul _
  have h := integral_mono_ae (ig.add (integrable_finsetSum _ herr)) (integrable_const B) path
  simp only [Pi.add_apply] at h
  rw [integral_add ig (integrable_finsetSum _ herr), integral_finsetSum _ herr,
    sum_eq_zero he0, add_zero, integral_const, probReal_univ, one_smul] at h
  unfold gap at h
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const,
    probReal_univ, one_smul] at h
  exact (le_div_iff₀' (by positivity : 0 < (T : ℝ))).mpr h

end Stochastic

section Diameter

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {a b v : E} {D G : ℝ}

/-- 3.3(c). Project onto the diameter axis, recentered at its midpoint. -/
def axis (D : ℝ) (b v x : E) := inner ℝ v (x-b) - D/2

theorem axis_ends (hv : ‖v‖ = 1) (hab : a - b = D • v) :
    axis D b v a = D/2 ∧ axis D b v b = -(D/2) := by
  simp only [axis, hab, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
    sub_self, inner_zero_right]
  constructor <;> ring

theorem axis_range (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    {x : E} (hx : x ∈ K) :
    axis D b v x ∈ Set.Icc (-(D/2)) (D/2) := by
  have hu := real_inner_le_norm v (x-b)
  have hl := real_inner_le_norm v (a-x)
  rw [hv, one_mul] at hl hu
  have hh := (axis_ends hv hab).1
  unfold axis at hh ⊢
  rw [inner_sub_right] at hu hl hh
  rw [Set.mem_Icc, inner_sub_right]
  constructor <;> linarith only [hh, hu, hl, hd x hx b hb, hd a ha x hx]

theorem diameter_direction (hab : ‖a - b‖ = D) (hD : 0 < D) :
    ∃ v : E, ‖v‖ = 1 ∧ a - b = D • v := by
  obtain ⟨v,hv,h⟩ := unit_direction (norm_pos_iff.mp (hab.symm ▸ hD))
  exact ⟨v,hv, by rw [← hab, h]⟩

theorem axis_gradient [CompleteSpace E] (D : ℝ) (b : E)
    (hG : 0 ≤ G) (hv : ‖v‖ = 1) (q : Bool) (x : E) :
    ‖gradient (fun y => signCost G q (axis D b v y)) x‖ = G := by
  have h : HasGradientAt (fun y => signCost G q (axis D b v y))
      ((G * coin q) • v) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simp only [axis, signCost, inner_sub_right, map_smulₛₗ, conj_trivial]
    exact (((InnerProductSpace.toDual ℝ E v).hasFDerivAt.sub_const
      (inner ℝ v b)).sub_const (D/2)).const_mul _
  rw [h.gradient, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
  cases q <;> simp [coin]

theorem axis_convex (D G : ℝ) (b v : E) (q : Bool) :
    ConvexOn ℝ Set.univ (fun y => signCost G q (axis D b v y)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ c d _ _ h
  simp only [axis, signCost, inner_sub_right, inner_add_right, real_inner_smul_right,
    smul_eq_mul]
  rw [show c = 1 - d from eq_sub_of_add_eq h]
  exact le_of_eq (by ring)

def onAxis (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    (A : List Bool → ↥K) : IntervalPlayer D :=
  fun s => ⟨axis D b v (A s), axis_range ha hb hd hv hab (A s).property⟩

/-- The better endpoint attains the interval optimum in the original domain. -/
theorem best_axis (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    (hG : 0 ≤ G) (s : List Bool) :
    ∃ z ∈ K, axis D b v z = bestEndpoint D s ∧
      IsMinOn (fun x => fixedLoss G s (axis D b v x)) K z := by
  have hz : ∃ z ∈ K, axis D b v z = bestEndpoint D s := by
    unfold bestEndpoint
    split
    · exact ⟨b, hb, (axis_ends hv hab).2⟩
    · exact ⟨a, ha, (axis_ends hv hab).1⟩
  obtain ⟨z,hz,he⟩ := hz
  have hD := (norm_nonneg _).trans (hd a ha b hb)
  refine ⟨z,hz,he, fun x hx => ?_⟩
  dsimp only
  rw [he]
  exact (bestEndpoint_isMin hD hG s).2 (axis_range ha hb hd hv hab hx)

/-- The same fixed sequence works in expectation over any independent
random seed, assuming measurability and integrability of terminal regret. -/
theorem diameter_regret {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : a ∈ K) (hb : b ∈ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) (hv : ‖v‖ = 1) (hab : a - b = D • v)
    (hG : 0 ≤ G) (A : Ω → List Bool → ↥K) (T : ℕ)
    (hi : ∀ s : List Bool, s.length = T →
      Integrable (fun ω => intervalRegret G (onAxis ha hb hd hv hab (A ω)) s) P) :
    ∃ s : List Bool, s.length = T ∧ ∃ z ∈ K,
      IsMinOn (fun x => fixedLoss G s (axis D b v x)) K z ∧
      D * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
      ∫ ω, playerLoss G (onAxis ha hb hd hv hab (A ω)) s -
        fixedLoss G s (axis D b v z) ∂P := by
  have hD := (norm_nonneg _).trans (hd a ha b hb)
  obtain ⟨s,hs,hreg⟩ := measure_regret_lower_bound (μ := P) hD hG
    (fun ω => onAxis ha hb hd hv hab (A ω)) T hi
  obtain ⟨z,hz,he,hmin⟩ := best_axis ha hb hd hv hab hG s
  refine ⟨s,hs,z,hz,hmin,?_⟩
  rw [he]
  exact hreg

end Diameter

end OCOSolutions.Gradient
