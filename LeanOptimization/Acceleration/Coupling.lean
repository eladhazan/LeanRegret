module

public import LeanOptimization.FirstOrder.Uniform

/-!
# Linear coupling with a descent defect

The same one-step estimate handles fixed phases and a growing step schedule.
A sample can differ from the supporting direction. The discrepancy enters
through its pairing with the *dual* iterate and through the descent defect.
-/

@[expose] public section

namespace LeanOptimization.Acceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {η L k δ : ℝ} {u x y z : E}

/-- Mix the dual state with relative weight 1 and the primal state with weight k. -/
noncomputable def blend (k : ℝ) (s : E × E) : E :=
  let τ := 1 / (1 + k)
  τ • s.2 + (1 - τ) • s.1

theorem interpolation (hk : 0 ≤ k) (s : E × E) (v : E) :
    inner ℝ v (blend k s - s.2) = k * inner ℝ v (s.1 - blend k s) := by
  have h : 0 < 1 + k := by positivity
  simp only [blend, inner_sub_right, inner_add_right, real_inner_smul_right]
  field_simp
  ring

/-- A single upper model comparison suffices. -/
theorem descent (hL : 0 < L) {d : E}
    (hs : f (x - (1 / L) • d) ≤ f x + inner ℝ d (x - (1 / L) • d - x)
        + L / 2 * ‖x - (1 / L) • d - x‖ ^ 2) :
    ‖d‖ ^ 2 ≤ 2 * L * (f x - f (x - (1 / L) • d)) := by
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hs
  field_simp at hs
  linarith only [hs]

/-- For a sampled direction d, using half the usual smooth step permits
a defect of twice the squared oracle error. -/
theorem inexact_descent (hL : 0 < L) {b d : E}
    (hs : f (x - (1 / L) • d) ≤ f x + inner ℝ b (x - (1 / L) • d - x)
        + L / 4 * ‖x - (1 / L) • d - x‖ ^ 2) :
    ‖d‖ ^ 2 ≤ 2 * L * (f x - f (x - (1 / L) • d)) + 2 * ‖b - d‖ ^ 2 := by
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hs
  field_simp at hs
  have h := sq_nonneg ‖(2 : ℝ) • b - d‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [norm_sub_sq_real]
  linarith only [h, hs]

/-- The second update can use a projection that shortens the distance
to this comparator. -/
theorem distance_step {d w : E} (hz : ‖w - u‖ ≤ ‖z - η • d - u‖)
    (hs : ‖d‖ ^ 2 ≤ 2 * L * (f x - f y) + δ) :
    2 * η * inner ℝ d (z - u) ≤
      2 * η ^ 2 * L * (f x - f y) + (‖z - u‖ ^ 2 - ‖w - u‖ ^ 2) + η ^ 2 * δ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [sub_right_comm z _ u, norm_sub_sq_real (z - u) (η • d),
    real_inner_smul_right, real_inner_comm d, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h, mul_le_mul_of_nonneg_left hs (sq_nonneg η)]

/-- A single query at x couples a descent update p with a dual update w.
The supporting vector b and the actual update d can be different. -/
theorem coupled_step {b d p w : E} (hη : 0 ≤ η) (hk : 0 ≤ k)
    (hx : x = blend k (y, z)) (hz : ‖w - u‖ ≤ ‖z - η • d - u‖)
    (hc : f x + inner ℝ b (y - x) ≤ f y)
    (hs : ‖d‖ ^ 2 ≤ 2 * L * (f x - f p) + δ) :
    2 * η * inner ℝ b (x - u) ≤
      2 * η * k * (f y - f x) + 2 * η ^ 2 * L * (f x - f p) +
      (‖z - u‖ ^ 2 - ‖w - u‖ ^ 2) +
      (2 * η * inner ℝ (b - d) (z - u) + η ^ 2 * δ) := by
  have he : inner ℝ b (x - u) =
      inner ℝ b (z - u) + k * inner ℝ b (y - x) := by
    rw [hx, ← show inner ℝ b (blend k (y, z) - z) =
        k * inner ℝ b (y - blend k (y, z)) from interpolation hk (y, z) b]
    simp only [inner_sub_right]
    ring
  rw [he, inner_sub_left]
  linarith only [distance_step hz hs, mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 2 * η * k by positivity)]

/-- Support at a comparator converts linearized regret to objective error. -/
theorem gap_step {b d p w : E} (hη : 0 ≤ η) (hk : 0 ≤ k)
    (hx : x = blend k (y, z)) (hz : ‖w - u‖ ≤ ‖z - η • d - u‖)
    (hc : f x + inner ℝ b (y - x) ≤ f y) (hu : f x + inner ℝ b (u - x) ≤ f u)
    (hs : ‖d‖ ^ 2 ≤ 2 * L * (f x - f p) + δ) :
    2 * η * (f x - f u) ≤
      2 * η * k * (f y - f x) + 2 * η ^ 2 * L * (f x - f p) +
      (‖z - u‖ ^ 2 - ‖w - u‖ ^ 2) +
      (2 * η * inner ℝ (b - d) (z - u) + η ^ 2 * δ) := by
  refine le_trans ?_ (coupled_step hη hk hx hz hc hs)
  rw [← neg_sub x u, inner_neg_right] at hu
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity)

/-- A supporting direction at every point gives Jensen's hypothesis. -/
theorem convex_of_support (hc : ∀ a b, f a + inner ℝ (g a) (b - a) ≤ f b) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hx := hc z x
  have hy := hc z y
  rw [inner_sub_right] at hx hy
  have hz : inner ℝ (g z) z = a * inner ℝ (g z) x + b * inner ℝ (g z) y := by
    change inner ℝ (g z) (a • x + b • y) = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : (a + b) * f z = f z := by rw [hab, one_mul]
  have h2 : (a + b) * inner ℝ (g z) z = inner ℝ (g z) z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  change f z ≤ a * f x + b * f y
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hz, h1, h2]

end LeanOptimization.Acceleration
