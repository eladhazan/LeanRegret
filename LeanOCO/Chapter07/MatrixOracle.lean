module

public import LeanOCO.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lemmata.FrankWolfe.HilbertDefs

/-!
# Algorithm 26. The rank-one linear oracle

For the square PSD, fixed-trace variant of §7.3.1, take the feasible set to
be the convex hull of `k v vᵀ` over unit vectors. Every point in this hull
is symmetric, positive semidefinite and has trace `k` for `k ≥ 0`. We use
this atomic description directly, without invoking a spectral decomposition.

The oracle maximizes the Rayleigh quadratic form of the negative gradient.
For symmetric directions, this is the variational formulation of choosing a
top eigenvector. The result is specific to the fixed-trace hull. Allowing
trace *at most* `k` would also require considering the zero matrix.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Lemmata.FrankWolfe.Hilbert

/-- Square arrays with the Frobenius inner product. -/
abbrev FrobeniusMatrix (ι : Type*) := EuclideanSpace ℝ (ι × ι)

variable {ι : Type*} [Fintype ι]

/-- The matrix `v vᵀ`. -/
noncomputable def outerSquare (v : EuclideanSpace ℝ ι) : FrobeniusMatrix ι :=
  WithLp.toLp 2 (fun p : ι × ι => v p.1 * v p.2)

/-- The scaled matrix used for the update in Algorithm 26. -/
noncomputable def traceAtom (k : ℝ) (v : EuclideanSpace ℝ ι) : FrobeniusMatrix ι :=
  k • outerSquare v

/-- The fixed-trace feasible region, given in terms of its atoms. -/
noncomputable def traceHull (ι : Type*) [Fintype ι] (k : ℝ) : Set (FrobeniusMatrix ι) :=
  convexHull ℝ (traceAtom k '' {v : EuclideanSpace ℝ ι | ‖v‖ = 1})

/-- The quadratic form evaluated on a vector, with no division by its norm. -/
noncomputable def rayleigh (g : FrobeniusMatrix ι) (v : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ g (outerSquare v)

theorem rayleigh_eq_sum (g : FrobeniusMatrix ι) (v : EuclideanSpace ℝ ι) :
    rayleigh g v = ∑ i, ∑ j, v i * g (i, j) * v j := by
  rw [rayleigh, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.inner_apply]
  change g (i, j) * (v i * v j) = _
  ring

theorem outerSquare_inner (v w : EuclideanSpace ℝ ι) :
    inner ℝ (outerSquare v) (outerSquare w) = (inner ℝ v w) ^ 2 := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (v i * v j) * (w i * w j) = _
  ring

variable {k : ℝ} {x : FrobeniusMatrix ι}

theorem traceAtom_mem (k : ℝ) {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) :
    traceAtom k v ∈ traceHull ι k :=
  subset_convexHull ℝ _ ⟨v, hv, rfl⟩

theorem traceHull_convex (ι : Type*) [Fintype ι] (k : ℝ) :
    Convex ℝ (traceHull ι k) := convex_convexHull ℝ _

/-- Any affine lower bound on the atoms extends to their convex hull. -/
theorem traceHull_inner_ge (hx : x ∈ traceHull ι k) {g : FrobeniusMatrix ι} {r : ℝ}
    (h : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 → r ≤ inner ℝ g (traceAtom k v)) :
    r ≤ inner ℝ g x := by
  suffices traceHull ι k ⊆ {z | r ≤ inner ℝ g z} from this hx
  apply convexHull_min
  · rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  · intro y hy z hz a b ha hb hab
    change r ≤ inner ℝ g y at hy
    change r ≤ inner ℝ g z at hz
    change r ≤ inner ℝ g (a • y + b • z)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)

/-- Nonnegativity of the quadratic form on every vector. -/
theorem traceHull_psd (hk : 0 ≤ k) (hx : x ∈ traceHull ι k) (w : EuclideanSpace ℝ ι) :
    0 ≤ rayleigh x w := by
  rw [rayleigh, real_inner_comm]
  apply traceHull_inner_ge hx
  intro v _
  rw [traceAtom, real_inner_smul_right, outerSquare_inner]
  exact mul_nonneg hk (sq_nonneg _)

/-- Unit vectors maximizing the negative Rayleigh form give exact linear
minimizers for the whole hull, including when the maximum is negative. -/
theorem matrix_oracle {g : FrobeniusMatrix ι} {v : EuclideanSpace ℝ ι}
    (hk : 0 ≤ k) (hv : ‖v‖ = 1)
    (hmax : ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → rayleigh (-g) w ≤ rayleigh (-g) v) :
    traceAtom k v ∈ traceHull ι k ∧
      ∀ z ∈ traceHull ι k, inner ℝ g (traceAtom k v) ≤ inner ℝ g z := by
  refine ⟨traceAtom_mem k hv, ?_⟩
  intro z hz
  apply traceHull_inner_ge hz
  intro w hw
  have hm := hmax w hw
  simp only [rayleigh, inner_neg_left, neg_le_neg_iff] at hm
  simp only [traceAtom, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left hm hk

/-- Every convex combination has trace exactly `k`. -/
theorem traceHull_trace (hx : x ∈ traceHull ι k) : ∑ i, x (i, i) = k := by
  suffices traceHull ι k ⊆ {z : FrobeniusMatrix ι | ∑ i, z (i, i) = k} from this hx
  apply convexHull_min
  · rintro _ ⟨v, hv, rfl⟩
    change ‖v‖ = 1 at hv
    change ∑ i, k * (v i * v i) = k
    simp only [← Finset.mul_sum, ← pow_two, ← EuclideanSpace.real_norm_sq_eq, hv, one_pow, mul_one]
  · intro y hy z hz a b _ _ hab
    change ∑ i, y (i, i) = k at hy
    change ∑ i, z (i, i) = k at hz
    change ∑ i, (a * y (i, i) + b * z (i, i)) = k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy, hz,
      ← add_mul, hab, one_mul]

theorem traceHull_symmetric (hx : x ∈ traceHull ι k) (i j : ι) : x (i, j) = x (j, i) := by
  suffices traceHull ι k ⊆ {z : FrobeniusMatrix ι | z (i, j) = z (j, i)} from this hx
  apply convexHull_min
  · rintro _ ⟨v, _, rfl⟩
    change k * (v i * v j) = k * (v j * v i)
    rw [mul_comm (v i)]
  · intro y hy z hz a b _ _ _
    change y (i, j) = y (j, i) at hy
    change z (i, j) = z (j, i) at hz
    change a * y (i, j) + b * z (i, j) = a * y (j, i) + b * z (j, i)
    rw [hy, hz]

/-- The update preserves feasibility for every weight between zero and one. -/
theorem matrix_update_mem (hx : x ∈ traceHull ι k) {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    x + η • (traceAtom k v - x) ∈ traceHull ι k := by
  rw [show x + η • (traceAtom k v - x) = (1 - η) • x + η • traceAtom k v by
    rw [sub_smul, one_smul, smul_sub]
    abel]
  exact traceHull_convex ι k hx (traceAtom_mem k hv) (sub_nonneg.mpr hη.2) hη.1 (by ring)

/-- A unit maximizer always exists in positive dimension. -/
theorem exists_rayleigh_max [Nonempty ι] (g : FrobeniusMatrix ι) :
    ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧
      ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 → rayleigh g w ≤ rayleigh g v := by
  have hc : Continuous (rayleigh g) := by
    unfold rayleigh outerSquare
    apply Continuous.inner continuous_const
    apply (PiLp.continuous_toLp 2 (fun _ : ι × ι => ℝ)).comp
    apply continuous_pi
    intro p
    exact (PiLp.continuous_apply 2 _ p.1).mul (PiLp.continuous_apply 2 _ p.2)
  have hs := isCompact_sphere (0 : EuclideanSpace ℝ ι) 1
  obtain ⟨v, hv, hm⟩ := hs.exists_isMaxOn (NormedSpace.sphere_nonempty.mpr zero_le_one)
    hc.continuousOn
  exact ⟨v, by simpa [Metric.mem_sphere] using hv, fun w hw =>
    hm (by simpa [Metric.mem_sphere] using hw)⟩

/-- Select a maximizing direction for each negative gradient. The resulting
atom map satisfies the linear oracle interface used by Lemmata. -/
theorem exists_matrix_oracle (ι : Type*) [Fintype ι] [Nonempty ι] {k : ℝ} (hk : 0 ≤ k) :
    ∃ v : FrobeniusMatrix ι → EuclideanSpace ℝ ι,
      (∀ g, ‖v g‖ = 1 ∧ ∀ w : EuclideanSpace ℝ ι, ‖w‖ = 1 →
        rayleigh (-g) w ≤ rayleigh (-g) (v g)) ∧
      IsLinearMinimizationOracle (traceHull ι k) (fun g => traceAtom k (v g)) := by
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun g : FrobeniusMatrix ι => exists_rayleigh_max (-g))
  exact ⟨v, hv, fun g => matrix_oracle hk (hv g).1 (hv g).2⟩

omit [Fintype ι] in
/-- The factor `√k` in the book is absorbed into the outer product here. -/
theorem traceAtom_eq_outerSquare (hk : 0 ≤ k) (v : EuclideanSpace ℝ ι) :
    traceAtom k v = outerSquare (Real.sqrt k • v) := by
  ext p
  change k * (v p.1 * v p.2) = Real.sqrt k * v p.1 * (Real.sqrt k * v p.2)
  calc
    _ = (Real.sqrt k) ^ 2 * (v p.1 * v p.2) := by rw [Real.sq_sqrt hk]
    _ = _ := by ring

/-- Two feasible PSD matrices have nonnegative Frobenius pairing. -/
theorem traceHull_inner_nonneg (hk : 0 ≤ k) (hx : x ∈ traceHull ι k)
    {y : FrobeniusMatrix ι} (hy : y ∈ traceHull ι k) : 0 ≤ inner ℝ x y := by
  apply traceHull_inner_ge hy
  intro v _
  rw [traceAtom, real_inner_smul_right]
  exact mul_nonneg hk (traceHull_psd hk hx v)

theorem traceAtom_norm (hk : 0 ≤ k) {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) :
    ‖traceAtom k v‖ = k := by
  have hn : ‖outerSquare v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, outerSquare_inner, real_inner_self_eq_norm_sq, hv]
    norm_num
  have hu : ‖outerSquare v‖ = 1 := by
    have := Real.sqrt_sq (norm_nonneg (outerSquare v))
    rw [hn, Real.sqrt_one] at this
    exact this.symm
  rw [traceAtom, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hk]

theorem traceHull_norm_le (hk : 0 ≤ k) (hx : x ∈ traceHull ι k) : ‖x‖ ≤ k := by
  suffices traceHull ι k ⊆ {z : FrobeniusMatrix ι | ‖z‖ ≤ k} from this hx
  apply convexHull_min
  · rintro _ ⟨v, hv, rfl⟩
    exact (traceAtom_norm hk hv).le
  · intro y hy z hz a b ha hb hab
    change ‖y‖ ≤ k at hy
    change ‖z‖ ≤ k at hz
    change ‖a • y + b • z‖ ≤ k
    calc
      _ ≤ ‖a • y‖ + ‖b • z‖ := norm_add_le _ _
      _ = a * ‖y‖ + b * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
          abs_of_nonneg hb]
      _ ≤ a * k + b * k :=
        add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
      _ = k := by rw [← add_mul, hab, one_mul]

/-- Squared diameter bound for use in the curvature term of (7.2). -/
theorem traceHull_diam_sq (hk : 0 ≤ k) (hx : x ∈ traceHull ι k)
    {y : FrobeniusMatrix ι} (hy : y ∈ traceHull ι k) : ‖x - y‖ ^ 2 ≤ 2 * k ^ 2 := by
  rw [norm_sub_sq_real]
  linarith only [traceHull_inner_nonneg hk hx hy,
    pow_le_pow_left₀ (norm_nonneg _) (traceHull_norm_le hk hx) 2,
    pow_le_pow_left₀ (norm_nonneg _) (traceHull_norm_le hk hy) 2]

theorem traceHull_diameter (hk : 0 ≤ k) (hx : x ∈ traceHull ι k)
    {y : FrobeniusMatrix ι} (hy : y ∈ traceHull ι k) : ‖x - y‖ ≤ Real.sqrt 2 * k := by
  have h := Real.le_sqrt_of_sq_le (traceHull_diam_sq hk hx hy)
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hk] at h

/-- For the identity direction, zero strictly improves on every point of the
fixed-trace hull when `k > 0`. Thus the same oracle cannot be used unchanged
when the feasible region also includes zero. -/
theorem traceHull_zero_beats_atoms (ι : Type*) [Fintype ι] [Nonempty ι] (hk : 0 < k) :
    ∃ g : FrobeniusMatrix ι, (traceHull ι k).Nonempty ∧
      ∀ z ∈ traceHull ι k, inner ℝ g 0 < inner ℝ g z := by
  classical
  let g : FrobeniusMatrix ι := WithLp.toLp 2 (fun p : ι × ι => if p.1 = p.2 then 1 else 0)
  obtain ⟨v, hv, _⟩ := exists_rayleigh_max g
  refine ⟨g, ⟨_, traceAtom_mem k hv⟩, ?_⟩
  intro z hz
  have he : inner ℝ g z = ∑ i, z (i, i) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [g]
  rw [inner_zero_right, he, traceHull_trace hz]
  exact hk

end LeanOCO.Chapter07
