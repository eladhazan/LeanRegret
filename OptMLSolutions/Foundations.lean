module

public import OCOSolutions.Foundations
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! # Foundations of optimization

The shared proofs come from OCOSolutions.Foundations.
The statements on subgradients and quadratic
models use the conventions of OptML. A finite vector is a real-valued
function on its coordinate set, with squared Euclidean distance evaluated
by summing squares.
-/


namespace OptMLSolutions.Foundations
open Finset LeanOCO.Chapter02
open scoped Topology Gradient

noncomputable section

/-! ## 2.1. MAX-CUT box projection -/

/-- Clip each coordinate to the interval [-1,1]. -/
def clip (u : ℝ) : ℝ := max (-1) (min u 1)

/-- Clipping minimizes the full squared distance, with the squared
distance to the projection left over. -/
theorem box_projection {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∀ i, clip (u i) ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ v : ι → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ i, (u i - clip (u i))^2) + (∑ i, (v i - clip (u i))^2)
        ≤ ∑ i, (u i - v i)^2 := by
  refine ⟨fun i => ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
  intro v hv
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold clip
  rcases le_total (u i) (-1) with hlo | hlo
  · rw [max_eq_left ((min_le_left _ _).trans hlo)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr (hv i).1)]
  rcases le_total (u i) 1 with hhi | hhi
  · rw [min_eq_left hhi, max_eq_right hlo]
    ring_nf
    exact le_rfl
  · rw [min_eq_right hhi, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr (hv i).2)]

/-! ## 2.2. Tangent lines characterize differentiable convex functions. -/

alias supporting_line_iff := OCOSolutions.Foundations.supporting_line_iff

/-! ## 2.3. Restrict the Hessian to a chord and integrate the inequalities twice. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {f g : E → ℝ} {x y : E} {a b : ℝ}

/-- Uniform Fréchet Hessian bounds yield both quadratic models without a continuity
assumption on the second derivative. -/
alias hessian_models := OCOSolutions.Foundations.hessian_models

/-- OptML's conditioning convention records the ratio of the two certified
curvature bounds. It does not require either bound to be sharp. -/
def WellConditioned (K : Set E) (f : E → ℝ) (v : E → E) (γ : ℝ) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ γ = α / β ∧
    LowerModelOn K f v α ∧ UpperModelOn K f v β

theorem hessian_conditioning [CompleteSpace E] (hK : Convex ℝ K) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) (ha : 0 < a) (hab : a ≤ b)
    (hb : ∀ w ∈ K, ∀ v : E, a * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ f) w v v ∧
      fderiv ℝ (fderiv ℝ f) w v v ≤ b * ‖v‖^2) :
    WellConditioned K f (∇ f) (a/b) := by
  have hid (u v : E) : inner ℝ (∇ f u) v = fderiv ℝ f u v := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  refine ⟨a, b, ha, hab, rfl, ?_, ?_⟩
  · intro u hu v hv
    unfold LeanOptimization.SupportsAt
    rw [hid]
    exact (hessian_models hK hf hd hb hu hv).1
  · intro u hu v hv
    unfold LeanOptimization.SmoothAt
    rw [hid]
    exact (hessian_models hK hf hd hb hu hv).2

/-! ## 2.4. Addition rules -/

alias add_convex := OCOSolutions.Foundations.add_convex

alias add_strong := OCOSolutions.Foundations.add_strong

/-- Same addition rule, now for the selected subgradients in the text. -/
theorem add_lower {p q : E → E} (hf : LowerModelOn K f p a)
    (hg : LowerModelOn K g q b) : LowerModelOn K (f+g) (p+q) (a+b) := by
  intro u hu v hv
  unfold LeanOptimization.SupportsAt
  simp only [Pi.add_apply, inner_add_left]
  linarith only [hf u hu v hv, hg u hu v hv]

theorem add_upper {p q : E → E} (hf : UpperModelOn K f p a)
    (hg : UpperModelOn K g q b) : UpperModelOn K (f+g) (p+q) (a+b) := by
  intro u hu v hv
  unfold LeanOptimization.SmoothAt
  simp only [Pi.add_apply, inner_add_left]
  linarith only [hf u hu v hv, hg u hu v hv]

def SmoothModel (K : Set E) (f : E → ℝ) (β : ℝ) : Prop :=
  OCOSolutions.Foundations.SmoothModel K f β

theorem add_smooth (hf : SmoothModel K f a) (hg : SmoothModel K g b) :
    SmoothModel K (f+g) (a+b) :=
  OCOSolutions.Foundations.add_smooth hf hg

/-! ## 2.A. The closed convex set need not be bounded. -/

theorem closed_convex_projection [CompleteSpace E] (hn : K.Nonempty)
    (hcl : IsClosed K) (hK : Convex ℝ K) (u : E) : ∃! v, IsProjection K u v :=
  existsUnique_projection hn hcl hK u

/-! ## 2.5. A compact Chebyshev set is convex. -/

/-- For the converse we minimize the regularized support envelope on a ball
large enough that its optimizer is interior. No differentiability of the
projection map is assumed. -/
alias convex_of_unique_nearest := OCOSolutions.Foundations.convex_of_unique_nearest

alias nearest_iff_convex := OCOSolutions.Foundations.nearest_iff_convex

/-! ## 2.6. The gradient is a subgradient. -/

/-- The supporting inequality needs differentiability only at the base point. -/
theorem gradient_is_subgradient [CompleteSpace E] {v : E} (hf : ConvexOn ℝ K f)
    (hx : x ∈ K) (hv : HasGradientAt f v x) (hy : y ∈ K) :
    f x + inner ℝ v (y-x) ≤ f y := by
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hL : HasDerivAt L (y-x) 0 := AffineMap.hasDerivAt_lineMap
  have hd : HasDerivAt (f ∘ L) (inner ℝ v (y-x)) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (l' := (InnerProductSpace.toDual ℝ E) v)
    · simpa [L] using hv.hasFDerivAt
    · exact hL
  have hs := (hf.comp_affineMap L).le_slope_of_hasDerivAt
    (show (0:ℝ) ∈ L ⁻¹' K by simpa [L] using hx)
    (show (1:ℝ) ∈ L ⁻¹' K by simpa [L] using hy) zero_lt_one hd
  have h : inner ℝ v (y-x) ≤ f y - f x := by simpa [slope_def_field, L] using hs
  exact add_le_of_le_sub_left h

/-! ## 2.7. First-order optimality, including the boundary. -/
alias optimality_iff := OCOSolutions.Foundations.optimality_iff

/-! ## 2.8. Threshold algorithm on a simplex

Sort once in descending order, group equal coordinates and scan the prefix sums.
Each cutoff below is the ratio computed at the end of one group. The use of
sets in the specification makes the argument independent of the sorting routine.
-/
section Simplex
variable {ι : Type*} [Fintype ι]

def upperGroup (u : ι → ℝ) (i : ι) := OCOSolutions.Foundations.upperGroup u i

def cutoff (u : ι → ℝ) (i : ι) : ℝ := OCOSolutions.Foundations.cutoff u i

def thresholded (u : ι → ℝ) (θ : ℝ) (j : ι) := LeanOptimization.Simplex.threshold u θ j

theorem simplex_mass (u : ι → ℝ) (i : ι) (hi : ∀ j, cutoff u j ≤ cutoff u i) :
    ∑ j, thresholded u (cutoff u i) j = 1 :=
  OCOSolutions.Foundations.simplex_mass u i hi

/-- The output has unit mass and minimizes squared Euclidean distance.
The stronger inequality also proves uniqueness. -/
theorem simplex_projection [Nonempty ι] (u : ι → ℝ) :
    ∃ i, (∀ j, cutoff u j ≤ cutoff u i) ∧
      let p := thresholded u (cutoff u i)
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) → ∑ j, v j = 1 →
        (∑ j, (u j - p j)^2) + (∑ j, (v j - p j)^2) ≤ ∑ j, (u j - v j)^2 :=
  OCOSolutions.Foundations.simplex_projection u

/-- Prefixes include their right endpoint. The denominator at the zero-based
index i is i + 1, the prefix length used in the book. -/
def massCutoff {n : ℕ} (R : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((∑ j ∈ Iic i, u j) - R) / (Iic i).card

/-- A positive-mass threshold is exactly the cutoff at the largest qualifying
prefix of the sorted vector. This handles ties at the cutoff. -/
theorem prefix_index_mass {n : ℕ} {u : Fin n → ℝ} {θ R : ℝ} (hR : 0 < R)
    (hs : Antitone u) (hm : ∑ j, thresholded u θ j = R) :
    ∃ i, IsGreatest {j | massCutoff R u j < u j} i ∧ massCutoff R u i = θ := by
  let active := univ.filter (fun j => θ < u j)
  have ha : active.Nonempty := by
    by_contra h
    have hl (j : Fin n) : u j ≤ θ :=
      le_of_not_gt fun hj => h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have hz (j : Fin n) : thresholded u θ j = 0 :=
      max_eq_right (sub_nonpos.mpr (hl j))
    simp [hz] at hm
    exact hR.ne hm
  let i := active.max' ha
  have hi : θ < u i := (mem_filter.mp (max'_mem active ha)).2
  have hpos (j : Fin n) : 0 < ((Iic j).card : ℝ) := by rw [Fin.card_Iic]; positivity
  have hmass (j : Fin n) (hj : i ≤ j) : ∑ k ∈ Iic j, thresholded u θ k = R := by
    rw [← hm]
    apply sum_subset (subset_univ _)
    intro k _ hk
    apply max_eq_right
    apply sub_nonpos.mpr
    exact le_of_not_gt (fun he => hk (mem_Iic.mpr ((le_max' active k
      (mem_filter.mpr ⟨mem_univ _,he⟩)).trans hj)))
  have hθ : massCutoff R u i = θ := by
    have hsum : ∑ k ∈ Iic i, (u k - θ) = R := by
      rw [← hmass i le_rfl]
      apply sum_congr rfl
      intro k hk
      exact (max_eq_left (sub_nonneg.mpr (hi.le.trans (hs (mem_Iic.mp hk))))).symm
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
    unfold massCutoff
    rw [div_eq_iff (hpos i).ne']
    linarith
  refine ⟨i, ⟨?_, ?_⟩, hθ⟩
  · change massCutoff R u i < u i
    exact hθ.trans_lt hi
  · intro j hj
    by_contra! hij
    have hlo : u j ≤ θ := le_of_not_gt (fun h => hij.not_ge
      (le_max' active j (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have hbig : R ≤ ∑ k ∈ Iic j, (u k - u j) := by
      rw [← hmass j hij.le]
      exact sum_le_sum fun k hk =>
        max_le (sub_le_sub_left hlo _) (sub_nonneg.mpr (hs (mem_Iic.mp hk)))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hbig
    have hsmall := (div_lt_iff₀ (hpos j)).mp (show massCutoff R u j < u j from hj)
    linarith

def prefixCutoff {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ := massCutoff 1 u i

theorem prefix_index {n : ℕ} {u : Fin n → ℝ} {θ : ℝ}
    (hs : Antitone u) (hm : ∑ j, thresholded u θ j = 1) :
    ∃ i, IsGreatest {j | prefixCutoff u j < u j} i ∧ prefixCutoff u i = θ :=
  prefix_index_mass zero_lt_one hs hm

/-- In 9.4 the input is a descending singular spectrum. When its total mass
exceeds the positive radius, the last qualifying prefix supplies a nonnegative
threshold satisfying the hypotheses of the nuclear ball projection theorem. -/
theorem budget_prefix {n : ℕ} {u : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    (hs : Antitone u) (hu : ∀ i, 0 ≤ u i) (hex : R < ∑ i, u i) :
    ∃ i, IsGreatest {j | massCutoff R u j < u j} i ∧
      0 ≤ massCutoff R u i ∧ ∑ j, thresholded u (massCutoff R u i) j = R := by
  let F := fun t => ∑ j, thresholded u t j
  have hf : Continuous F := by unfold F thresholded LeanOptimization.Simplex.threshold; fun_prop
  have hzero : F 0 = ∑ i, u i := by
    exact sum_congr rfl fun i _ => by simp [thresholded, LeanOptimization.Simplex.threshold, max_eq_left (hu i)]
  have hend : F (∑ i, u i) = 0 := by
    apply sum_eq_zero
    intro i _
    exact max_eq_right (sub_nonpos.mpr (single_le_sum (f := u) (fun j _ => hu j) (mem_univ i)))
  obtain ⟨θ, hθ, hm⟩ := intermediate_value_Icc' (hR.trans hex).le hf.continuousOn
    (show R ∈ Set.Icc (F (∑ i, u i)) (F 0) from
      ⟨hend.trans_le hR.le, hex.le.trans_eq hzero.symm⟩)
  obtain ⟨i, hi, heq⟩ := prefix_index_mass (θ := θ) hR hs hm
  exact ⟨i, hi, heq.symm ▸ hθ.1, by rw [heq]; exact hm⟩

/-- Reindexing by this permutation orders the coordinates from largest to smallest. -/
def descendingOrder {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => OrderDual.toDual (x i))

/-- Exact prefix algorithm of 2.8. The maximizing index is determined after
sorting, and the output is returned in the original coordinate order. -/
theorem simplex_sorted {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    let u := x ∘ descendingOrder x
    Antitone u ∧
    ∃ i, IsGreatest {j | prefixCutoff u j < u j} i ∧
      let p := thresholded x (prefixCutoff u i)
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ v : Fin n → ℝ, (∀ j, 0 ≤ v j) → ∑ j, v j = 1 →
        (∑ j, (x j - p j)^2) + (∑ j, (v j - p j)^2) ≤ ∑ j, (x j - v j)^2 := by
  intro u
  have hs : Antitone u := fun _ _ h =>
    Tuple.monotone_sort (fun i => OrderDual.toDual (x i)) h
  obtain ⟨k,_,hp⟩ := simplex_projection x
  have hm : ∑ j, thresholded u (cutoff x k) j = 1 :=
    (Equiv.sum_comp (descendingOrder x) (thresholded x (cutoff x k))).trans hp.2.1
  obtain ⟨i,hi,hθ⟩ := prefix_index hs hm
  refine ⟨hs,i,hi,?_⟩
  rw [hθ]
  exact hp
end Simplex

end
end OptMLSolutions.Foundations
