module

public import LeanOptimization.Matrix.Atomic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Frobenius projections onto the nuclear norm ball and the rank constraint

For the matrix completion problem in *Optimization for Machine Learning*
(Chapters 1 and 9), work with arrays indexed by pairs. Their Euclidean
norm is the Frobenius norm. A supplied thin SVD consists of two orthonormal
frames and nonnegative weights. Repeated and zero singular values are allowed.

* `nuclearBudget_iff` identifies the atomic constraint with a singular value sum.
* `leadingPair` verifies the linear minimization oracle.
* `thresholdExists` and `nuclearProjection` give a common soft threshold and
  the projection inequality against every feasible matrix.
* `topK` proves the Eckart–Young theorem for the Frobenius norm.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace LeanOptimization.Nuclear

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n : ℕ} {u : Fin n → EuclideanSpace ℝ ι} {v : Fin n → EuclideanSpace ℝ κ}
  {s : Fin n → ℝ}

/-- Expand the thin SVD in its singular directions. -/
def assemble (u : Fin n → EuclideanSpace ℝ ι) (v : Fin n → EuclideanSpace ℝ κ)
    (s : Fin n → ℝ) : EuclideanSpace ℝ (ι × κ) :=
  ∑ i, s i • rectAtom (u i) (v i)

private theorem atom_inner (a c : EuclideanSpace ℝ ι) (b d : EuclideanSpace ℝ κ) :
    inner ℝ (rectAtom a b) (rectAtom c d) = inner ℝ a c * inner ℝ b d := by
  rw [rectAtom_pairing, PiLp.inner_apply, PiLp.inner_apply, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Real.inner_apply]
  change c i * (a i * b j) * d j = _
  ring

private theorem assemble_inner_atom (hv : Orthonormal ℝ v) (i : Fin n)
    (a : EuclideanSpace ℝ ι) :
    inner ℝ (assemble u v s) (rectAtom a (v i)) = s i * inner ℝ (u i) a := by
  rw [assemble, sum_inner, sum_eq_single i]
  · rw [real_inner_smul_left, atom_inner, real_inner_self_eq_norm_sq, hv.1]
    simp
  · intro j _ hn
    rw [real_inner_smul_left, atom_inner, hv.inner_eq_zero hn, mul_zero, mul_zero]
  · simp

private theorem assemble_inner (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (s t : Fin n → ℝ) :
    inner ℝ (assemble u v s) (assemble u v t) = ∑ i, s i * t i := by
  conv_lhs => arg 3; unfold assemble
  rw [inner_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right, assemble_inner_atom hv, real_inner_self_eq_norm_sq, hu.1]
  ring

private theorem assemble_norm (u : Fin n → EuclideanSpace ℝ ι)
    (hv : Orthonormal ℝ v) (s : Fin n → ℝ) :
    ‖assemble u v s‖ ^ 2 = ∑ i, s i ^ 2 * ‖u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 3; unfold assemble
  rw [inner_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right, assemble_inner_atom hv, real_inner_self_eq_norm_sq]
  ring

private theorem bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : Fin n → E} (hw : Orthonormal ℝ w) (x : E) :
    ∑ i, inner ℝ (w i) x ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hw.sum_inner_products_le (s := univ) x

/-- A bound on each spectral coefficient bounds the pairing with every unit
atom. Bessel's inequality covers rectangular and rank-deficient inputs. -/
private theorem spectralBound (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, s i ≤ c)
    (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ)
    (ha : ‖a‖ = 1) (hb' : ‖b‖ = 1) :
    inner ℝ (assemble u v s) (rectAtom a b) ≤ c := by
  rw [assemble, sum_inner]
  calc
    _ ≤ ∑ i, c * (inner ℝ (u i) a ^ 2 + inner ℝ (v i) b ^ 2) / 2 := by
      apply sum_le_sum
      intro i _
      rw [real_inner_smul_left, atom_inner]
      nlinarith only [mul_nonneg (hs i) (sq_nonneg (inner ℝ (u i) a - inner ℝ (v i) b)),
        mul_nonneg (sub_nonneg.mpr (hb i))
          (add_nonneg (sq_nonneg (inner ℝ (u i) a)) (sq_nonneg (inner ℝ (v i) b)))]
    _ ≤ c := by
      rw [← sum_div, ← mul_sum, sum_add_distrib]
      have h := mul_le_mul_of_nonneg_left (add_le_add (bessel hu a) (bessel hv b)) hc
      rw [ha,hb'] at h
      linarith only [h]

/-- Any largest singular value supplies a linear
minimizer on the nuclear norm ball. The value is minus radius times that
singular value. This also covers ties. -/
theorem leadingPair (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hs : ∀ i, 0 ≤ s i) (j : Fin n) (hmax : ∀ i, s i ≤ s j) {R : ℝ} (hR : 0 ≤ R) :
    let V := (-R) • rectAtom (u j) (v j)
    HasNuclearBudget R V ∧ inner ℝ (assemble u v s) V = -R * s j ∧
      ∀ X, HasNuclearBudget R X → inner ℝ (assemble u v s) V ≤ inner ℝ (assemble u v s) X := by
  have he : inner ℝ (assemble u v s) (rectAtom (u j) (v j)) = s j := by
    rw [assemble_inner_atom hv, real_inner_self_eq_norm_sq, hu.1]
    simp
  obtain ⟨hV,hopt⟩ := rectangular_oracle hR (assemble u v s) (hu.1 j) (hv.1 j)
    (fun a b ha hb => (spectralBound hu hv (hs j) hs hmax a b ha hb).trans_eq he.symm)
  exact ⟨hV, by rw [real_inner_smul_right, he], hopt⟩

/-- The zero matrix minimizes the zero objective at every nonnegative radius. -/
theorem zeroDirection {R : ℝ} (hR : 0 ≤ R) :
    HasNuclearBudget R (0 : EuclideanSpace ℝ (ι × κ)) ∧
      ∀ X : EuclideanSpace ℝ (ι × κ), HasNuclearBudget R X → inner ℝ (0 : EuclideanSpace ℝ (ι × κ)) 0 ≤ inner ℝ 0 X := by
  refine ⟨⟨0,0,0,0,?_,?_,?_,?_,?_⟩,?_⟩ <;> simp [hR]

/-- Soft threshold at a nonnegative level. -/
def shrink (s : Fin n → ℝ) (θ : ℝ) (i : Fin n) : ℝ := max (s i - θ) 0

/-- A valid threshold always exists. It may be zero for feasible input. -/
theorem thresholdExists (hs : ∀ i, 0 ≤ s i) {R : ℝ} (hR : 0 ≤ R) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (∑ i, shrink s θ i) ≤ R ∧
      (θ = 0 ∨ (∑ i, shrink s θ i) = R) := by
  let f (θ : ℝ) := ∑ i, shrink s θ i
  by_cases h : f 0 ≤ R
  · exact ⟨0, le_rfl, h, Or.inl rfl⟩
  let b := ∑ i, s i
  have hb : 0 ≤ b := sum_nonneg fun i _ => hs i
  have hf : Continuous f :=
    continuous_finsetSum univ fun i _ => (continuous_const.sub continuous_id).max continuous_const
  have hz : f b = 0 := by
    apply sum_eq_zero
    intro i _
    have hle : s i ≤ b := single_le_sum (f := s) (fun j _ => hs j) (mem_univ i)
    exact max_eq_right (sub_nonpos.mpr hle)
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc' hb hf.continuousOn
    (show R ∈ Set.Icc (f b) (f 0) from ⟨hz.trans_le hR, (not_le.mp h).le⟩)
  exact ⟨θ, hθ.1, he.le, Or.inr he⟩

private theorem budgetBound (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    {θ R : ℝ} (hθ : 0 ≤ θ) (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, s i ≤ θ)
    {X : EuclideanSpace ℝ (ι × κ)} (hx : HasNuclearBudget R X) :
    inner ℝ (assemble u v s) X ≤ θ * R := by
  obtain ⟨m,d,a,b,hd,hm,ha,hb',rfl⟩ := hx
  rw [inner_sum, mul_comm θ]
  apply le_trans _ (mul_le_mul_of_nonneg_right hm hθ)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (spectralBound hu hv hθ hs hb _ _ (ha i) (hb' i)) (hd i)

/-- Shrinking each singular value by a common
threshold gives the Frobenius projection. The strengthened Pythagorean
inequality proves global optimality and uniqueness. -/
theorem nuclearProjection (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hs : ∀ i, 0 ≤ s i) {θ R : ℝ} (hθ : 0 ≤ θ) (hR : (∑ i, shrink s θ i) ≤ R)
    (he : θ = 0 ∨ (∑ i, shrink s θ i) = R) :
    let Y := assemble u v s
    let P := assemble u v (shrink s θ)
    HasNuclearBudget R P ∧ ∀ X, HasNuclearBudget R X →
      ‖Y - P‖ ^ 2 + ‖P - X‖ ^ 2 ≤ ‖Y - X‖ ^ 2 := by
  let t := shrink s θ
  let d := fun i => s i - t i
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (max_le (sub_le_self _ hθ) (hs i))
  have hb (i) : d i ≤ θ := sub_le_comm.mp (le_max_left (s i - θ) 0)
  have hsum : (∑ i, d i * t i) = θ * R := by
    calc
      _ = ∑ i, θ * t i := by
        apply sum_congr rfl
        intro i _
        by_cases h : s i ≤ θ
        · simp [t, shrink, max_eq_right (sub_nonpos.mpr h)]
        · dsimp [d, t, shrink]
          rw [max_eq_left (sub_nonneg.mpr (not_le.mp h).le)]
          ring
      _ = _ := by rw [← mul_sum]; rcases he with h|h
                  · simp [h]
                  · rw [← h]
  have hdiff : assemble u v s - assemble u v t = assemble u v d := by
    simp only [assemble, d, sub_smul, sum_sub_distrib]
  refine ⟨⟨n,t,u,v,fun i => le_max_right _ _,hR,hu.1,hv.1,rfl⟩,?_⟩
  intro X hx
  let Y := assemble u v s
  let P := assemble u v t
  have hi : 0 ≤ inner ℝ (Y - P) (P - X) := by
    change 0 ≤ inner ℝ (assemble u v s - assemble u v t) (assemble u v t - X)
    rw [hdiff, inner_sub_right, assemble_inner hu hv, hsum]
    exact sub_nonneg.mpr (budgetBound hu hv hθ hd hb hx)
  change ‖Y - P‖ ^ 2 + ‖P - X‖ ^ 2 ≤ ‖Y - X‖ ^ 2
  rw [show Y - X = (Y - P) + (P - X) by abel, norm_add_sq_real]
  linarith only [hi]

/-- The ordinary rectangular matrix corresponding to the Frobenius vector. -/
def asMatrix (X : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of (fun i j => X (i,j))

private theorem projectedMass (hu : Orthonormal ℝ u)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∑ i, ‖S.starProjection (u i)‖ ^ 2 ≤ (Module.finrank ℝ S : ℝ) := by
  let b := stdOrthonormalBasis ℝ S
  have h (i) : ‖S.starProjection (u i)‖ ^ 2 =
      ∑ j, inner ℝ (u i) (b j : EuclideanSpace ℝ ι) ^ 2 := by
    change ‖S.orthogonalProjectionOnto (u i)‖ ^ 2 = _
    rw [← b.sum_sq_inner_left]
    exact sum_congr rfl fun j _ => by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp_rw [h]
  rw [sum_comm]
  apply le_trans (b := ∑ _j : Fin (Module.finrank ℝ S), (1 : ℝ))
  · apply sum_le_sum
    intro j _
    have he : ‖(b j : EuclideanSpace ℝ ι)‖ = 1 := b.orthonormal.1 j
    simpa only [he, one_pow] using bessel hu (b j : EuclideanSpace ℝ ι)
  · simp

/-- Retain exactly the indexed singular directions, including any selected
ties. Zero singular values may be kept or omitted. -/
def keep (s : Fin n → ℝ) (J : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ J then s i else 0

omit [Fintype ι] in
private theorem keptRank (u : Fin n → EuclideanSpace ℝ ι)
    (v : Fin n → EuclideanSpace ℝ κ) (s : Fin n → ℝ) (J : Finset (Fin n)) :
    (asMatrix (assemble u v (keep s J))).rank ≤ J.card := by
  let A : Matrix ι J ℝ := Matrix.of fun i p => s p * u p i
  let B : Matrix J κ ℝ := Matrix.of fun p j => v p j
  have he : asMatrix (assemble u v (keep s J)) = A * B := by
    ext i j
    let f : EuclideanSpace ℝ (ι × κ) →ₗ[ℝ] ℝ :=
      PiLp.projₗ 2 (fun _ : ι × κ => ℝ) (i,j)
    change f (∑ p, keep s J p • rectAtom (u p) (v p)) = _
    rw [map_sum, Matrix.mul_apply]
    calc
      _ = ∑ p, if p ∈ J then (s p * u p i) * v p j else 0 := by
        apply sum_congr rfl
        intro p _
        rw [map_smul]
        change keep s J p * (u p i * v p j) = _
        by_cases hp : p ∈ J <;> simp [keep, hp, mul_assoc]
      _ = _ := by
        rw [sum_ite_mem, univ_inter, sum_subtype J (p := fun i => i ∈ J) (fun _ => Iff.rfl)]
        rfl
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp))

private theorem rankPairing (X : EuclideanSpace ℝ (ι × κ))
    (S : Submodule ℝ (EuclideanSpace ℝ ι))
    (hX : ∀ j, WithLp.toLp 2 ((asMatrix X).col j) ∈ S)
    (u : Fin n → EuclideanSpace ℝ ι) (v : Fin n → EuclideanSpace ℝ κ) (s : Fin n → ℝ) :
    inner ℝ (assemble u v s) X =
      inner ℝ (assemble (fun i => S.starProjection (u i)) v s) X := by
  rw [assemble, assemble, sum_inner, sum_inner]
  apply sum_congr rfl
  intro p _
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm X _, real_inner_comm X _,
    rectAtom_pairing, rectAtom_pairing, sum_comm, sum_comm (f := fun i j =>
      S.starProjection (u p) i * X (i,j) * v p j)]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, ← sum_mul]
  congr 1
  have h := (S.mem_orthogonal' _).mp (S.sub_starProjection_mem_orthogonal (u p)) _ (hX j)
  rw [inner_sub_left, sub_eq_zero, PiLp.inner_apply, PiLp.inner_apply] at h
  simpa only [Real.inner_apply, asMatrix, Matrix.col_apply, Matrix.of_apply, WithLp.ofLp_toLp]
    using h

private theorem weightedSelection (s w : Fin n → ℝ) (J : Finset (Fin n))
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hsum : ∑ i, w i ≤ (J.card : ℝ))
    {c : ℝ} (hc : 0 ≤ c) (hhi : ∀ i ∈ J, c ≤ s i ^ 2)
    (hlo : ∀ i ∉ J, s i ^ 2 ≤ c) :
    ∑ i, s i ^ 2 * w i ≤ ∑ i, s i * keep s J i := by
  let e (i : Fin n) : ℝ := if i ∈ J then 1 else 0
  have he : ∑ i, e i = J.card := by simp [e]
  have h (i) : s i ^ 2 * w i + c * e i ≤ s i * keep s J i + c * w i := by
    by_cases hi : i ∈ J
    · simp only [e, keep, ite_eq_left hi]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hhi i hi)) (sub_nonneg.mpr (hw' i))]
    · simp only [e, keep, ite_eq_right hi, mul_zero, zero_add, add_zero]
      exact mul_le_mul_of_nonneg_right (hlo i hi) (hw i)
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, he] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hsum hc]

/-- Keep the indices in J, the largest
singular values, and set the rest to zero. A cutoff c on squared singular
values encodes the ordering. Ties may be split arbitrarily. -/
theorem truncatedSVD (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (J : Finset (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (hhi : ∀ i ∈ J, c ≤ s i ^ 2) (hlo : ∀ i ∉ J, s i ^ 2 ≤ c) :
    let Y := assemble u v s
    let P := assemble u v (keep s J)
    (asMatrix P).rank ≤ J.card ∧ ∀ X, (asMatrix X).rank ≤ J.card → ‖Y - P‖ ≤ ‖Y - X‖ := by
  refine ⟨keptRank _ _ _ _, ?_⟩
  intro X hx
  let L := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let S := Submodule.map L.toLinearMap (Submodule.span ℝ (Set.range (asMatrix X).col))
  have hX (j) : WithLp.toLp 2 ((asMatrix X).col j) ∈ S :=
    Submodule.mem_map_of_mem (f := L.toLinearMap) (Submodule.subset_span (Set.mem_range_self j))
  have hS : Module.finrank ℝ S ≤ J.card := by
    rw [Matrix.rank_eq_finrank_span_cols] at hx
    exact (Submodule.finrank_map_le _ _).trans hx
  let w (i) := ‖S.starProjection (u i)‖ ^ 2
  have hw (i) : w i ≤ 1 := by
    have h := S.norm_starProjection_apply_le (u i)
    rw [hu.1] at h
    exact pow_le_one₀ (norm_nonneg _) h
  have hsum : ∑ i, w i ≤ (J.card : ℝ) := (projectedMass hu S).trans (by exact_mod_cast hS)
  let Y := assemble u v s
  let P := assemble u v (keep s J)
  let Z := assemble (fun i => S.starProjection (u i)) v s
  have hpair : inner ℝ Y X = inner ℝ Z X := rankPairing X S hX _ _ _
  have hZ : ‖Z‖ ^ 2 ≤ inner ℝ Y P := by
    rw [show ‖Z‖ ^ 2 = ∑ i, s i ^ 2 * w i from assemble_norm _ hv s,
      show inner ℝ Y P = ∑ i, s i * keep s J i from assemble_inner hu hv _ _]
    exact weightedSelection s w J (fun i => sq_nonneg _) hw hsum hc hhi hlo
  have hP : ‖P‖ ^ 2 = inner ℝ Y P := by
    rw [← real_inner_self_eq_norm_sq]
    unfold Y P
    rw [assemble_inner hu hv, assemble_inner hu hv]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ J <;> simp [keep,hi]
  have hz := sq_nonneg ‖Z - X‖
  rw [norm_sub_sq_real] at hz
  change ‖Y - P‖ ≤ ‖Y - X‖
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real]
  linarith only [hpair, hZ, hP, hz]

/-- On a matrix given by an SVD, LeanRegret's atomic
constraint is exactly the bound on the sum of singular values. Replacing
all singular values by ones gives a certificate for the converse. -/
theorem nuclearBudget_iff (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hs : ∀ i, 0 ≤ s i) (R : ℝ) :
    HasNuclearBudget R (assemble u v s) ↔ ∑ i, s i ≤ R := by
  constructor
  · intro hx
    have h := budgetBound hu hv zero_le_one (s := fun _ => 1)
      (fun _ => zero_le_one) (fun _ => le_rfl) hx
    simpa only [assemble_inner hu hv, one_mul] using h
  · intro h
    exact ⟨n, s, u, v, hs, h, hu.1, hv.1, rfl⟩

/-- The ordinary sorted top-k projection rule, also when
k is zero or at least the number of singular directions. -/
theorem topK (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hs : ∀ i, 0 ≤ s i) (horder : Antitone s) (k : ℕ) :
    let Y := assemble u v s
    let P := assemble u v (fun i => if i.val < k then s i else 0)
    (asMatrix P).rank ≤ k ∧ ∀ X, (asMatrix X).rank ≤ k → ‖Y - P‖ ≤ ‖Y - X‖ := by
  by_cases hk : k < n
  · let j : Fin n := ⟨k,hk⟩
    have hhi : ∀ i ∈ Iio j, s j ^ 2 ≤ s i ^ 2 := by
      intro i hi
      exact pow_le_pow_left₀ (hs j) (horder (mem_Iio.mp hi).le) 2
    have hlo : ∀ i ∉ Iio j, s i ^ 2 ≤ s j ^ 2 := by
      intro i hi
      exact pow_le_pow_left₀ (hs i) (horder (le_of_not_gt (mt mem_Iio.mpr hi))) 2
    have ht := truncatedSVD hu hv (Iio j) (sq_nonneg (s j)) hhi hlo
    have he : keep s (Iio j) = fun i => if i.val < k then s i else 0 := by
      funext i
      simp only [keep, mem_Iio]
      rfl
    rw [he, Fin.card_Iio] at ht
    exact ht
  · have hlo : ∀ i : Fin n, i.val < k :=
      fun i => lt_of_lt_of_le i.isLt (le_of_not_gt hk)
    have hp : (asMatrix (assemble u v s)).rank ≤ k := by
      have h := keptRank u v s univ
      have he : keep s univ = s := by ext i; simp [keep]
      rw [he, card_univ, Fintype.card_fin] at h
      exact h.trans (le_of_not_gt hk)
    simp only [hlo, ite_true, sub_self, norm_zero]
    exact ⟨hp, fun X _ => norm_nonneg _⟩

end LeanOptimization.Nuclear
