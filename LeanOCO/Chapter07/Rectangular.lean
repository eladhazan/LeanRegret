module

public import LeanOCO.Chapter07.MatrixLoss

/-!
# Linear optimization for rectangular matrix completion

The nuclear norm constraint is used in its atomic form: finite sums of
unit outer products with nonnegative coefficients of total mass at most k.
An SVD with sum of singular values at most k supplies such a decomposition.
A leading singular pair is specified by the variational maximum of uᵀ G v.
Neither the mask nor the data matrix has to be symmetric.
-/

@[expose] public section

namespace LeanOCO.Chapter07

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A rectangular outer product. -/
noncomputable def rectAtom (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p : ι × κ => u p.1 * v p.2)

/-- A decomposition into unit outer products of total weight at most k. -/
def HasNuclearBudget (k : ℝ) (X : EuclideanSpace ℝ (ι × κ)) : Prop :=
  ∃ (n : ℕ) (s : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ ι)
    (b : Fin n → EuclideanSpace ℝ κ),
    (∀ i, 0 ≤ s i) ∧ (∑ i, s i) ≤ k ∧ (∀ i, ‖a i‖ = 1) ∧
    (∀ i, ‖b i‖ = 1) ∧ X = ∑ i, s i • rectAtom (a i) (b i)

theorem rectAtom_pairing (G : EuclideanSpace ℝ (ι × κ))
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    inner ℝ G (rectAtom u v) = ∑ i, ∑ j, u i * G (i, j) * v j := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply]
  change G (i, j) * (u i * v j) = _
  ring

omit [Fintype ι] [Fintype κ] in
private theorem rectAtom_neg (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ) :
    rectAtom (-a) b = -rectAtom a b := by
  ext p
  change -(a p.1) * b p.2 = -(a p.1 * b p.2)
  rw [neg_mul]

/-- The rectangular oracle in §7.3.1. A single leading singular pair
minimizes the linear objective against every admissible decomposition. -/
theorem rectangular_oracle {k : ℝ} (hk : 0 ≤ k) (G : EuclideanSpace ℝ (ι × κ))
    {u : EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ κ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hmax : ∀ a b, ‖a‖ = 1 → ‖b‖ = 1 →
      inner ℝ G (rectAtom a b) ≤ inner ℝ G (rectAtom u v)) :
    HasNuclearBudget k ((-k) • rectAtom u v) ∧
      ∀ X, HasNuclearBudget k X → inner ℝ G ((-k) • rectAtom u v) ≤ inner ℝ G X := by
  have hlo (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ)
      (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      -(inner ℝ G (rectAtom u v)) ≤ inner ℝ G (rectAtom a b) := by
    have h := hmax (-a) b ((norm_neg _).trans ha) hb
    rw [rectAtom_neg, inner_neg_right] at h
    linarith only [h]
  constructor
  · refine ⟨1, fun _ => k, fun _ => -u, fun _ => v, fun _ => hk, by simp,
      fun _ => (norm_neg _).trans hu, fun _ => hv, ?_⟩
    simp [rectAtom_neg]
  · rintro X ⟨n, s, a, b, hs, hsum, ha, hb, rfl⟩
    have hpos : 0 ≤ inner ℝ G (rectAtom u v) := by linarith only [hlo u v hu hv]
    rw [real_inner_smul_right, inner_sum]
    calc
      (-k) * inner ℝ G (rectAtom u v) ≤ -(∑ i, s i) * inner ℝ G (rectAtom u v) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hsum) hpos
      _ = ∑ i, s i * (-(inner ℝ G (rectAtom u v))) := by
        rw [← Finset.sum_mul, neg_mul, mul_neg]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hlo _ _ (ha i) (hb i)) (hs i)

end LeanOCO.Chapter07
