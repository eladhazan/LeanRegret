module

public import LeanOptimization.Adaptive.Benchmark

/-!
# Moore–Penrose inverse and trace bounds for singular metrics

The full-matrix AdaGrad benchmark uses solutions of H V = √A. For positive
semidefinite H and A this is equivalent to range(A) ⊆ range(H). Constructing
the unique Moore–Penrose inverse gives the same benchmark in terms of tr(H⁺ A),
including on the zero subspace.

Hazan, *Optimization for Machine Learning*, Propositions 6.1 and 6.2.
-/

@[expose] public section

set_option autoImplicit false

namespace LeanOptimization.Adaptive.PSD
open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {A B H S P Q : Matrix ι ι ℝ}

/-- Uniqueness follows from the symmetry of both products. -/
theorem pinv_unique (hp : IsMoorePenrose H P) (hq : IsMoorePenrose H Q) : P = Q := by
  have left : H * P = H * Q := calc
    _ = (H * Q) * (H * P) := by rw [← Matrix.mul_assoc, hq.1]
    _ = ((H * P) * (H * Q))ᴴ := by rw [conjTranspose_mul, hq.2.2.1.eq, hp.2.2.1.eq]
    _ = H * Q := by rw [← Matrix.mul_assoc, hp.1, hq.2.2.1.eq]
  have right : P * H = Q * H := calc
    _ = (P * H) * (Q * H) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc H, hq.1]
    _ = ((Q * H) * (P * H))ᴴ := by rw [conjTranspose_mul, hp.2.2.2.eq, hq.2.2.2.eq]
    _ = Q * H := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc H, hp.1, hq.2.2.2.eq]
  calc
    P = P * H * P := hp.2.1.symm
    _ = Q := by rw [right, Matrix.mul_assoc, left, ← Matrix.mul_assoc, hq.2.1]

/-- The unique Moore–Penrose inverse of a positive semidefinite matrix. -/
noncomputable def pinv (H : Matrix ι ι ℝ) (hH : H.PosSemidef) : Matrix ι ι ℝ :=
  (exists_pinv hH).choose

theorem pinv_spec (hH : H.PosSemidef) :
    IsMoorePenrose H (pinv H hH) ∧ (pinv H hH).PosSemidef :=
  (exists_pinv hH).choose_spec

variable [DecidableEq ι] {X : Matrix ι ι ℝ}

/-- Monotonicity in the Loewner order, including the
singular case. -/
theorem sqrt_mono (hb : 0 ≤ B) (hab : B ≤ A) : CFC.sqrt B ≤ CFC.sqrt A := by
  apply Matrix.le_iff.mpr
  refine psd_sqrt_mono (CFC.sqrt_nonneg B).posSemidef (CFC.sqrt_nonneg A).posSemidef ?_
  rw [CFC.sqrt_mul_sqrt_self A (hb.trans hab), CFC.sqrt_mul_sqrt_self B hb]
  exact Matrix.le_iff.mp hab

/-- The trace increment bound holds for any PSD generalized inverse X of √A. -/
theorem trace_increment_of_inverse (ha : 0 ≤ A) (hb : 0 ≤ B) (hab : B ≤ A)
    (hp : X.PosSemidef) (hpx : CFC.sqrt A * X * CFC.sqrt A = CFC.sqrt A) :
    2 * (CFC.sqrt (A - B)).trace + (X * B).trace ≤ 2 * (CFC.sqrt A).trace := by
  apply LeanOptimization.Adaptive.trace_increment (CFC.sqrt_nonneg A).posSemidef
    (CFC.sqrt_nonneg (A - B)).posSemidef hp hpx hb.posSemidef
  rw [CFC.sqrt_mul_sqrt_self A ha, CFC.sqrt_mul_sqrt_self (A-B) (sub_nonneg.mpr hab)]
  abel

/-- The constraint H V = S expresses range containment for S = √A.
The objective is tr(P A) whichever generalized inverse P is chosen. -/
theorem trace_budget_of_inverse (ha : 0 ≤ A) :
    let R := CFC.sqrt A
    let M := R.trace⁻¹ • R
    M.PosSemidef ∧ M.trace ≤ 1 ∧
    (∃ W : Matrix ι ι ℝ, M * W = R) ∧
    (∀ P, M * P * M = M → (P * A).trace = R.trace ^ 2) ∧
    ∀ H V P : Matrix ι ι ℝ, H.PosSemidef → H.trace ≤ 1 → H * V = R →
      H * P * H = H → R.trace ^ 2 ≤ (P * A).trace := by
  have hs := (CFC.sqrt_nonneg A).posSemidef
  obtain ⟨hm, ht, ⟨W, hw, hval⟩, hmin⟩ := LeanOptimization.Adaptive.trace_optimum hs
  refine ⟨hm, ht, ⟨W, hw⟩, ?_, ?_⟩
  · intro P hP
    have h := LeanOptimization.Adaptive.solved_cost hs hm hw hP
    rw [CFC.sqrt_mul_sqrt_self A ha] at h
    exact h.trans hval
  · intro H V P hH hT hV hP
    have h := LeanOptimization.Adaptive.solved_cost hs hH hV hP
    rw [CFC.sqrt_mul_sqrt_self A ha] at h
    exact (hmin H V hH hT hV).trans_eq h.symm

/-- The trace increment bound for the Moore–Penrose inverse of the root. -/
theorem trace_increment (hb : 0 ≤ B) (hab : B ≤ A) :
    2 * (CFC.sqrt (A - B)).trace +
      (pinv (CFC.sqrt A) (CFC.sqrt_nonneg A).posSemidef * B).trace ≤ 2 * (CFC.sqrt A).trace :=
  trace_increment_of_inverse (hb.trans hab) hb hab
    (pinv_spec (CFC.sqrt_nonneg A).posSemidef).2
    (pinv_spec (CFC.sqrt_nonneg A).posSemidef).1.1

private theorem range_sqrt_factor (ha : 0 ≤ A) (H : Matrix ι ι ℝ) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range H.mulVecLin ↔
      ∃ V, H * V = CFC.sqrt A := by
  simpa only [CFC.sqrt_mul_sqrt_self A ha] using
    (square_range_factor (H := H) (CFC.sqrt_nonneg A).posSemidef.isHermitian)

/-- Under a unit trace budget and range inclusion, the normalized square root
minimizes tr(H⁺ A). At A = 0 the formula gives the zero matrix. -/
theorem trace_optimum (ha : 0 ≤ A) :
    let R := CFC.sqrt A
    let M := R.trace⁻¹ • R
    ∃ hm : M.PosSemidef, M.trace ≤ 1 ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range M.mulVecLin ∧
      (pinv M hm * A).trace = R.trace ^ 2 ∧
      ∀ H : Matrix ι ι ℝ, ∀ hH : H.PosSemidef, H.trace ≤ 1 →
        LinearMap.range A.mulVecLin ≤ LinearMap.range H.mulVecLin →
        R.trace ^ 2 ≤ (pinv H hH * A).trace := by
  obtain ⟨hm, ht, hw, hv, hmin⟩ := trace_budget_of_inverse ha
  refine ⟨hm, ht, (range_sqrt_factor ha _).mpr hw, hv _ (pinv_spec hm).1.1, ?_⟩
  intro H hH htr hrange
  obtain ⟨V,hV⟩ := (range_sqrt_factor ha H).mp hrange
  exact hmin H V _ hH htr hV (pinv_spec hH).1.1

/-- Under any positive trace budget, the Moore–Penrose optimum is unique for
every nonzero positive semidefinite A, including matrices with a null space. -/
theorem optimal_trace_budget (ha : 0 ≤ A) {b : ℝ} (hb : 0 < b) :
    let R := CFC.sqrt A
    let M := (R.trace / b)⁻¹ • R
    ∃ hm : M.PosSemidef, M.trace ≤ b ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range M.mulVecLin ∧
      (pinv M hm * A).trace = R.trace ^ 2 / b ∧
      ∀ H : Matrix ι ι ℝ, ∀ hH : H.PosSemidef, H.trace ≤ b →
        LinearMap.range A.mulVecLin ≤ LinearMap.range H.mulVecLin →
        R.trace ^ 2 / b ≤ (pinv H hH * A).trace ∧
        (A ≠ 0 → (pinv H hH * A).trace = R.trace ^ 2 / b → H = M) := by
  have hs := (CFC.sqrt_nonneg A).posSemidef
  have hcost (H : Matrix ι ι ℝ) (hh : H.PosSemidef) (V : Matrix ι ι ℝ) (hv : H * V = CFC.sqrt A) :
      (pinv H hh * A).trace = (Vᴴ * H * V).trace := by
    simpa only [CFC.sqrt_mul_sqrt_self A ha] using solved_cost hs hh hv (pinv_spec hh).1.1
  obtain ⟨hm, ht, ⟨W, hw, hval⟩, hmin⟩ := trace_budget hs hb
  refine ⟨hm, ht, (range_sqrt_factor ha _).mpr ⟨W, hw⟩, (hcost _ hm W hw).trans hval, ?_⟩
  intro H hH htr hrange
  obtain ⟨V, hv⟩ := (range_sqrt_factor ha H).mp hrange
  rw [hcost H hH V hv]
  obtain ⟨hl, he⟩ := hmin H V hH htr hv
  refine ⟨hl, fun hn => he fun hz => hn ?_⟩
  simpa only [hz, zero_mul] using (CFC.sqrt_mul_sqrt_self A ha).symm

end LeanOptimization.Adaptive.PSD
