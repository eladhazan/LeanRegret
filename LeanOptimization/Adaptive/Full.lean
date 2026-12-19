module

public import LeanOptimization.Adaptive.Metric
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Order

/-!
# Full-matrix AdaGrad

Adapted from LeanOCO Chapter 5 and LeanOptML Chapter 6. Here the trace
increment inequality directly certifies the energy of every solve.

Hazan, *Introduction to Online Convex Optimization*, §5.6, Lemma 5.15.
A rank-one update of the squared metric increases the metric itself in
the positive semidefinite order. The proof uses the eigenvectors of the
difference of the square roots. The roots can be singular and need not
commute.
-/

@[expose] public section

namespace LeanOptimization.Adaptive

open Matrix Finset
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι]

section Drift

variable {A B : Matrix ι ι ℝ} {d g : ι → ℝ} {D : ℝ}

/-- The full AdaGrad metric exists even for a singular Gram matrix. -/
theorem exists_psd_sqrt (ha : A.PosSemidef) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ S * S = A := by
  classical
  exact ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self _ ha.nonneg⟩

private theorem energy_square (ha : A.PosSemidef) (v : ι → ℝ) :
    energy (A * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  have he : Aᵀ = A := ha.isHermitian.isSymm
  rw [energy, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, he]

/-- Monotonicity of the positive semidefinite square root. If `B - A`
had a negative eigenvalue with eigenvector v, then `‖A v‖² > ‖B v‖²`,
contrary to the order of the squares. -/
theorem psd_sqrt_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : (B * B - A * A).PosSemidef) : (B - A).PosSemidef := by
  classical
  have h := hb.isHermitian.sub ha.isHermitian
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : ι → ℝ := (h.eigenvectorBasis i).ofLp
  let r := h.eigenvalues i
  change 0 ≤ r
  by_contra! hr
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).not.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have hvv : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr hv
  have he : B *ᵥ v - A *ᵥ v = r • v := by
    rw [← sub_mulVec]
    exact h.mulVec_eigenvectorBasis i
  have hav : A *ᵥ v = B *ᵥ v - r • v := by rw [← he, sub_sub_cancel]
  have hle : energy (A * A) v ≤ energy (B * B) v := by
    simpa only [energy, sub_mulVec, dotProduct_sub, sub_nonneg] using energy_nonneg hs v
  rw [energy_square ha, energy_square hb, hav] at hle
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (B *ᵥ v) v] at hle
  have hpos : 0 < r ^ 2 * (v ⬝ᵥ v) := mul_pos (sq_pos_of_ne_zero hr.ne) hvv
  have hneg : r * (v ⬝ᵥ (B *ᵥ v)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr.le (energy_nonneg hb v)
  linarith only [hle, hneg, hpos]

/-- Bound a positive semidefinite quadratic form by the trace times
the Euclidean norm squared, using Cauchy–Schwarz on the rows of its root. -/
theorem energy_le_trace (ha : A.PosSemidef) (d : ι → ℝ) :
    energy A d ≤ (d ⬝ᵥ d) * A.trace := by
  obtain ⟨S, hS, rfl⟩ := exists_psd_sqrt ha
  have hsymm : Sᵀ = S := hS.isHermitian.isSymm
  rw [energy_square hS, Matrix.trace, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (S i ⬝ᵥ d) * (S i ⬝ᵥ d) ≤ (d ⬝ᵥ d) * (S * S) i i
  rw [← sq, dotProduct_comm (S i), Matrix.mul_apply]
  have hentry (j : ι) : S j i = S i j := congrArg (fun M => M i j) hsymm
  simpa only [dotProduct, hentry, sq] using sum_mul_sq_le_sq_mul_sq univ d (S i)

/-- The single-round estimate behind the full-matrix part of Lemma 5.15. -/
theorem full_drift (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : B * B = A * A + vecMulVec g g) (hd : d ⬝ᵥ d ≤ D ^ 2) :
    energy B d - energy A d ≤ D ^ 2 * (B.trace - A.trace) := by
  have h : (B - A).PosSemidef := psd_sqrt_mono ha hb (by
    rw [hs, add_sub_cancel_left]
    simpa using posSemidef_vecMulVec_self_star g)
  have he := (energy_le_trace h d).trans (mul_le_mul_of_nonneg_right hd h.trace_nonneg)
  simpa only [energy, sub_mulVec, dotProduct_sub, trace_sub] using he

end Drift

section Increment

variable {S C P B : Matrix ι ι ℝ}

private theorem trace_sandwich (P M : Matrix ι ι ℝ) :
    (P * (M * M)).trace = (M * P * M).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * M) M, ← Matrix.mul_assoc]

/-- Proposition 6.1. Take S = √A, C = √(A-B) and P = S⁺. Any positive
semidefinite generalized inverse of S works, including in the singular case. -/
theorem trace_increment (hs : S.PosSemidef) (hc : C.PosSemidef)
    (hp : P.PosSemidef) (hsp : S * P * S = S)
    (hb : B.PosSemidef) (he : S * S - C * C = B) :
    2 * C.trace + (P * B).trace ≤ 2 * S.trace := by
  classical
  -- The kernel of S lies in the kernel of C.
  let R : Matrix ι ι ℝ := 1 - P * S
  have hsr : S * R = 0 := by
    unfold R
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, hsp, sub_self]
  have hcr : C * R = 0 := by
    have hz : Rᴴ * B * R = 0 - (C * R)ᴴ * (C * R) := by
      rw [← he, Matrix.mul_sub Rᴴ (S * S) (C * C), sub_mul, conjTranspose_mul, hc.1.eq]
      simp only [Matrix.mul_assoc, hsr, mul_zero]
    have hn := (hb.conjTranspose_mul_mul_same R).trace_nonneg
    rw [hz, trace_sub, trace_zero] at hn
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp
      (le_antisymm (sub_nonneg.mp hn) (posSemidef_conjTranspose_mul_self (C * R)).trace_nonneg)
  have hcps : C * P * S = C := by
    unfold R at hcr
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hcr
    exact hcr.symm
  have hspc : S * P * C = C := by
    have h := congrArg (fun M : Matrix ι ι ℝ => Mᴴ) hcps
    simpa only [conjTranspose_mul, hs.1.eq, hp.1.eq, hc.1.eq, Matrix.mul_assoc] using h
  have h := (hp.conjTranspose_mul_mul_same (S - C)).trace_nonneg
  rw [conjTranspose_sub, hs.1.eq, hc.1.eq, sub_mul, mul_sub, sub_mul, sub_mul,
    hsp, hspc, hcps, trace_sub, trace_sub, trace_sub] at h
  rw [← he, mul_sub, trace_sub, trace_sandwich, trace_sandwich, hsp]
  linarith only [h]

/-- A PSD generalized inverse can be formed from a spectral inverse by congruence. -/
theorem exists_psd_inverse (hs : S.PosSemidef) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ S * P * S = S := by
  classical
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hs.1.eigenvectorUnitary
  let d := hs.1.eigenvalues
  have hd : e (diagonal d) = S := hs.1.spectral_theorem.symm
  let b := fun i => (d i)⁻¹
  let J := e (diagonal b)
  have he : S * J * S = S := by
    have hh : diagonal d * diagonal b * diagonal d = diagonal d := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_inv_mul_cancel (d i)
    unfold J
    rw [← hd, ← map_mul, ← map_mul, hh]
  have ht : S * Jᴴ * S = S := by
    simpa only [conjTranspose_mul, hs.1.eq, Matrix.mul_assoc] using
      congrArg (fun M : Matrix ι ι ℝ => Mᴴ) he
  refine ⟨_, hs.conjTranspose_mul_mul_same J, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, he]

/-- The rank-one trace cost is independent of both solution choices. -/
theorem trace_cost_eq {g v : ι → ℝ} (hs : S.PosSemidef)
    (hp : S * P * S = S) (hv : S *ᵥ v = g) :
    (P * vecMulVec g g).trace = g ⬝ᵥ v := by
  rw [mul_vecMulVec, trace_vecMulVec, ← hv, weighted_symm hs, mulVec_mulVec,
    mulVec_mulVec, hp, dotProduct_comm]

/-- The energy certificate for a full-matrix update. -/
theorem full_energy {g v : ι → ℝ} (hs : S.PosSemidef) (hc : C.PosSemidef)
    (he : S * S = C * C + vecMulVec g g) (hv : S *ᵥ v = g) :
    g ⬝ᵥ v ≤ 2 * (S.trace - C.trace) := by
  obtain ⟨P, hp, hi⟩ := exists_psd_inverse hs
  have hb : (vecMulVec g g).PosSemidef := by simpa using posSemidef_vecMulVec_self_star g
  have h := trace_increment hs hc hp hi hb (by rw [he, add_sub_cancel_left])
  rw [trace_cost_eq hs hi hv] at h
  linarith only [h]

end Increment

/-- Algorithm 19, full variant. The square-root and solve equations allow
singular metrics, including the initial zero matrix. -/
structure IsFullRun (K : Set (ι → ℝ)) (η : ℝ) (T : ℕ) (x g : ℕ → ι → ℝ)
    (S : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) : Prop where
  start : x 0 ∈ K
  psd : ∀ t ≤ T, (S t).PosSemidef
  square : ∀ t ≤ T, S t * S t = ∑ s ∈ range t, vecMulVec (g s) (g s)
  solve : ∀ t < T, S (t+1) *ᵥ v t = g t
  project : ∀ t < T, IsWeightedProjection K (S (t+1)) (x t - η • v t) (x (t+1))

variable {K : Set (ι → ℝ)} {η D : ℝ} {T : ℕ} {x g v : ℕ → ι → ℝ}
variable {S : ℕ → Matrix ι ι ℝ} {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ}

theorem IsFullRun.mem (run : IsFullRun K η T x g S v) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t+1, ht => (run.project t ht).mem

theorem IsFullRun.initial (run : IsFullRun K η T x g S v) : S 0 = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [(run.psd 0 (Nat.zero_le T)).1.eq, run.square 0 (Nat.zero_le T)]
  simp

theorem IsFullRun.update (run : IsFullRun K η T x g S v) (t : ℕ) (ht : t < T) :
    S (t+1) * S (t+1) = S t * S t + vecMulVec (g t) (g t) := by
  rw [run.square (t+1) ht, run.square t ht.le, sum_range_succ]

theorem IsFullRun.toMetricRun (run : IsFullRun K η T x g S v) :
    IsMetricRun K η T x g S v :=
  ⟨run.start, run.psd, run.initial, run.solve, run.project⟩

theorem IsFullRun.energy_le (run : IsFullRun K η T x g S v) (t : ℕ) (ht : t < T) :
    g t ⬝ᵥ v t ≤ 2 * ((S (t+1)).trace - (S t).trace) :=
  full_energy (run.psd _ ht) (run.psd _ ht.le) (run.update t ht) (run.solve t ht)

/-- The full-matrix regret bound at any positive learning rate. -/
theorem IsFullRun.regret_le (run : IsFullRun K η T x g S v) (hK : Convex ℝ K)
    (hη : 0 < η) (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (η + D ^ 2 / (2 * η)) * (S T).trace := by
  apply run.toMetricRun.regret_le run.energy_le _ hK hη hu hsub
  intro t ht
  exact full_drift (run.psd _ ht.le) (run.psd _ ht) (run.update t ht)
    (hd _ (run.mem t ht.le) _ hu)

theorem IsFullRun.regret_le_tuned (run : IsFullRun K (D / Real.sqrt 2) T x g S v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ Real.sqrt 2 * D * (S T).trace := by
  refine (run.regret_le hK (by positivity) hd hu hsub).trans_eq ?_
  rw [tuned_coefficient hD]

theorem IsFullRun.regret_le_diameter (run : IsFullRun K D T x g S v)
    (hK : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D ^ 2) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + g t ⬝ᵥ (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * D * (S T).trace := by
  refine (run.regret_le hK hD hd hu hsub).trans_eq ?_
  rw [diameter_coefficient hD]

end LeanOptimization.Adaptive
