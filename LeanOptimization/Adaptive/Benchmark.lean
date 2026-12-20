module

public import LeanOptimization.Adaptive.AdaGrad

/-!
# Fixed PSD metrics under a trace budget

The matrix optimization lemma from LeanOptML Chapter 6 applies to both
benchmarks of LeanOCO Chapter 5. A competitor must cover every active
direction, including when its matrix is singular. Both minima are attained.
-/

@[expose] public section

namespace LeanOptimization.Adaptive

open Matrix Finset

variable {ι : Type*} [Fintype ι]

section Full

variable {H P S V : Matrix ι ι ℝ} {g v : ℕ → ι → ℝ} {T : ℕ}

/-- For symmetric S and A = S², solving H V = S expresses the range condition. The
quadratic cost is exactly tr(H⁺ A) for any generalized inverse P of H. -/
theorem solved_cost_hermitian (hs : S.IsHermitian) (hh : H.PosSemidef)
    (hv : H * V = S) (hp : H * P * H = H) :
    (P * (S * S)).trace = (Vᴴ * H * V).trace := by
  have ht : Vᴴ * H = S := by
    simpa only [conjTranspose_mul, hh.1.eq, hs.eq]
      using congrArg (fun M : Matrix ι ι ℝ => Mᴴ) hv
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * S) S, ← Matrix.mul_assoc]
  calc
    _ = (Vᴴ * H * P * (H * V)).trace := by rw [ht, hv]
    _ = (Vᴴ * (H * P * H) * V).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp]

/-- For A = S², solving H V = S expresses the range condition. The
quadratic cost is exactly tr(H⁺ A) for any generalized inverse P of H. -/
theorem solved_cost (hs : S.PosSemidef) (hh : H.PosSemidef)
    (hv : H * V = S) (hp : H * P * H = H) :
    (P * (S * S)).trace = (Vᴴ * H * V).trace :=
  solved_cost_hermitian hs.isHermitian hh hv hp

/-- Complete the square in the metric H. The gap is the squared Frobenius norm
of √H (V - c I), so equality determines H up to scale even when H is singular. -/
theorem trace_solve_gap (hs : S.IsHermitian) (hh : H.PosSemidef) (hv : H * V = S) (c : ℝ) :
    2 * c * S.trace ≤ (Vᴴ * H * V).trace + c ^ 2 * H.trace ∧
    (2 * c * S.trace = (Vᴴ * H * V).trace + c ^ 2 * H.trace ↔ S = c • H) := by
  classical
  let D := V - c • (1 : Matrix ι ι ℝ)
  have ht : Vᴴ * H = S := by
    simpa only [conjTranspose_mul, hh.1.eq, hs.eq] using congrArg Matrix.conjTranspose hv
  have he : (Dᴴ * H * D).trace = (Vᴴ * H * V).trace + c ^ 2 * H.trace - 2 * c * S.trace := by
    unfold D
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one,
      sub_mul, Matrix.smul_mul, one_mul, mul_sub, sub_mul, sub_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, hv, ht, trace_sub, trace_smul,
      smul_eq_mul]
    ring
  refine ⟨sub_nonneg.mp (he ▸ (hh.conjTranspose_mul_mul_same D).trace_nonneg), ?_⟩
  have hz : (Dᴴ * H * D).trace = 0 ↔ H * D = 0 := by
    obtain ⟨R, hr, hsq⟩ := exists_psd_sqrt hh
    have hd : Rᴴ * R = H := by rw [hr.1.eq, hsq]
    rw [← hd, conjTranspose_mul_self_mul_eq_zero,
      ← trace_conjTranspose_mul_self_eq_zero_iff (A := R * D), conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [eq_comm, ← sub_eq_zero, ← he, hz]
  unfold D
  rw [mul_sub, hv, Matrix.mul_smul, mul_one, sub_eq_zero]

/-- With any positive budget b the normalized root is optimal. When S is
nonzero this optimizer is unique, including on a proper subspace. -/
theorem trace_budget (hs : S.PosSemidef) {b : ℝ} (hb : 0 < b) :
    let M := (S.trace / b)⁻¹ • S
    M.PosSemidef ∧ M.trace ≤ b ∧
    (∃ W : Matrix ι ι ℝ, M * W = S ∧ (Wᴴ * M * W).trace = S.trace ^ 2 / b) ∧
    ∀ H V : Matrix ι ι ℝ, H.PosSemidef → H.trace ≤ b → H * V = S →
      S.trace ^ 2 / b ≤ (Vᴴ * H * V).trace ∧
      (S ≠ 0 → (Vᴴ * H * V).trace = S.trace ^ 2 / b → H = M) := by
  classical
  let c := S.trace / b
  have hcb : c * b = S.trace := div_mul_cancel₀ _ hb.ne'
  have hcost : c * S.trace = S.trace ^ 2 / b := by unfold c; rw [div_mul_eq_mul_div, sq]
  have hz (h : c = 0) : S = 0 := hs.trace_eq_zero_iff.mp (by rw [← hcb, h, zero_mul])
  refine ⟨hs.smul (inv_nonneg.mpr (div_nonneg hs.trace_nonneg hb.le)), ?_, ?_, ?_⟩
  · change (c⁻¹ • S).trace ≤ b
    rw [trace_smul, smul_eq_mul]
    by_cases h : c = 0
    · simp [h, hb.le]
    rw [← hcb, inv_mul_cancel_left₀ h]
  · let W : Matrix ι ι ℝ := c • 1
    have hw : (c⁻¹ • S) * W = S := by
      unfold W
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one]
      by_cases h : c = 0
      · simp [hz h]
      exact inv_smul_smul₀ h S
    refine ⟨W, hw, ?_⟩
    change (Wᴴ * (c⁻¹ • S) * W).trace = _
    rw [Matrix.mul_assoc, hw]
    unfold W
    rw [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul, one_mul,
      trace_smul, smul_eq_mul, hcost]
  · intro H V hh ht hv
    obtain ⟨hl, he⟩ := trace_solve_gap hs.isHermitian hh hv c
    have hsq : c ^ 2 * b = c * S.trace := by rw [sq, mul_assoc, hcb]
    have htr := (mul_le_mul_of_nonneg_left ht (sq_nonneg c)).trans_eq hsq
    refine ⟨by linarith only [hl, htr, hcost], ?_⟩
    intro hn heq
    have he' := he.mp (by linarith only [hl, htr, hcost, heq])
    exact (inv_smul_smul₀ (show c ≠ 0 from mt hz hn) H).symm.trans (congrArg (c⁻¹ • ·) he'.symm)

/-- Proposition 6.2. The normalized root attains the minimum, whose
value is tr(S)². If S = 0 then Lean's total inverse gives the zero optimizer. -/
theorem trace_optimum (hs : S.PosSemidef) :
    let M := (S.trace)⁻¹ • S
    M.PosSemidef ∧ M.trace ≤ 1 ∧
    (∃ W : Matrix ι ι ℝ, M * W = S ∧ (Wᴴ * M * W).trace = S.trace ^ 2) ∧
    ∀ H V : Matrix ι ι ℝ, H.PosSemidef → H.trace ≤ 1 → H * V = S →
      S.trace ^ 2 ≤ (Vᴴ * H * V).trace := by
  obtain ⟨hm, ht, hw, hmin⟩ := trace_budget hs zero_lt_one
  simp only [div_one] at hm ht hw hmin
  exact ⟨hm, ht, hw, fun H V hh htr hv => (hmin H V hh htr hv).1⟩

/-- Covariance under a linear transformation. -/
private theorem sum_outer_mulVec (M : Matrix ι ι ℝ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ t ∈ range T, vecMulVec (M *ᵥ g t) (M *ᵥ g t)) =
      M * (∑ t ∈ range T, vecMulVec (g t) (g t)) * Mᴴ := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_conjTranspose, star_trivial]

/-- A matrix kills the root precisely when it kills all the gradients. -/
theorem annihilates_iff (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) (Q : Matrix ι ι ℝ) :
    Q * S = 0 ↔ ∀ t < T, Q *ᵥ g t = 0 := by
  have h : (∑ t ∈ range T, (Q *ᵥ g t) ⬝ᵥ (Q *ᵥ g t)) = ((Q * S)ᴴ * (Q * S)).trace := by
    simp_rw [← trace_vecMulVec]
    rw [← trace_sum, sum_outer_mulVec, ← hsq, trace_mul_comm (Q * S)ᴴ,
      conjTranspose_mul, hs.1.eq]
    simp only [Matrix.mul_assoc]
  have hnn (t : ℕ) (_ : t ∈ range T) : 0 ≤ (Q *ᵥ g t) ⬝ᵥ (Q *ᵥ g t) :=
    sum_nonneg (fun _ _ => mul_self_nonneg _)
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, ← h, sum_eq_zero_iff_of_nonneg hnn]
  simp only [mem_range, dotProduct_self_eq_zero]

/-- Any solve against the root yields solves against every gradient, and conversely.
The scalar cost is the same in either representation. -/
theorem solve_root_iff (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t))
    (hh : H.PosSemidef) (z : ℝ) :
    (∃ V, H * V = S ∧ (Vᴴ * H * V).trace = z) ↔
      ∃ v : ℕ → ι → ℝ, (∀ t < T, H *ᵥ v t = g t) ∧ (∑ t ∈ range T, g t ⬝ᵥ v t) = z := by
  classical
  obtain ⟨P, _, hp⟩ := exists_psd_inverse hh
  have hcost (v : ℕ → ι → ℝ) (hv : ∀ t < T, H *ᵥ v t = g t) :
      (P * (S * S)).trace = ∑ t ∈ range T, g t ⬝ᵥ v t := by
    rw [hsq, Finset.mul_sum, trace_sum]
    exact sum_congr rfl fun t ht => trace_cost_eq hh hp (hv t (mem_range.mp ht))
  let Q := 1 - H * P
  have hq : Q * H = 0 := by unfold Q; rw [sub_mul, one_mul, hp, sub_self]
  constructor
  · rintro ⟨V, hv, rfl⟩
    have hv' (t : ℕ) (ht : t < T) : H *ᵥ P *ᵥ g t = g t := by
      have h := (annihilates_iff hs hsq Q).mp (by rw [← hv, ← Matrix.mul_assoc, hq, zero_mul]) t ht
      unfold Q at h
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at h
      rw [mulVec_mulVec, ← h]
    exact ⟨_, hv', (hcost _ hv').symm.trans (solved_cost hs hh hv hp)⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : H * (P * S) = S := by
      have h := (annihilates_iff hs hsq Q).mpr (fun t ht => by
        rw [← hv t ht, mulVec_mulVec, hq, zero_mulVec])
      unfold Q at h
      rw [sub_mul, one_mul, sub_eq_zero, Matrix.mul_assoc] at h
      exact h.symm
    exact ⟨_, hv', (solved_cost hs hh hv' hp).symm.trans (hcost v hv)⟩

/-- The root can itself be used as a metric, even before normalization. -/
theorem exists_full_solve (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    ∃ v : ℕ → ι → ℝ, (∀ t < T, S *ᵥ v t = g t) ∧
      (∑ t ∈ range T, g t ⬝ᵥ v t) = S.trace := by
  classical
  exact (solve_root_iff hs hsq hs _).mp ⟨1, by simp, by simp⟩

/-- Feasible cumulative dual costs for a fixed positive semidefinite
metric with trace at most one. -/
def fullDualCosts (g : ℕ → ι → ℝ) (T : ℕ) : Set ℝ :=
  {z | ∃ H : Matrix ι ι ℝ, H.PosSemidef ∧ H.trace ≤ 1 ∧
    ∃ v : ℕ → ι → ℝ, (∀ t < T, H *ᵥ v t = g t) ∧ (∑ t ∈ range T, g t ⬝ᵥ v t) = z}

/-- Lemma 5.11 and Corollary 5.17, full-matrix case. The minimum
is attained even if S has a null space. -/
theorem full_cost_minimum (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    IsLeast (fullDualCosts g T) (S.trace ^ 2) := by
  obtain ⟨hm, ht, hv, hleast⟩ := trace_optimum hs
  refine ⟨⟨_, hm, ht, (solve_root_iff hs hsq hm _).mp hv⟩, ?_⟩
  rintro z ⟨H, hh, htr, h⟩
  obtain ⟨V, hv, rfl⟩ := (solve_root_iff hs hsq hh z).mpr h
  exact hleast H V hh htr hv

/-- The square-root formulation of Lemma 5.11. -/
theorem full_trace_eq_sqrt_min (hs : S.PosSemidef)
    (hsq : S * S = ∑ t ∈ range T, vecMulVec (g t) (g t)) :
    Real.sqrt (sInf (fullDualCosts g T)) = S.trace := by
  rw [(full_cost_minimum hs hsq).csInf_eq, Real.sqrt_sq hs.trace_nonneg]

end Full

section Diagonal

/-- Every active coordinate has positive weight. -/
def DiagCovers (a h : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ h i) ∧ (∀ i, 0 < a i → 0 < h i)

/-- The trace of the square root of the diagonal part. -/
noncomputable def diagOptTrace (a : ι → ℝ) : ℝ := ∑ i, Real.sqrt (a i)

/-- The pairing with the diagonal pseudoinverse. On the admissible set
the only zero denominators occur at zero numerators. -/
noncomputable def diagDualCost (a h : ι → ℝ) : ℝ := ∑ i, a i / h i

/-- The diagonal optimizer with trace budget one. All weights vanish
if no coordinate is active. -/
noncomputable def diagOptWeights (a : ι → ℝ) : ι → ℝ :=
  fun i => Real.sqrt (a i) / diagOptTrace a

variable {a h : ι → ℝ}

theorem diagOptTrace_nonneg (a : ι → ℝ) : 0 ≤ diagOptTrace a :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem diagOptWeights_feasible (a : ι → ℝ) :
    DiagCovers a (diagOptWeights a) ∧ ∑ i, diagOptWeights a i ≤ 1 := by
  refine ⟨⟨fun i => div_nonneg (Real.sqrt_nonneg _) (diagOptTrace_nonneg a), ?_⟩, ?_⟩
  · intro i hi
    have hr := Real.sqrt_pos.mpr hi
    exact div_pos hr (lt_of_lt_of_le hr
      (single_le_sum (f := fun j => Real.sqrt (a j)) (fun _ _ => Real.sqrt_nonneg _) (mem_univ i)))
  · unfold diagOptWeights
    rw [← sum_div]
    exact div_self_le_one _

private theorem div_sqrt_eq_sqrt {z : ℝ} (hz : 0 ≤ z) : z / Real.sqrt z = Real.sqrt z := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  rw [div_eq_iff (Real.sqrt_pos.mpr hz).ne', ← pow_two, Real.sq_sqrt hz.le]

theorem diagOptWeights_cost (ha : ∀ i, 0 ≤ a i) :
    diagDualCost a (diagOptWeights a) = diagOptTrace a ^ 2 := by
  calc
    _ = ∑ i, Real.sqrt (a i) * diagOptTrace a := by
      apply sum_congr rfl
      intro i _
      unfold diagOptWeights
      rw [div_div_eq_mul_div, mul_div_right_comm, div_sqrt_eq_sqrt (ha i)]
    _ = _ := by rw [← sum_mul, pow_two]; rfl

/-- Embed the scalar competitors as diagonal matrices and apply the same trace optimum. -/
theorem diag_lower (ha : ∀ i, 0 ≤ a i) (hc : DiagCovers a h) (ht : ∑ i, h i ≤ 1) :
    diagOptTrace a ^ 2 ≤ diagDualCost a h := by
  classical
  let r := fun i => Real.sqrt (a i)
  let v := fun i => r i / h i
  have hs : (diagonal r).PosSemidef := PosSemidef.diagonal (fun _ => Real.sqrt_nonneg _)
  have hh : (diagonal h).PosSemidef := PosSemidef.diagonal hc.1
  have hv : diagonal h * diagonal v = diagonal r := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases (ha i).eq_or_lt with hi | hi
    · simp [v, r, ← hi]
    · exact mul_div_cancel₀ _ (hc.2 i hi).ne'
  have h := (trace_optimum hs).2.2.2 _ _ hh (by rw [trace_diagonal]; exact ht) hv
  rw [trace_diagonal, Matrix.mul_assoc, hv, diagonal_conjTranspose, star_trivial,
    diagonal_mul_diagonal, trace_diagonal] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  change r i / _ * r i = _
  rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt (ha i)]

/-- Diagonal of the cumulative gradient Gram matrix. -/
noncomputable def diagCumulative (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) : ℝ :=
  ∑ t ∈ range T, g t i ^ 2

/-- Sum of squared dual costs computed with one fixed metric. -/
noncomputable def diagFixedCost (g : ℕ → ι → ℝ) (T : ℕ) (h : ι → ℝ) : ℝ :=
  ∑ t ∈ range T, ∑ i, g t i ^ 2 / h i

/-- Metrics with trace at most one. This permits inactive
coordinates to have zero weight. -/
def diagComparators (g : ℕ → ι → ℝ) (T : ℕ) : Set (ι → ℝ) :=
  {h | DiagCovers (diagCumulative g T) h ∧ ∑ i, h i ≤ 1}

/-- The minimum over the fixed diagonal competitors in Lemma 5.11. -/
noncomputable def diagFixedMinimum (g : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  sInf (diagFixedCost g T '' diagComparators g T)

variable (g : ℕ → ι → ℝ) (T : ℕ)

omit [Fintype ι] in
theorem diagCumulative_nonneg (i : ι) : 0 ≤ diagCumulative g T i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem diagFixedCost_eq (h : ι → ℝ) :
    diagFixedCost g T h = diagDualCost (diagCumulative g T) h := by
  simp only [diagFixedCost, diagDualCost, diagCumulative, sum_div]
  rw [sum_comm]

/-- Lemma 5.11, with attainment at the normalized diagonal square root. -/
theorem diagFixedCost_least :
    IsLeast (diagFixedCost g T '' diagComparators g T) (diagTrace g T ^ 2) := by
  have ha := diagCumulative_nonneg g T
  refine ⟨⟨diagOptWeights (diagCumulative g T), diagOptWeights_feasible _, ?_⟩, ?_⟩
  · rw [diagFixedCost_eq, diagOptWeights_cost ha]
    rfl
  · rintro _ ⟨h, hh, rfl⟩
    rw [diagFixedCost_eq]
    exact diag_lower ha hh.1 hh.2

/-- Corollary 5.17, including the case of zero total energy. -/
theorem sqrt_diagFixedMinimum :
    Real.sqrt (diagFixedMinimum g T) = diagTrace g T := by
  rw [diagFixedMinimum, (diagFixedCost_least g T).csInf_eq]
  exact Real.sqrt_sq (diagOptTrace_nonneg (diagCumulative g T))

end Diagonal

section Existence

variable {K : Set (ι → ℝ)} {a : ι → ℝ}

/-- On compact feasible sets one sequence of full-matrix updates works for every horizon.
All choices can be singular, including the metric after a zero gradient. -/
theorem exists_full_run (hc : IsCompact K) (ha : a ∈ K) (η : ℝ) (g : ℕ → ι → ℝ) :
    ∃ x S v, x 0 = a ∧ ∀ T, IsFullRun K η T x g S v := by
  have hm (t : ℕ) :
      ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ S * S = ∑ s ∈ range t, vecMulVec (g s) (g s) := by
    apply exists_psd_sqrt
    apply posSemidef_sum
    intro s _
    simpa using posSemidef_vecMulVec_self_star (g s)
  choose S hs he using hm
  have hv (t : ℕ) : ∃ v, S (t+1) *ᵥ v = g t := by
    obtain ⟨w, hw, _⟩ := exists_full_solve (hs (t+1)) (he (t+1))
    exact ⟨w t, hw t (Nat.lt_succ_self t)⟩
  choose v hv using hv
  choose proj hp using exists_weightedProjection hc ⟨a, ha⟩
  let x : ℕ → ι → ℝ := Nat.rec a fun t b => proj (S (t+1)) (b - η • v t)
  exact ⟨x, S, v, rfl, fun _ => ⟨ha, fun t _ => hs t, fun t _ => he t,
    fun t _ => hv t, fun t _ => hp _ _⟩⟩

/-- Compactness suffices for the same all-horizons existence result in diagonal geometry. -/
theorem exists_diag_run (hc : IsCompact K) (ha : a ∈ K) (η : ℝ) (g : ℕ → ι → ℝ) :
    ∃ x, x 0 = a ∧ ∀ T, IsDiagRun K η T x g := by
  classical
  choose proj hp using exists_weightedProjection hc ⟨a, ha⟩
  let x : ℕ → ι → ℝ := Nat.rec a fun t b => proj (diagonal (diagScale g (t+1))) (diagStep η g t b)
  have h (t : ℕ) : IsWeightedProjection K (diagonal (diagScale g (t+1)))
      (diagStep η g t (x t)) (x (t+1)) := hp _ _
  refine ⟨x, rfl, fun T => ⟨?_, ?_⟩⟩
  · rintro (_ | t) _
    · exact ha
    · exact (h t).mem
  · intro t _ u hu
    simpa only [diagonal_energy] using (h t).minimizes u hu

end Existence

end LeanOptimization.Adaptive
