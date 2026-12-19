module

public import LeanOptML.Sensing

/-!
# From a sparse lower bound to noise stability

Only the lower side of the restricted isometry estimate is needed. A
greedy signed-coordinate argument extends it to all vectors in the
one-norm cone. In particular, bounded columns allow us to estimate the
error of each greedy step independently of the ambient dimension.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {T k : ℕ} {A : Fin T → ι → ℝ}

/-- The lower half of restricted isometry for the matrix scaled by 1/√T. -/
def SparseGain (A : Fin T → ι → ℝ) (s : ℕ) : Prop :=
  ∀ J : Finset ι, J.card ≤ s → ∀ u : ι → ℝ, (∀ i, i ∉ J → u i = 0) →
    (T : ℝ) / 2 * (∑ i, u i ^ 2) ≤ ∑ t, predict (A t) u ^ 2

private noncomputable def defect (A : Fin T → ι → ℝ) (v : ι → ℝ) : ℝ :=
  (T : ℝ) / 2 * (∑ i, v i ^ 2) - ∑ t, predict (A t) v ^ 2

private noncomputable def score (A : Fin T → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  (T : ℝ) * v i - 2 * ∑ t, predict (A t) v * A t i

private theorem score_eval (A : Fin T → ι → ℝ) (v w : ι → ℝ) :
    predict (score A v) w =
      T * (∑ i, v i * w i) - 2 * ∑ t, predict (A t) v * predict (A t) w := by
  have he : (∑ i, (∑ t, predict (A t) v * A t i) * w i) =
      ∑ t, predict (A t) v * predict (A t) w := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [show predict (A t) w = ∑ i, A t i * w i from rfl, mul_sum]
    simp only [mul_assoc]
  rw [← he, mul_sum, mul_sum]
  change (∑ i, score A v i * w i) = _
  simp only [score, sub_mul, sum_sub_distrib, mul_assoc]

private theorem sq_pair {β : Type*} [Fintype β] (v w : β → ℝ) :
    (∑ i, (v i + w i)^2) =
      (∑ i, v i ^ 2) + 2 * (∑ i, v i * w i) + ∑ i, w i ^ 2 := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem defect_add (A : Fin T → ι → ℝ) (v w : ι → ℝ) :
    defect A (v + w) = defect A v + defect A w + predict (score A v) w := by
  have hp (t : Fin T) : predict (A t) (v + w) = predict (A t) v + predict (A t) w := by
    simp only [predict, Pi.add_apply, mul_add, sum_add_distrib]
  rw [score_eval]
  unfold defect
  simp only [Pi.add_apply, hp]
  rw [sq_pair v w, sq_pair (fun t => predict (A t) v) (fun t => predict (A t) w)]
  ring

private theorem defect_smul (A : Fin T → ι → ℝ) (r : ℝ) (v : ι → ℝ) :
    defect A (r • v) = r^2 * defect A v := by
  have hp (t : Fin T) : predict (A t) (r • v) = r * predict (A t) v := by
    unfold predict
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [defect, Pi.smul_apply, smul_eq_mul, hp, mul_pow, ← mul_sum]
  ring

/-- At the coordinate of largest absolute score, the appropriate signed
atom contributes at least the cross term of the original vector. -/
private theorem atom [Nonempty ι] (hb : ∀ t i, |A t i| ≤ 1) (u v : ι → ℝ) :
    ∃ (i : ι) (b : ι → ℝ), (∀ j, j ≠ i → b j = 0) ∧
      defect A (v + u) ≤ defect A (v + b) + (defect A u + T * mass univ u ^ 2) := by
  let g := score A v
  let M := mass univ u
  have hM : 0 ≤ M := mass_nonneg _ _
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => |g j|) univ_nonempty
  let c := if 0 ≤ g i then M else -M
  have hc : |c| = M := by
    unfold c
    split <;> simp [abs_of_nonneg hM]
  have hs : g i * c = |g i| * M := by
    unfold c
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (not_le.mp h), neg_mul, mul_neg]
  let b := fun j => if j = i then c else 0
  have hpred (r : ι → ℝ) : predict r b = r i * c := by simp [predict, b, mul_ite]
  have hcros : predict g u ≤ predict g b := by
    rw [hpred, hs]
    change (∑ j, g j * u j) ≤ |g i| * ∑ j, |u j|
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hi j (mem_univ _)) (abs_nonneg _)
  have he : (∑ t, predict (A t) b ^ 2) ≤ T * M ^ 2 := by
    calc
      _ ≤ ∑ _t : Fin T, M^2 := by
        apply sum_le_sum
        intro t _
        rw [hpred, sq_le_sq, abs_mul, hc, abs_of_nonneg hM]
        exact (mul_le_mul_of_nonneg_right (hb t i) hM).trans_eq (one_mul M)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hdef : -(T * M^2) ≤ defect A b := by
    unfold defect
    have hpos : 0 ≤ (T : ℝ) / 2 * ∑ j, b j ^ 2 := by positivity
    linarith only [he, hpos]
  refine ⟨i, b, fun j hj => ite_eq_right hj, ?_⟩
  rw [defect_add, defect_add]
  change defect A v + defect A u + predict g u ≤
    defect A v + defect A b + predict g b + (defect A u + T * M^2)
  linarith only [hcros, hdef]

private theorem sparse_extension [Nonempty ι] {r : ℕ} (hb : ∀ t i, |A t i| ≤ 1)
    (hg : SparseGain A r) (u : ι → ℝ) (s : ℕ) (J : Finset ι) (y : ι → ℝ)
    (hc : J.card + s ≤ r) (hy : ∀ i, i ∉ J → y i = 0) :
    defect A (y + (s : ℝ) • u) ≤ (s : ℝ) * (defect A u + T * mass univ u ^ 2) := by
  induction s generalizing J y with
  | zero =>
    rw [Nat.cast_zero, zero_smul, add_zero, zero_mul]
    exact sub_nonpos.mpr (hg J (by simpa using hc) y hy)
  | succ s ih =>
    obtain ⟨i, b, hbi, ha⟩ := atom hb u (y + (s : ℝ) • u)
    have hsize : (insert i J).card + s ≤ r := by
      have h := card_insert_le i J
      omega
    have hh : ∀ j, j ∉ insert i J → (y + b) j = 0 := by
      intro j hj
      rw [mem_insert, not_or] at hj
      rw [Pi.add_apply, hy j hj.2, hbi j hj.1, add_zero]
    have h := ih (insert i J) (y + b) hsize hh
    rw [add_right_comm y b] at h
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
    linarith only [ha, h]

/-- A lower sparse restricted isometry bound of order 16k + 1 gives
a gain of one quarter throughout the cone of errors. -/
theorem cone_of_sparse [Nonempty ι] (hk : 0 < k) (hb : ∀ t i, |A t i| ≤ 1)
    (hg : SparseGain A (16*k+1)) : ConeGain A k (1/4) := by
  intro J hJ u hu
  have hs := sparse_extension hb hg u (16*k+1) ∅ 0 (by simp) (by simp)
  rw [zero_add, defect_smul] at hs
  have haux : 16 * (k : ℝ) * defect A u ≤ T * mass univ u ^ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (16 * (k:ℝ) + 1))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hs
    linarith only [hs]
  have hm : mass univ u ^ 2 ≤ 4 * (k : ℝ) * (∑ i, u i ^ 2) := by
    have h := pow_le_pow_left₀ (mass_nonneg _ _) hu 2
    linarith only [h, mass_sq_le hJ u]
  have he := haux.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg T))
  unfold defect at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ))
  linarith only [he]

/-- Proposition 11.4 for any bounded design with the sparse lower estimate. -/
theorem stable_of_sparse [Nonempty ι] (hT : 0 < T) (hk : 0 < k)
    (hb : ∀ t i, |A t i| ≤ 1) (hg : SparseGain A (16*k+1)) :
    StableRecovery A k 4 := by
  have h := stable_of_gain hT (by norm_num : (0 : ℝ) < 1 / 4) (cone_of_sparse hk hb hg)
  have hroot : Real.sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hroot, show 2 / ((1:ℝ)/2) = 4 by norm_num] at h
  exact h

end LeanOptML.Chapter11
