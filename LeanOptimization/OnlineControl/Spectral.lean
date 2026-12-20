module

public import LeanOptimization.SecondOrder.OnlineRun
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hilbert matrix decay by successive rank-one corrections

Hazan and Singh, *Introduction to Online Control*, Theorem 11.1.
The argument specializes the displacement idea of Beckermann and Townsend
to dyadic scales. Indices in the matrix start at zero.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Spectral

open Finset Matrix
noncomputable section
variable {T m n k : ℕ}

def H (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j => 1 / ((i.val : ℝ) + j.val + 1)

private def w : ℕ → ℝ
  | 0 => 1
  | i + 1 => w i * (2 * i + 1) / (2 * (i + 1))

private theorem w_pos (i : ℕ) : 0 < w i := by
  induction i with
  | zero => rw [w]; norm_num
  | succ i ih => rw [w]; positivity

private theorem partial_sum (n : ℕ) :
    ∑ j ∈ range n, w j = 2 * n * w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, w]
    field_simp

private theorem row (i : Fin T) :
    (∑ j : Fin T, H T i j * w j.val) ≤ 4 * w i.val := by
  let f (j : ℕ) := 1 / ((i.val : ℝ) + j + 1) * w j
  change ∑ j : Fin T, f j.val ≤ _
  rw [Fin.sum_univ_eq_sum_range, ← sum_range_add_sum_Ico f (Nat.le_of_lt i.isLt)]
  have head : ∑ j ∈ range i.val, f j ≤ 2 * w i.val := by
    calc
      _ ≤ ∑ j ∈ range i.val, w j / (i.val + 1 : ℝ) := by
        apply sum_le_sum
        intro j _
        unfold f
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (w_pos _).le (by positivity) (by linarith)
      _ ≤ _ := by
        rw [← sum_div, partial_sum, div_le_iff₀ (by positivity)]
        linarith only [w_pos i.val]
  have tail : ∑ j ∈ Ico i.val T, f j ≤ 2 * w i.val := by
    calc
      _ ≤ ∑ j ∈ Ico i.val T, (2 * w j - 2 * w (j+1)) := by
        apply sum_le_sum
        intro j _
        unfold f
        rw [one_div, inv_mul_eq_div]
        refine (div_le_div_of_nonneg_left (w_pos j).le
          (by positivity : (0 : ℝ) < j+1) (by linarith : (j:ℝ)+1 ≤ i.val+j+1)).trans ?_
        rw [w]
        apply le_of_eq
        field_simp
        ring
      _ ≤ _ := by
        have h := sum_Ico_sub (fun j => 2 * w j) (Nat.le_of_lt i.isLt)
        rw [sum_sub_distrib] at h ⊢
        linarith only [w_pos T, h]
  linarith only [head, tail]

private theorem H_pos (i j : Fin T) : 0 < H T i j := by
  simp only [H, of_apply]
  positivity

private theorem H_symm (i j : Fin T) : H T i j = H T j i := by
  simp [H, add_comm]

/-- Schur's test, with weights given by normalized central binomial coefficients. -/
theorem hilbert_square_bound (x : Fin T → ℝ) :
    ∑ i, ((H T *ᵥ x) i)^2 ≤ 16 * ∑ j, x j ^ 2 := by
  calc
    _ ≤ ∑ i : Fin T, ∑ j : Fin T,
        4 * (x j ^ 2 / w j.val) * (H T j i * w i.val) := by
      apply sum_le_sum
      intro i _
      change (∑ j, H T i j * x j)^2 ≤ _
      calc
        _ ≤ (∑ j, H T i j * w j.val) * (∑ j, H T i j * (x j ^ 2 / w j.val)) := by
          apply sum_sq_le_sum_mul_sum_of_sq_le_mul
          · exact fun j _ => mul_nonneg (H_pos _ _).le (w_pos _).le
          · exact fun j _ => mul_nonneg (H_pos _ _).le (div_nonneg (sq_nonneg _) (w_pos _).le)
          · intro j _
            have := w_pos j.val
            apply le_of_eq
            field_simp
        _ ≤ 4 * w i.val * (∑ j, H T i j * (x j ^ 2 / w j.val)) := by
          exact mul_le_mul_of_nonneg_right (row i)
            (sum_nonneg fun j _ => mul_nonneg (H_pos _ _).le
              (div_nonneg (sq_nonneg _) (w_pos _).le))
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          rw [H_symm i j]
          ring
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      have h := w_pos j.val
      refine (mul_le_mul_of_nonneg_left (row j)
        (by positivity : 0 ≤ 4 * (x j ^ 2 / w j.val))).trans ?_
      apply le_of_eq
      field_simp
      ring

private def z (i : Fin T) := 2 * (i.val : ℝ) + 1
private def a (j : ℕ) : ℝ := 2 * 4 ^ j
private def d (j : ℕ) (i : Fin T) := (z i - a j) / (z i + a j)
private def f (m : ℕ) (i : Fin T) := ∏ j ∈ range m, d j i

private theorem f_abs (hm : 2 * T ≤ 4^m) (i : Fin T) :
    |f m i| ≤ 1/3 := by
  let l := Nat.log 4 (2 * i.val + 1)
  have hlt : l < m := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hl : (4:ℝ)^l ≤ z i := by
    unfold z
    exact_mod_cast Nat.pow_log_le_self 4 (by omega : 2 * i.val + 1 ≠ 0)
  have hu : z i < (4:ℝ)^(l+1) := by
    unfold z
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) (2*i.val+1)
  have hz : 0 < z i := by unfold z; positivity
  have hb : ∀ j, 0 < a j := fun j => by unfold a; positivity
  have hbest : |d l i| ≤ 1/3 := by
    rw [d, abs_le]
    have h := hb l
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    rw [pow_succ] at hu
    unfold a
    constructor <;> linarith
  rw [f, ← prod_erase_mul _ _ (mem_range.mpr hlt), abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hbest
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro j _
  have := hb j
  rw [d, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith


private theorem step (i j : Fin T) (l : ℕ) :
    H T i j - d l i * H T i j * d l j =
      4 * a l / (z i + a l) / (z j + a l) := by
  have he : H T i j = 2 / (z i + z j) := by
    simp only [H, of_apply, z]
    field_simp
    ring
  rw [he, d, d]
  have hi : 0 < z i := by unfold z; positivity
  have hj : 0 < z j := by unfold z; positivity
  have ha : 0 < a l := by unfold a; positivity
  field_simp
  ring

private def V (T m n : ℕ) : Matrix (Fin n × Fin m) (Fin T) ℝ :=
  Matrix.of fun p i => f m i ^ p.1.val * f p.2.val i / (z i + a p.2.val)

private theorem factor (i j : Fin T) (m n : ℕ) :
    ∑ p, 4 * a p.2.val * V T m n p i * V T m n p j =
      H T i j - f m i ^ n * H T i j * f m j ^ n := by
  let g (r l : ℕ) := f m i ^ r * f l i * H T i j * f l j * f m j ^ r
  let u (r : ℕ) := f m i ^ r * H T i j * f m j ^ r
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ r : Fin n, (u r.val - u (r.val+1)) := by
      apply sum_congr rfl
      intro r _
      calc
        _ = ∑ l : Fin m, (g r.val l.val - g r.val (l.val+1)) := by
          apply sum_congr rfl
          intro l _
          have fs (x : Fin T) : f (l.val+1) x = f l.val x * d l.val x :=
            prod_range_succ _ _
          simp only [g, V, of_apply, fs]
          linear_combination -(f m i ^ r.val * f m j ^ r.val * f l.val i * f l.val j)
            * (step i j l.val)
        _ = _ := by
          rw [Fin.sum_univ_eq_sum_range (fun l => g r.val l - g r.val (l+1)),
            sum_range_sub']
          simp only [g, u, pow_succ, show ∀ x : Fin T, f 0 x = 1 by simp [f]]
          ring
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun r => u r - u (r+1)), sum_range_sub']
      simp [u]


private theorem shrink (hm : 2 * T ≤ 4^m) (n : ℕ) (x : Fin T → ℝ) :
    ∑ i, (f m i ^ n * x i)^2 ≤ (1/9 : ℝ)^n * ∑ i, x i ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow, pow_right_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (sq_nonneg _)
  have h := f_abs hm i
  nlinarith [abs_nonneg (f m i), sq_abs (f m i)]

private theorem residual (hm : 2 * T ≤ 4^m) (x : Fin T → ℝ)
    (hx : V T m n *ᵥ x = 0) :
    ∑ i, ((H T *ᵥ x) i)^2 ≤ (4 * (1/9 : ℝ)^n)^2 * ∑ i, x i ^ 2 := by
  let y (i : Fin T) := f m i ^ n * x i
  have hid (i : Fin T) : (H T *ᵥ x) i = f m i ^ n * (H T *ᵥ y) i := by
    have hzero : (∑ p, (4 * a p.2.val * V T m n p i) * (V T m n *ᵥ x) p) = 0 := by
      simp [hx]
    simp only [mulVec, dotProduct, mul_sum, ← mul_assoc] at hzero
    rw [sum_comm] at hzero
    simp only [← sum_mul, factor] at hzero
    apply sub_eq_zero.mp
    simp only [mulVec, dotProduct, mul_sum, ← sum_sub_distrib]
    refine Eq.trans ?_ hzero
    apply sum_congr rfl
    intro j _
    unfold y
    ring
  simp_rw [hid]
  refine (shrink hm n (H T *ᵥ y)).trans ?_
  have hh := (hilbert_square_bound y).trans
    (mul_le_mul_of_nonneg_left (shrink hm n x) (by norm_num : (0:ℝ) ≤ 16))
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (1/9:ℝ)^n)).trans ?_
  exact le_of_eq (by ring)

open Module
open scoped RealInnerProductSpace

private abbrev E (T : ℕ) := EuclideanSpace ℝ (Fin T)

/-- A finite-dimensional min-max bound using the kernel of a map with small codomain. -/
private theorem minmax {ι : Type} [Fintype ι] {δ : ℝ} (hδ : 0 ≤ δ)
    (A : E T →ₗ[ℝ] E T) (B : E T →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hk : Fintype.card ι ≤ k)
    (hb : ∀ x, B x = 0 → ‖A x‖ ^ 2 ≤ δ ^ 2 * ‖x‖ ^ 2) :
    A.singularValues k ≤ δ := by
  have hT : finrank ℝ (E T) = T := by simp [E]
  by_cases h : T ≤ k
  · rw [A.singularValues_of_finrank_le (hT.le.trans h)]
    exact hδ
  let S := A.isSymmetric_adjoint_comp_self
  let b := S.eigenvectorBasis hT
  let P : E T →ₗ[ℝ] (Fin (T-(k+1)) → ℝ) :=
    LinearMap.pi fun i => innerₗ (E T) (b ⟨i.val + (k+1), by omega⟩)
  have hdim : (B.prod P).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_prod, E]
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdim
  change (B x, P x) = (0, 0) at hx
  have hzero (i : Fin T) (hi : k < i.val) : ⟪b i, x⟫ = 0 := by
    have ht := congrFun (congrArg Prod.snd hx) ⟨i.val-(k+1), by omega⟩
    change ⟪b ⟨i.val-(k+1)+(k+1), _⟩, x⟫ = 0 at ht
    simpa [Nat.sub_add_cancel (show k+1 ≤ i.val by omega)] using ht
  have hlow : A.singularValues k ^ 2 * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
    rw [← b.sum_sq_inner_right, mul_sum, ← real_inner_self_eq_norm_sq (A x),
      ← LinearMap.adjoint_inner_right, ← b.sum_inner_mul_inner]
    apply sum_le_sum
    intro i _
    change _ ≤ _ * ⟪b i, (LinearMap.adjoint A ∘ₗ A) x⟫
    rw [← S, show (LinearMap.adjoint A ∘ₗ A) (b i) = A.singularValues i.val ^ 2 • b i by
      simp [A.sq_singularValues_fin hT, b],
      real_inner_smul_left, real_inner_comm x (b i)]
    by_cases hi : i.val ≤ k
    · have he := pow_le_pow_left₀ (A.singularValues_nonneg k)
        (A.singularValues_antitone hi) 2
      exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
    · simp [← real_inner_comm x (b i), hzero i (by omega)]
  have hs := le_of_mul_le_mul_right (hlow.trans (hb x (congrArg Prod.fst hx)))
    (show 0 < ‖x‖ ^ 2 by have := norm_pos_iff.mpr hne; positivity)
  nlinarith only [hs, hδ]


/-- Each pass through the dyadic scales costs m rank-one terms, and divides
the residual operator norm by at least nine. Mathlib indexes singular values from 0. -/
theorem singular_bound (hm : 2 * T ≤ 4^m) (hk : n * m ≤ k) :
    (H T).toEuclideanLin.singularValues k ≤ 4 * (1/9 : ℝ)^n := by
  refine minmax (by positivity) _ (V T m n).toEuclideanLin (by simpa using hk) ?_
  intro x hx
  have hvec : V T m n *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact residual hm x.ofLp hvec


open Real

private theorem log_three : 1 ≤ log 3 := by
  rw [← exp_le_exp, exp_log (by norm_num : (0:ℝ) < 3)]
  linarith only [exp_one_lt_d9]

private theorem scales (hT : 1 < T) :
    ∃ m : ℕ, 0 < m ∧ 2 * T ≤ 4 ^ m ∧ (m : ℝ) ≤ 2 * log T := by
  let r := Nat.log 4 (2*T-1)
  have hr : 4^r ≤ 2*T-1 := Nat.pow_log_le_self 4 (by omega)
  have hs : 2*T-1 < 4^(r+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
  refine ⟨r+1, by omega, by omega, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  by_cases h0 : r = 0
  · have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
    rw [h0, Nat.cast_zero]
    linarith only [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ) < 2) ht]
  by_cases h1 : r = 1
  · rw [h1, pow_one] at hr
    have ht : (3:ℝ) ≤ T := by exact_mod_cast (by omega : 3 ≤ T)
    rw [h1, Nat.cast_one]
    linarith only [log_three, log_le_log (by norm_num : (0:ℝ) < 3) ht]
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have hlt : ((2:ℝ) ^ 2)^r ≤ 2 * T := by
    exact_mod_cast (show (2 ^ 2)^r ≤ 2 * T from hr.trans (Nat.sub_le _ _))
  have hh := log_le_log (by positivity) hlt
  rw [log_pow, log_pow, log_mul (by norm_num) (by positivity)] at hh
  norm_num at hh
  nlinarith only [hh, hr', log_two_gt_d9]

/-- Theorem 11.1, with constant 36 instead of 4π². The book indexes from 1. -/
theorem hilbert_decay (hT : 1 < T) (hk : 0 < k) :
    (H T).toEuclideanLin.singularValues (k-1) ≤ 36 * exp (-(k / log T)) := by
  obtain ⟨m, hm, hpow, hlog⟩ := scales hT
  let n := (k-1) / m
  have hkm : k ≤ m * (n+1) := by
    have h : k-1 < m * (n+1) := Nat.lt_mul_div_succ (k-1) hm
    omega
  have h9 : 2 ≤ log 9 := by
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
    linarith only [log_three]
  have hpos : 0 < log T := log_pos (by exact_mod_cast hT)
  have hd : k / log T ≤ ((n:ℝ) + 1) * log 9 := by
    rw [div_le_iff₀ hpos]
    calc
      _ ≤ (m:ℝ) * (n+1) := by exact_mod_cast hkm
      _ ≤ 2 * log T * (n+1) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = ((n:ℝ) + 1) * 2 * log T := by ring
      _ ≤ _ := by gcongr
  refine (singular_bound hpow (Nat.div_mul_le_self (k-1) m)).trans ?_
  calc
    _ = 36 * exp (-(((n:ℝ) + 1) * log 9)) := by
      rw [exp_neg, add_mul, exp_add, exp_nat_mul, one_mul, exp_log (by norm_num)]
      unfold n
      rw [div_pow, one_pow]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- The numerical bound printed in Theorem 11.1. -/
theorem theorem_11_1 (hT : 1 < T) (hk : 1 < k) :
    (H T).toEuclideanLin.singularValues (k-1) ≤ 4 * π^2 * exp (-(k / log T)) := by
  apply (hilbert_decay hT (by omega : 0 < k)).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith only [pi_gt_three]


end
end LeanOptimization.OnlineControl.Spectral

