module

public import LeanOptimization.OnlineControl.Conditioning

/-!
# The printed sample sizes in Chapter 8

Here n is the number of blocks T₀. X indexes the state coordinates
and U the control coordinates. The operator norm conclusion is stated
as a bound on the action on every Euclidean vector. We get this from
the stronger simultaneous Frobenius estimate on the sign cube.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset Concentration Real Matrix
open scoped Matrix.Norms.Frobenius Classical
noncomputable section

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
  {k n : ℕ} {γ κ Δ ε : ℝ}

/-- An operator norm upper bound, in terms of the actual matrix-vector product. -/
def OperatorBound (C : Matrix X U ℝ) (r : ℝ) : Prop :=
  ∀ v : U → ℝ, ‖WithLp.toLp 2 (C *ᵥ v)‖ ≤ r * ‖WithLp.toLp 2 v‖

omit [DecidableEq X] [DecidableEq U] in
theorem operator_of_frobenius {C : Matrix X U ℝ} {r : ℝ} (h : ‖C‖ ≤ r) :
    OperatorBound C r := by
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  simpa only [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol] using
    Matrix.frobenius_norm_mul C (Matrix.replicateCol Unit v)

/-- The logarithm used for all the lags and all the coordinates. -/
def logSize (X U : Type*) [Fintype X] [Fintype U] (k : ℕ) (Δ : ℝ) : ℝ :=
  log (((Fintype.card X : ℝ) + Fintype.card U) * (k + 1 : ℝ) / Δ)

theorem logSize_bound (X U : Type*) [Fintype X] [Fintype U] [Nonempty U]
    (hk : 0 < k) (hd : 0 < Δ) (hd' : Δ ≤ 1) :
    0 < logSize X U k Δ ∧
    1/2 + log (((k : ℝ)+1) * Fintype.card U / Δ) ≤ 2 * logSize X U k Δ := by
  have hu : (1:ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 2 ≤ ((k:ℝ)+1) * Fintype.card U / Δ := by
    rw [le_div_iff₀ hd]
    nlinarith
  have mono : ((k:ℝ)+1) * Fintype.card U / Δ ≤
      ((Fintype.card X : ℝ) + Fintype.card U) * (k + 1 : ℝ) / Δ := by
    apply div_le_div_of_nonneg_right _ hd.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have lb : 1/2 ≤ log (((k:ℝ)+1) * Fintype.card U / Δ) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) h2)
    convert Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num) using 1
    norm_num
  have big := Real.log_le_log (by linarith only [h2]) mono
  unfold logSize
  constructor <;> linarith only [lb, big]

/-- Revised Lemma 8.2, including lag zero. One event controls all the lags. -/
theorem moment_operator [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 0 < γ) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1) :
    (↑(#{ω : Cube (n*(k+1)) U | ∃ j : Fin (k+1),
      ¬ OperatorBound (estimate A B w n k j.val ω - A^j.val * B)
        (12 * Fintype.card U * γ * √(1 / (n:ℝ) * logSize X U k Δ))}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  obtain ⟨hp, hl⟩ := logSize_bound X U hk hd hd'
  have hu : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  let r := 12 * (Fintype.card U : ℝ) * γ * √(1 / (n:ℝ) * logSize X U k Δ)
  have hr : 0 < r := by unfold r; positivity
  have budget : 16 * (Fintype.card U : ℝ)^2 * γ^2 / r^2 *
      (1/2 + log (((k : ℝ)+1) * Fintype.card U / Δ)) ≤ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) ?_
    unfold r
    rw [mul_pow (_ * γ), Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  refine le_trans ?_ (moment_accuracy A B w hn hγ hr hd gain hb hw budget)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  obtain ⟨j,hj⟩ := (mem_filter.mp hω).2
  exact mem_filter.mpr ⟨mem_univ _, j, lt_of_not_ge fun h => hj (operator_of_frobenius h)⟩

theorem block_budget (X U : Type*) [Fintype X] [Fintype U] [Nonempty U]
    (hk : 0 < k) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ) (he : 0 < ε)
    (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (budget : 2048 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    256 * (Fintype.card U : ℝ)^2 * γ^2 * k * (1+γ)^2 / (ε^2 * (1 / √κ)^2) *
      (1/2 + log (((k : ℝ)+1) * Fintype.card U / Δ)) ≤ n := by
  obtain ⟨hp, hl⟩ := logSize_bound X U hk hd hd'
  have hkp : 0 < κ := by linarith
  have hgp : 0 < γ := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) (le_trans ?_ budget)
  rw [div_pow, Real.sq_sqrt hkp.le]
  have sq := pow_le_pow_left₀ (by positivity) (show 1+γ ≤ 2*γ by linarith) 2
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity))
      (by positivity)) (by positivity)) ?_
  apply le_of_eq
  field_simp
  ring

/-- Theorem 8.1 with the printed scaling, universal constant 2048 and
the operator norm conclusion for both outputs of Algorithm 5. -/
theorem identify_operator [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (rank : (blocks k 0 (moments A B)).rank = Fintype.card X)
    (gram : let C := blocks k 0 (moments A B)
            ∀ z, ‖((C * Cᵀ)⁻¹).toEuclideanLin z‖ ≤ κ * ‖z‖)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (fit : ∀ ω, let H := fun j => estimate A B w n k j ω
                ∀ V : Matrix X X ℝ, ‖blocks k 1 H - est ω * blocks k 0 H‖ ≤
                  ‖blocks k 1 H - V * blocks k 0 H‖)
    (budget : 2048 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      logSize X U k Δ ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ¬ OperatorBound (estimate A B w n k 0 ω - B) ε ∨
      ¬ OperatorBound (est ω - A) ε}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  have hkp : 0 < κ := by linarith
  have hs : 1 / √κ ≤ 1 := div_le_self zero_le_one (one_le_sqrt.mpr hκ)
  have bd := block_budget X U hk hγ hκ he hd hd' budget
  refine le_trans ?_ (sample_bound A B w hn hk (by linarith : 0 < γ)
    (by positivity) hs he he' hd (gain _) hb hw (bounded_of_gain gain)
    (excited_of_gram hkp rank gram) est fit bd)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact (mem_filter.mp hω).2.imp
    (fun h => lt_of_not_ge (fun b => h (operator_of_frobenius b)))
    (fun h => lt_of_not_ge (fun b => h (operator_of_frobenius b)))

end
end LeanOptimization.OnlineControl.Identification
