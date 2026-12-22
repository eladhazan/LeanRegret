module

public import LeanControl.DiagonalDecay
public import LeanControl.PredictionTransfer

/-!
# Theorem 13.3 in the original state coordinates

H and J convert between the state and a complex eigenbasis, as in
Theorem 12.5. An upper bound on the condition number of this basis
suffices. In particular, use the minimizing basis of Chapter 12.
The regret is computed against a whole class on the measured history.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.ObserverGain

open Finset

variable {S Y ι I : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]

/-- Predictions of the autonomous observer on the supplied history. -/
noncomputable def estimate (A : S →L[ℝ] S) (C : S →L[ℝ] Y) (L : Y →L[ℝ] S)
    (a : S) (y : ℕ → Y) (t : ℕ) : Y :=
  C (Nonlinear.observer A.toLinearMap.toAddMonoidHom C.toLinearMap.toAddMonoidHom
    L.toLinearMap.toAddMonoidHom (fun _ => 0) a y t)

/-- The comparator predictions are evaluated on the same measured history
as the learner. No minimizer of their loss is needed. -/
noncomputable def regret (T : ℕ) (y pred : ℕ → Y) (compare : I → ℕ → Y) : ℝ :=
  (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) -
    ⨅ i, ∑ t ∈ range T, ‖y t - compare i t‖ ^ 2

/-- Theorem 13.3. The only size assumptions are on the poles, the
conditioning of the diagonalization, and the displayed gain product.
All three observer bounds are derived below. The transient includes the first round at time zero. -/
theorem theorem_13_3 (A : S →L[ℝ] S) (C : S →L[ℝ] Y) (L : Y →L[ℝ] S)
    (H : EuclideanSpace ℂ ι →L[ℝ] S) (J : S →L[ℝ] EuclideanSpace ℂ ι)
    (pole : ι → ℂ) (left : ∀ v, H (J v) = v)
    (diag : ∀ v i, J (A v - L (C v)) i = pole i * J v i)
    {δ κ G : ℝ} (hd : 0 < δ) (hlt : δ < 1) (poles : ∀ i, ‖pole i‖ ≤ 1 - δ)
    (condition : ‖H‖ * ‖J‖ ≤ κ) (one : 1 ≤ G) (gain : ‖C‖ * κ * ‖L‖ / δ ≤ G)
    {x : ℕ → S} (dyn : ∀ t, x (t+1) = A (x t))
    (a : S) (y pred : ℕ → Y) (T : ℕ) (compare : I → ℕ → Y)
    (i : I) (member : ∀ t, compare i t = estimate A C L a y t) :
    (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤
      regret T y pred compare + 8 * G ^ 2 * (∑ t ∈ range T, ‖y t - C (x t)‖ ^ 2) +
        2 * (‖C‖ ^ 2 * κ ^ 2 * ‖x 0 - a‖ ^ 2 / (1 - (1 - δ) ^ 2)) := by
  have hr : 0 ≤ 1 - δ := sub_nonneg.mpr hlt.le
  have hs : 1 - δ < 1 := sub_lt_self _ hd
  have stable (v : S) : ‖J (A v - L (C v))‖ ≤ (1 - δ) * ‖J v‖ :=
    DiagonalDecay.contraction hr poles (diag v)
  have output (v : S) : ‖C v‖ ≤ ‖C‖ * ‖H‖ * ‖J v‖ := by
    have back : ‖v‖ ≤ ‖H‖ * ‖J v‖ := by
      simpa only [left] using H.le_opNorm (J v)
    rw [mul_assoc]
    exact (C.le_opNorm v).trans (mul_le_mul_of_nonneg_left back (norm_nonneg C))
  have inject (v : Y) : ‖J (L v)‖ ≤ ‖J‖ * ‖L‖ * ‖v‖ := by
    rw [mul_assoc]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg J))
  have product : ‖C‖ * ‖H‖ * (‖J‖ * ‖L‖) ≤ (1 - (1 - δ)) * G := by
    calc
      _ = ‖C‖ * (‖H‖ * ‖J‖) * ‖L‖ := by ring
      _ ≤ ‖C‖ * κ * ‖L‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left condition (norm_nonneg C)) (norm_nonneg L)
      _ ≤ G * δ := (div_le_iff₀ hd).mp gain
      _ = _ := by ring
  have cmp : (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤ regret T y pred compare +
      ∑ t ∈ range T, ‖y t - estimate A C L a y t‖ ^ 2 := by
    let _ : Nonempty I := ⟨i⟩
    unfold regret
    rw [← sub_le_iff_le_add]
    apply sub_le_sub_left
    simp only [← member]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _)⟩ i
  have tr := PredictionTransfer.prediction_transfer
    (A := A.toLinearMap.toAddMonoidHom) (C := C.toLinearMap.toAddMonoidHom)
    (L := L.toLinearMap.toAddMonoidHom) (D := J.toLinearMap.toAddMonoidHom)
    (x := x) (u := fun _ => 0) (ρ := 1 - δ) (c := ‖C‖ * ‖H‖) (b := ‖J‖ * ‖L‖)
    (G := G) (R := regret T y pred compare) (fun t => (dyn t).trans (add_zero _).symm)
    stable output inject hr hs (by positivity) one product a y pred T cmp
  refine tr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  have gap : 0 ≤ 1 - (1 - δ) ^ 2 := sub_nonneg.mpr (by
    simpa only [one_pow] using pow_le_pow_left₀ hr hs.le 2)
  apply div_le_div_of_nonneg_right _ gap
  change (‖C‖ * ‖H‖ * ‖J (x 0 - a)‖) ^ 2 ≤ _
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ‖C‖ * ‖H‖ * (‖J‖ * ‖x 0 - a‖) :=
      mul_le_mul_of_nonneg_left (J.le_opNorm _) (by positivity)
    _ = ‖C‖ * (‖H‖ * ‖J‖) * ‖x 0 - a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left condition (norm_nonneg C)) (norm_nonneg _)

end LeanOptimization.OnlineControl.ObserverGain
