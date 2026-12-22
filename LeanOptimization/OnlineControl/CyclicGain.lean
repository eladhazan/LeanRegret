module

public import LeanOptimization.OnlineControl.ContractiveModel
public import LeanOptimization.OnlineControl.PredictionTransfer

/-!
# Applying the Chapter 13 prediction theorem to the cyclic representation

The Euclidean norm here includes the running estimate as well as every
correction. With these coordinates the observer has decay r, input bound
1-r, and output bound √2, so the transfer theorem applies with G = √2.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.CyclicGain

open Finset CyclicObserver

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {m : ℕ} {r R : ℝ}

/-- Put the estimate before the list, using the Euclidean sum of the block norms. -/
noncomputable def coord : State Y m →+ PiLp 2 (fun _ : Fin (m+1) => Y) where
  toFun z := WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin (m+1) => Y) z.1 z.2)
  map_zero' := by
    apply PiLp.ext
    intro i
    cases i using Fin.cases <;> rfl
  map_add' x y := by
    apply PiLp.ext
    intro i
    cases i using Fin.cases <;> rfl

omit [InnerProductSpace ℝ Y] in
theorem coord_energy (z : State Y m) : ‖coord z‖^2 = energy z := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  rfl

theorem input_bound (m : ℕ) (hr : r ≤ 1) (w : Y) :
    ‖coord (injection m r w)‖ ≤ (1-r) * ‖w‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg _))
  rw [coord_energy, injection_energy, mul_pow]

variable [NeZero m]

theorem stable (hr : 0 ≤ r) (z : State Y m) :
    ‖coord (dynamics r z - injection m r (output z))‖ ≤ r * ‖coord z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  rw [mul_pow, coord_energy, coord_energy, decay_energy]

theorem output_bound (z : State Y m) : ‖output z‖ ≤ Real.sqrt 2 * ‖coord z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), coord_energy]
  exact output_energy z

/-- The observer receives only the true history y. -/
noncomputable def estimate (r : ℝ) (a : State Y m) (y : ℕ → Y) (t : ℕ) : Y :=
  output (Nonlinear.observer (dynamics (m := m) (Y := Y) r).toAddMonoidHom
    (output (m := m) (Y := Y)).toAddMonoidHom
    (injection (Y := Y) m r).toAddMonoidHom (fun _ => 0) a y t)

/-- Substitute the cyclic model into the general transfer bound. The coefficient
16 is 8G². Neither the coefficient nor the observer decay depends on list length. -/
theorem prediction {z : ℕ → State Y m} (dyn : ∀ t, z (t+1) = dynamics r (z t))
    (hr : 0 ≤ r) (hlt : r < 1) (a : State Y m) (y pred : ℕ → Y) (T : ℕ)
    (regret : (∑ t ∈ range T, ‖y t - pred t‖^2) ≤ R +
      ∑ t ∈ range T, ‖y t - estimate r a y t‖^2) :
    (∑ t ∈ range T, ‖y t - pred t‖^2) ≤
      R + 16 * (∑ t ∈ range T, ‖y t - output (z t)‖^2) +
        4 * energy (z 0 - a) / (1 - r^2) := by
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have one : 1 ≤ Real.sqrt 2 :=
    le_of_sq_le_sq (by rw [sq, one_pow]; norm_num) (Real.sqrt_nonneg _)
  have h := PredictionTransfer.prediction_transfer
    (A := (dynamics (m := m) (Y := Y) r).toAddMonoidHom)
    (C := (output (m := m) (Y := Y)).toAddMonoidHom)
    (L := (injection (Y := Y) m r).toAddMonoidHom)
    (D := coord (m := m) (Y := Y))
    (x := z) (u := fun _ => 0) (ρ := r) (c := Real.sqrt 2) (b := 1-r)
    (G := Real.sqrt 2) (R := R)
    (fun t => (dyn t).trans (add_zero _).symm)
    (stable hr) output_bound (input_bound m hlt.le)
    hr hlt (Real.sqrt_nonneg _) one (le_of_eq (mul_comm _ _)) a y pred T regret
  refine h.trans_eq ?_
  change R + 8 * (Real.sqrt 2)^2 * (∑ t ∈ range T, ‖y t - output (z t)‖^2) +
    2 * ((Real.sqrt 2 * ‖coord (z 0 - a)‖)^2 / (1-r^2)) = _
  rw [mul_pow, sq, coord_energy]
  ring

/-- The closing paragraph of Chapter 13. As soon as T r^(2m) ≤ 1,
all costs beyond regret are bounded independently of both T and m. -/
theorem bounded_excess {X : Type*} [PseudoMetricSpace X] (f : X → X)
    (h : X → Y) (x : X) {q : ℝ}
    (hq : 0 ≤ q) (hlt : q < 1) (hr : r = (1 + q) / 2)
    (hf : ∀ a b, dist (f a) (f b) ≤ q * dist a b)
    (hh : ∀ a b, ‖h a - h b‖ ≤ dist a b)
    (pred : ℕ → Y) (T : ℕ) (length : (T : ℝ) * (r^m)^2 ≤ 1)
    (regret :
      let y := fun t => h (f^[t] x)
      (∑ t ∈ range T, ‖y t - pred t‖^2) ≤ R +
        ∑ t ∈ range T, ‖y t - estimate r (0 : State Y m) y t‖^2) :
    let y := fun t => h (f^[t] x)
    let D := dist x (f x)
    let B := D / (r-q)
    (∑ t ∈ range T, ‖y t - pred t‖^2) ≤
      R + 16 * (3 * D / (1-q))^2 +
        4 * ((‖y 0‖ + B)^2 + B^2 / (1 - (q/r)^2)) / (1-r^2) := by
  intro y D B
  have pos : 0 ≤ r := by linarith
  have lt : r < 1 := by linarith
  have gap : 0 < 1-q := sub_pos.mpr hlt
  have dpos : 0 ≤ D := dist_nonneg
  obtain ⟨z, dyn, base, blocks, exactPart, tail⟩ :=
    ContractiveModel.approximation f h x hq hlt hr hf hh m
  have err : (∑ t ∈ range T, ‖y t - output (z t)‖^2) ≤ (3 * D / (1-q))^2 := by
    calc
      _ ≤ ∑ _t ∈ range T, (3 * D * r^m / (1-q))^2 := by
        apply sum_le_sum
        intro t _
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_sub_rev]
        by_cases ht : t < m
        · change ‖output (z t) - h (f^[t] x)‖ ≤ _
          rw [exactPart t ht, sub_self, norm_zero]
          positivity
        · exact tail t (le_of_not_gt ht)
      _ = (3 * D / (1-q))^2 * ((T : ℝ) * (r^m)^2) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) length
  refine (prediction dyn pos lt 0 y pred T regret).trans ?_
  apply add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (by norm_num)))
  have gap' : 0 ≤ 1 - r^2 := by nlinarith
  rw [sub_zero]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) gap'
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) base 2) blocks

end LeanOptimization.OnlineControl.CyclicGain
