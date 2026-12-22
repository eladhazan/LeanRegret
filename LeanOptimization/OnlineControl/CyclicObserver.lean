module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The cyclic list representation of Chapter 13

A state contains a running estimate and a finite list of corrections. The
observer gain removes the coupling, leaving a scaled coordinate permutation.
We track the ordinary squared Euclidean energy of the blocks explicitly.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.CyclicObserver

/-- Permutation of the input indices giving a cyclic left shift. -/
def rotate (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨if i.val + 1 < m then i.val + 1 else 0, by split <;> omega⟩
  invFun i := ⟨if i.val = 0 then m - 1 else i.val - 1, by split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change (if (if i.val + 1 < m then i.val + 1 else 0) = 0 then m - 1
      else (if i.val + 1 < m then i.val + 1 else 0) - 1) = i.val
    by_cases hi : i.val + 1 < m
    · simp [hi]
    · have he : m - 1 = i.val := by omega
      simp [hi, he]
  right_inv i := by
    apply Fin.ext
    change (if (if i.val = 0 then m - 1 else i.val - 1) + 1 < m
      then (if i.val = 0 then m - 1 else i.val - 1) + 1 else 0) = i.val
    split_ifs <;> omega

abbrev State (Y : Type*) (m : ℕ) := Y × (Fin m → Y)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ} [NeZero m]

noncomputable def output : State Y m →ₗ[ℝ] Y where
  toFun z := z.1 + z.2 0
  map_add' x y := by
    change (x.1 + y.1) + (x.2 0 + y.2 0) = (x.1 + x.2 0) + (y.1 + y.2 0)
    abel
  map_smul' a x := (smul_add a x.1 (x.2 0)).symm

noncomputable def injection (m : ℕ) (r : ℝ) : Y →ₗ[ℝ] State Y m where
  toFun w := ((1-r) • w, 0)
  map_add' x y := by
    apply Prod.ext
    · exact smul_add (1-r) x y
    · exact (zero_add (0 : Fin m → Y)).symm
  map_smul' a x := by
    apply Prod.ext
    · exact smul_comm (1-r) a x
    · change (0 : Fin m → Y) = a • (0 : Fin m → Y)
      rw [smul_zero]

/-- The autonomous model A, including the correction to its running estimate. -/
noncomputable def dynamics (r : ℝ) : State Y m →ₗ[ℝ] State Y m where
  toFun z := (z.1 + (1-r) • z.2 0, fun i => r • z.2 (rotate m i))
  map_add' x y := by
    apply Prod.ext
    · change x.1 + y.1 + (1-r) • (x.2 0 + y.2 0) =
        (x.1 + (1-r) • x.2 0) + (y.1 + (1-r) • y.2 0)
      rw [smul_add]
      abel
    · funext i
      exact smul_add r (x.2 (rotate m i)) (y.2 (rotate m i))
  map_smul' a x := by
    apply Prod.ext
    · change a • x.1 + (1-r) • (a • x.2 0) = a • (x.1 + (1-r) • x.2 0)
      rw [smul_add, smul_comm (1-r) a]
    · funext i
      exact smul_comm r a (x.2 (rotate m i))

/-- Subtracting LC gives a scaled orthogonal permutation. -/
theorem cancellation (r : ℝ) (z : State Y m) :
    dynamics r z - injection m r (output z) =
      (r • z.1, fun i => r • z.2 (rotate m i)) := by
  apply Prod.ext
  · change z.1 + (1-r) • z.2 0 - (1-r) • (z.1 + z.2 0) = r • z.1
    rw [smul_add, sub_smul, sub_smul, one_smul, one_smul]
    abel
  · change (fun i => r • z.2 (rotate m i)) - (0 : Fin m → Y) = _
    rw [sub_zero]

/-- The zero list is invariant under the observer update, which is exponential smoothing. -/
theorem smoothing (m : ℕ) [NeZero m] (r : ℝ) (s y : Y) :
    dynamics r (s, (0 : Fin m → Y)) - injection m r (output (s, (0 : Fin m → Y))) +
        injection m r y = (r • s + (1-r) • y, 0) := by
  rw [cancellation]
  apply Prod.ext
  · rfl
  · funext i
    change r • (0 : Y) + 0 = 0
    rw [smul_zero, add_zero]

/-- The list is pre-scaled to compensate for the first pass through the model. -/
noncomputable def trajectory (m : ℕ) [NeZero m] (r : ℝ) (y d : ℕ → Y) : ℕ → State Y m
  | 0 => (y 0 - d 0, fun i => (r ^ i.val)⁻¹ • d i.val)
  | t+1 => dynamics r (trajectory m r y d t)

theorem base_step (m : ℕ) [NeZero m] (r : ℝ) (y d : ℕ → Y) (t : ℕ) :
    (trajectory m r y d (t+1)).1 = (trajectory m r y d t).1 +
      (1-r) • (trajectory m r y d t).2 0 := by
  rw [trajectory]
  rfl

variable {r B : ℝ} {y d : ℕ → Y}

/-- Until the first wrap, the front of the list is exactly the desired correction. -/
theorem front_prefix (hr : 0 < r) (y d : ℕ → Y) (t : ℕ) (ht : t < m) :
    (trajectory m r y d t).2 0 = d t := by
  have aux (k : ℕ) (i : Fin m) (hi : k + i.val < m) :
      (trajectory m r y d k).2 i =
        r^k • ((r^(k + i.val))⁻¹ • d (k + i.val)) := by
    induction k generalizing i with
    | zero =>
      rw [trajectory, pow_zero, one_smul, zero_add]
    | succ k ih =>
      have hrot : (rotate m i).val = i.val + 1 := by
        change (if i.val + 1 < m then i.val + 1 else 0) = i.val + 1
        exact ite_eq_left (by omega)
      have he : k + (rotate m i).val = k.succ + i.val := by omega
      rw [trajectory]
      change r • (trajectory m r y d k).2 (rotate m i) = _
      rw [ih (rotate m i) (by omega), he, smul_smul, pow_succ' r k]
  have h := aux t 0 (by simpa using ht)
  simpa only [Fin.val_zero, add_zero, smul_smul, mul_inv_cancel₀ (pow_ne_zero t hr.ne'),
    one_smul] using h

theorem base_prefix (hr : 0 < r)
    (back : ∀ t < m, r • d t = d (t+1) + (y t - y (t+1))) (t : ℕ) (ht : t ≤ m) :
    (trajectory m r y d t).1 = y t - d t := by
  induction t with
  | zero => rw [trajectory]
  | succ t ih =>
    rw [base_step, ih (by omega), front_prefix hr y d t (by omega),
      sub_smul, one_smul, back t (by omega)]
    abel

theorem exact_prefix (hr : 0 < r)
    (back : ∀ t < m, r • d t = d (t+1) + (y t - y (t+1))) (t : ℕ) (ht : t < m) :
    output (trajectory m r y d t) = y t := by
  change (trajectory m r y d t).1 + (trajectory m r y d t).2 0 = y t
  rw [base_prefix hr back t ht.le, front_prefix hr y d t ht, sub_add_cancel]

theorem endpoint (hr : 0 < r)
    (back : ∀ t < m, r • d t = d (t+1) + (y t - y (t+1))) (last : d m = 0) :
    (trajectory m r y d m).1 = y m := by
  rw [base_prefix hr back m le_rfl, last, sub_zero]

/-- The correction remains bounded by a geometric envelope even after wrapping. -/
theorem front_bound (hr : 0 < r) (y : ℕ → Y)
    (bound : ∀ i < m, ‖(r^i)⁻¹ • d i‖ ≤ B) (t : ℕ) :
    ‖(trajectory m r y d t).2 0‖ ≤ B * r^t := by
  suffices h : ∀ i : Fin m, ‖(trajectory m r y d t).2 i‖ ≤ B * r^t from h 0
  induction t with
  | zero =>
    intro i
    rw [trajectory, pow_zero, mul_one]
    exact bound i.val i.isLt
  | succ t ih =>
    intro i
    rw [trajectory]
    change ‖r • (trajectory m r y d t).2 (rotate m i)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, pow_succ]
    exact (mul_le_mul_of_nonneg_left (ih (rotate m i)) hr.le).trans_eq (by ring)

/-- Euclidean block norm squared, avoiding the supremum norm of a function type. -/
noncomputable def energy (z : State Y m) : ℝ :=
  ‖z.1‖^2 + ∑ i, ‖z.2 i‖^2

theorem decay_energy (r : ℝ) (z : State Y m) :
    energy (dynamics r z - injection m r (output z)) = r^2 * energy z := by
  rw [cancellation]
  have perm := Equiv.sum_comp (rotate m) (fun i => ‖z.2 i‖^2)
  change (∑ i, ‖z.2 (rotate m i)‖^2) = ∑ i, ‖z.2 i‖^2 at perm
  simp only [energy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, perm, mul_add]

theorem output_energy (z : State Y m) : ‖output z‖^2 ≤ 2 * energy z := by
  have first : ‖z.2 0‖^2 ≤ ∑ i, ‖z.2 i‖^2 :=
    Finset.single_le_sum (f := fun i => ‖z.2 i‖^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  have tri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z.1 (z.2 0)) 2
  change ‖z.1 + z.2 0‖^2 ≤ 2 * (‖z.1‖^2 + ∑ i, ‖z.2 i‖^2)
  nlinarith only [tri, first, sq_nonneg (‖z.1‖ - ‖z.2 0‖)]

theorem injection_energy (m : ℕ) (r : ℝ) (y : Y) :
    energy (injection m r y) = (1-r)^2 * ‖y‖^2 := by
  change ‖(1-r) • y‖^2 + (∑ _i : Fin m, ‖(0 : Y)‖^2) = _
  simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end LeanOptimization.OnlineControl.CyclicObserver
