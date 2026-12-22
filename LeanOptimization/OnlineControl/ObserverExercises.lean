module

public import LeanOptimization.OnlineControl.BurnIn
public import LeanOptimization.OnlineControl.Cayley
public import LeanOptimization.OnlineControl.Nonlinear

/-!
# Deadbeat observers and nonconvexity of stability

Hazan and Singh, *Introduction to Online Control*, Exercises 12.2–12.4.
The zero-pole condition is stated in characteristic-polynomial form,
with algebraic multiplicity. Coordinates start at zero.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.ObserverExercises

noncomputable section

open Polynomial

/-- Exercise 12.2. Assigning all d poles to zero makes the error
transition nilpotent. Every noiseless error trajectory vanishes by d. -/
theorem deadbeat {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (F : Module.End ℝ S) {d : ℕ} (poles : F.charpoly = X ^ d)
    (e : ℕ → S) (step : ∀ t, e (t + 1) = F (e t)) :
    F ^ d = 0 ∧ ∀ t ≥ d, e t = 0 := by
  have nil := F.aeval_self_charpoly
  rw [poles, map_pow, aeval_X] at nil
  refine ⟨nil, ?_⟩
  have formula (n : ℕ) : e n = (F ^ n) (e 0) := by
    induction n with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ n ih => rw [step, ih, pow_succ' F, Module.End.mul_apply]
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [formula, pow_add, nil, zero_mul, LinearMap.zero_apply]

/-- Exercise 12.2. A noisy measurement injects the error −Lv even
when the preceding estimate was exact. -/
theorem noise_injection {S Y : Type*} [AddCommGroup S] [AddCommGroup Y]
    (L : Y →+ S) (x : S) (y v : Y) :
    x - (x + L ((y + v) - y)) = -(L v) := by
  rw [add_sub_cancel_left]
  abel

section Cyclic

variable (d : ℕ) [NeZero d]

/-- Read the first coordinate. -/
def readFirst : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exercise 12.3. The first d measurements give the identity map,
so the observability matrix is the identity. -/
theorem cyclic_observations (x : Fin d → ℝ) :
    (fun i : Fin d => readFirst d ((Nonlinear.rotate d ^ i.val) x)) = x := by
  have lookup (t : ℕ) (i : Fin d) (hi : i.val + t < d) :
      ((Nonlinear.rotate d ^ t) x) i = x ⟨i.val + t, hi⟩ := by
    induction t generalizing i with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply]
      let j : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (NeZero.pos _)⟩
      have hj : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      change ((Nonlinear.rotate d ^ t) x) j = _
      rw [ih j (by omega)]
      congr 1
      apply Fin.ext
      dsimp
      omega
  funext i
  change ((Nonlinear.rotate d ^ i.val) x) 0 = x i
  rw [lookup _ _ (by simpa using i.isLt)]
  simp

/-- Inject the measured scalar in the last coordinate only. -/
def lastGain : ℝ →ₗ[ℝ] (Fin d → ℝ) where
  toFun y i := if i.val + 1 = d then y else 0
  map_add' y z := by
    funext i
    by_cases h : i.val + 1 = d <;> simp [h]
  map_smul' a y := by
    funext i
    by_cases h : i.val + 1 = d <;> simp [h]

/-- Exercise 12.3. Subtracting the wrap-around entry leaves a shift
with a zero final coordinate. After d shifts every coordinate is zero. -/
theorem cyclic_deadbeat :
    (Nonlinear.rotate d - (lastGain d).comp (readFirst d)) ^ d = 0 := by
  let F := Nonlinear.rotate d - (lastGain d).comp (readFirst d)
  have killed (x : Fin d → ℝ) (t : ℕ) (i : Fin d) (hi : d ≤ i.val + t) :
      ((F ^ t) x) i = 0 := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply]
      let j : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (NeZero.pos _)⟩
      change ((F ^ t) x) j - (if i.val + 1 = d then ((F ^ t) x) 0 else 0) = 0
      by_cases h : i.val + 1 = d
      · have hj : j = 0 := by
          apply Fin.ext
          change (i.val + 1) % d = 0
          rw [h, Nat.mod_self]
        rw [if_pos h, hj, sub_self]
      · have hj : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [if_neg h, sub_zero]
        exact ih j (by omega)
  apply LinearMap.ext
  intro x
  funext i
  exact killed x d i (by omega)

end Cyclic

open Matrix

/-- Exercise 12.4. Interchange the two axes in the stable example
from Theorem 12.5 to obtain the second endpoint. -/
def B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 4, 0]

def H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 8]

def J : Matrix (Fin 2) (Fin 2) ℝ := !![-8, 1; 1, 0]

/-- Both endpoints admit explicit real diagonalizations with common
diagonal (0, 1/2). Their midpoint has a nonzero eigenvector for 9/4. -/
theorem unstable_midpoint :
    BurnIn.H * BurnIn.J = 1 ∧ BurnIn.J * BurnIn.H = 1 ∧
    BurnIn.A = BurnIn.H * diagonal ![0, (1 : ℝ) / 2] * BurnIn.J ∧
    H * J = 1 ∧ J * H = 1 ∧ B = H * diagonal ![0, (1 : ℝ) / 2] * J ∧
    (∀ i : Fin 2, |(![0, (1 : ℝ) / 2]) i| < 1) ∧
    (1 : ℝ) < 9 / 4 ∧
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      (((2 : ℝ)⁻¹ • (BurnIn.A + B)) *ᵥ v) = ((9 : ℝ) / 4) • v := by
  obtain ⟨h₁, h₂, h₃, hs⟩ := BurnIn.stable_diagonalization
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_, hs, by norm_num, ![1, 1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, H, J, one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, H, J, one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mul_apply, Fin.sum_univ_two, H, J, B, diagonal_apply, vecMul, dotProduct]
  · intro h
    have he := congrFun h (0 : Fin 2)
    norm_num at he
  · funext i
    fin_cases i <;>
      norm_num [BurnIn.A, B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.add_apply]

end

end LeanOptimization.OnlineControl.ObserverExercises
