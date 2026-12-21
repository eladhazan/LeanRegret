module

public import LeanOCO.Chapter05.GaussianMoment

/-!
# The experts problem on the binary cube

Geometry and constants for Corollary 14.4 of *Introduction to Online Convex
Optimization*. Each expert is a vertex of the unit cube in Euclidean space.
The cost bounds are required only on the vertices.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open Finset Module

variable {d : ℕ}

/-- Store the bits of an expert as real coordinates. -/
noncomputable def vertex (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if b i then 1 else 0

theorem vertex_injective (d : ℕ) : Function.Injective (vertex (d := d)) := by
  intro a b h
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) h
  change (if a i then (1 : ℝ) else 0) = (if b i then 1 else 0) at hi
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- The set of pure experts, without taking its convex hull. -/
def cube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range vertex

/-- Write a zero-based expert index in binary with the most significant bit first. -/
def bits (i : Fin (2 ^ d)) (k : Fin d) : Bool :=
  finTwoEquiv (finFunctionFinEquiv.symm i k.rev)

theorem bits_bijective (d : ℕ) : Function.Bijective (bits (d := d)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro i j h
  apply finFunctionFinEquiv.symm.injective
  funext k
  apply finTwoEquiv.injective
  simpa only [bits, Fin.rev_rev] using congrFun h k.rev

/-- Every vertex represents exactly one expert index. -/
theorem cube_eq_indexed (d : ℕ) :
    cube d = Set.range (fun i : Fin (2 ^ d) => vertex (bits i)) := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨i, rfl⟩ := (bits_bijective d).surjective b
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨bits i, rfl⟩

/-- The coefficient of the k-th bit is 2^(-(k+1)), starting at k = 0. -/
noncomputable def bitWeights (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => 1 / (2 : ℝ) ^ (k.val + 1)

private theorem bit_value (b : Fin 2) :
    (if finTwoEquiv b then (1 : ℝ) else 0) = (b.val : ℝ) := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> norm_num [finTwoEquiv]

open scoped RealInnerProductSpace in
/-- Equation (14.2). With zero-based indices the perturbation is exactly i/N. -/
theorem bit_perturbation (i : Fin (2 ^ d)) :
    ⟪bitWeights d, vertex (bits i)⟫ = (i.val : ℝ) / ((2 ^ d : ℕ) : ℝ) := by
  let a : Fin d → Fin 2 := finFunctionFinEquiv.symm i
  have hi : i.val = ∑ k : Fin d, (a k).val * 2 ^ k.val := by
    rw [← finFunctionFinEquiv_apply, show finFunctionFinEquiv a = i from
      finFunctionFinEquiv.apply_symm_apply i]
  rw [PiLp.inner_apply, hi, Nat.cast_sum, sum_div, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun k _ => ?_
  simp only [Real.inner_apply, bitWeights, vertex, WithLp.ofLp_toLp, bits,
    Fin.revPerm_apply, Fin.rev_rev, bit_value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ) ^ d = 2 ^ (k.rev.val + 1) * 2 ^ k.val := by
    rw [← pow_add, show k.rev.val + 1 + k.val = d by rw [Fin.val_rev]; omega]
  rw [hp]
  dsimp [a]
  field_simp

theorem cube_card (d : ℕ) : (cube d).ncard = 2 ^ d := by
  rw [cube, Set.ncard_range_of_injective (vertex_injective d)]
  simp [Nat.card_eq_fintype_card]

theorem cube_nonempty (d : ℕ) : (cube d).Nonempty :=
  ⟨_, fun _ => false, rfl⟩

theorem cube_finite (d : ℕ) : (cube d).Finite := Set.finite_range _

theorem cube_compact (d : ℕ) : IsCompact (cube d) := (cube_finite d).isCompact

theorem cube_diameter (d : ℕ) :
    ∀ x ∈ cube d, ∀ y ∈ cube d, ‖x - y‖ ≤ Real.sqrt d := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply]
      change ‖(if a i then (1 : ℝ) else 0) - (if b i then 1 else 0)‖ ^ 2 ≤ 1
      cases a i <;> cases b i <;> norm_num
    _ = d := by simp

/-- Opposite vertices attain the upper bound on the diameter. -/
theorem cube_diameter_attained (d : ℕ) :
    ∃ x ∈ cube d, ∃ y ∈ cube d, ‖x - y‖ = Real.sqrt d := by
  refine ⟨_, ⟨fun _ => true, rfl⟩, _, ⟨fun _ => false, rfl⟩, ?_⟩
  rw [EuclideanSpace.norm_eq]
  simp [vertex]

/-- Two distinct vertices differ by a unit in at least one coordinate. -/
theorem cube_separated {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cube d) (hy : y ∈ cube d) (hne : x ≠ y) : 1 ≤ ‖x - y‖ := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show a ≠ b from fun h => hne (congrArg vertex h))
  refine le_trans ?_ (PiLp.norm_apply_le (vertex a - vertex b) i)
  rw [PiLp.sub_apply]
  change 1 ≤ ‖(if a i then (1 : ℝ) else 0) - (if b i then 1 else 0)‖
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem cube_lipschitz (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ x ∈ cube d, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ cube d, ∀ y ∈ cube d, |f x - f y| ≤ 1 * ‖x - y‖ := by
  intro x hx y hy
  rw [one_mul]
  by_cases h : x = y
  · simp [h]
  · obtain ⟨hx₀, hx₁⟩ := hf x hx
    obtain ⟨hy₀, hy₁⟩ := hf y hy
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (cube_separated hx hy h) <;> linarith

/-- Average the regret estimate with G = 1 and D = √d. -/
theorem cube_bound (d T : ℕ) (hT : 0 < T) :
    2 * 1 * Real.sqrt d * Real.sqrt ((finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * T) / T =
      2 * d / Real.sqrt T := by
  rw [finrank_euclideanSpace_fin, Real.sqrt_mul (by positivity)]
  have hpos : 0 < (T : ℝ) := by exact_mod_cast hT
  apply (div_eq_div_iff hpos.ne' (Real.sqrt_pos.mpr hpos).ne').mpr
  calc
    _ = 2 * Real.sqrt d ^ 2 * Real.sqrt T ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hpos.le]

/-- At the horizon in Chapter 14, the bound in Corollary 14.4 equals one half. -/
theorem cube_half_eq {d T : ℕ} (hT : 0 < T) (h : T = 16 * d ^ 2) :
    2 * (d : ℝ) / Real.sqrt T = 1 / 2 := by
  rw [div_eq_div_iff (by positivity) (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), h]
  push_cast
  ring

/-- The strict bound for one more round. -/
theorem cube_half (d : ℕ) :
    2 * (d : ℝ) / Real.sqrt ((16 * d ^ 2 + 1 : ℕ) : ℝ) < 1 / 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, Real.lt_sqrt (by positivity)]
  push_cast
  nlinarith

end LeanOCO.OracleRegret
