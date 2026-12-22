module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Grid observers in Chapter 13

The rank obstruction uses only semisimplicity at zero. A second obstruction
is an unobserved fixed direction created by two fixed grid points.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.GridObstruction

open Module

variable {K S Y : Type*} [Field K] [AddCommGroup S] [Module K S]
    [AddCommGroup Y] [Module K Y]

/-- The dimension of the intersection of the image and kernel of A is
at most the number of outputs if A − LC has no Jordan chain of length
two at zero. Restrict A to the observation kernel and embed the kernel
of that restriction back in the state space. -/
theorem rank_obstruction [FiniteDimensional K S] [FiniteDimensional K Y]
    (A : Module.End K S) (C : S →ₗ[K] Y) (L : Y →ₗ[K] S)
    (semisimple : ∀ x, (A - L.comp C) ((A - L.comp C) x) = 0 →
      (A - L.comp C) x = 0) :
    finrank K (LinearMap.range A ⊓ A.ker : Submodule K S) ≤ finrank K Y := by
  let B := A.comp C.ker.subtype
  let j := C.ker.subtype.comp B.ker.subtype
  have inj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have kerj := Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr inj)
  have zero : (LinearMap.range B ⊓ LinearMap.range j : Submodule K S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨x, hx⟩ := hv.1
    obtain ⟨y, hy⟩ := hv.2
    have cx : C x.val = 0 := x.property
    have cy : C y.val.val = 0 := y.val.property
    have ay : A y.val.val = 0 := y.property
    have fx : (A - L.comp C) x.val = v := by
      change A x.val - L (C x.val) = v
      rw [cx, map_zero, sub_zero]
      exact hx
    have fv : (A - L.comp C) v = 0 := by
      rw [← hy]
      change A y.val.val - L (C y.val.val) = 0
      rw [cy, ay, map_zero, sub_zero]
    change v = 0
    exact fx.symm.trans (semisimple x.val (by rw [fx, fv]))
  have sub : (LinearMap.range B ⊔ LinearMap.range j : Submodule K S) ≤
      LinearMap.range A ⊔ A.ker := by
    apply sup_le_sup
    · rintro v ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro v ⟨x, rfl⟩
      exact x.property
  have small := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range B) (LinearMap.range j)
  rw [Submodule.finrank_eq_zero.mpr zero] at small
  have large := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) A.ker
  have mono := Submodule.finrank_mono sub
  have out := (LinearMap.range C).finrank_le
  have rankA := A.finrank_range_add_finrank_ker
  have rankB := B.finrank_range_add_finrank_ker
  have rankC := C.finrank_range_add_finrank_ker
  have rankj := j.finrank_range_add_finrank_ker
  omega

/-- With two fixed grid points and scalar observations, the linear
combination cancelling their outputs is fixed by every observer matrix.
It is nonzero if the second output is nonzero. -/
theorem two_fixed_points {ι : Type*} [DecidableEq ι]
    (A : Module.End K (ι → K)) (C : (ι → K) →ₗ[K] K) (L : K →ₗ[K] (ι → K))
    (i j : ι) (hne : i ≠ j)
    (hi : A (Pi.single i 1) = Pi.single i 1)
    (hj : A (Pi.single j 1) = Pi.single j 1)
    (nz : C (Pi.single j 1) ≠ 0) :
    ∃ v, v ≠ 0 ∧ C v = 0 ∧ (A - L.comp C) v = v := by
  let v : ι → K := C (Pi.single j 1) • Pi.single i (1 : K) - C (Pi.single i 1) • Pi.single j (1 : K)
  have silent : C v = 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm _ _)
  refine ⟨v, ?_, silent, ?_⟩
  · intro h
    have val := congrFun h i
    simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      smul_eq_mul, mul_one, mul_zero, sub_zero, Pi.zero_apply] at val
    exact nz val
  · change A v - L (C v) = v
    rw [silent, map_zero, sub_zero]
    simp only [v, map_sub, map_smul, hi, hj]

end LeanOptimization.OnlineControl.GridObstruction
