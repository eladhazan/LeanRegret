module

public import LeanOptimization.OnlineControl.GridObstruction
public import LeanOptimization.OnlineControl.Nonlinear
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting successors in the grid model of Chapter 13

On the image of the transition, read off the coordinates reachable in
one step but absent in two. This readout is onto and kills the image
of the restricted transition, giving the rank drop by rank-nullity.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.GridRank

open Module Finset

/-- If a readout is onto on the first image and zero on the second,
the drop in rank is at least the dimension of the readout space. -/
private theorem drop_bound {K E V : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K E) (P : LinearMap.range A →ₗ[K] V)
    (onto : Function.Surjective P)
    (dead : LinearMap.range (A.rangeRestrict.comp (LinearMap.range A).subtype) ≤ P.ker) :
    finrank K V ≤ finrank K (LinearMap.range A ⊓ A.ker : Submodule K E) := by
  let U := LinearMap.range A
  let B : Module.End K U := A.rangeRestrict.comp U.subtype
  change LinearMap.range B ≤ P.ker at dead
  let j := U.subtype.comp B.ker.subtype
  have inject : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have sub : LinearMap.range j ≤ U ⊓ A.ker := by
    rintro v ⟨x, rfl⟩
    refine ⟨x.val.property, ?_⟩
    have hx : B x.val = 0 := x.property
    exact congrArg (fun z : U => z.val) hx
  have bot : j.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    apply inject
    rw [map_zero]
    exact hx
  have nullj : finrank K j.ker = 0 := by rw [bot, finrank_bot]
  have rankj := j.finrank_range_add_finrank_ker
  have rankB := B.finrank_range_add_finrank_ker
  have rankP := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top] at rankP
  have top := Submodule.finrank_mono sub
  have low := Submodule.finrank_mono dead
  change finrank K V ≤ finrank K (U ⊓ A.ker : Submodule K E)
  rw [nullj, add_zero] at rankj
  rw [rankj] at top
  suffices finrank K V + finrank K P.ker ≤ finrank K (U ⊓ A.ker : Submodule K E) + finrank K P.ker from Nat.le_of_add_le_add_right this
  calc
    _ = finrank K U := rankP
    _ = finrank K B.ker + finrank K (LinearMap.range B) := by
      rw [add_comm, rankB]
    _ ≤ _ := Nat.add_le_add top low

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The one-hot transition of the rounded dynamics. -/
noncomputable def step (g : ι → ι) : Module.End ℝ (ι → ℝ) :=
  Nonlinear.columns (fun j => Pi.single (g j) 1)

/-- Each selected coordinate contributes one dimension to the rank drop. -/
theorem missing_successors (g : ι → ι) (w : Fin k → ι) (inj : Function.Injective w)
    (hit : ∀ i, ∃ j, g j = w i) (miss : ∀ i j, g (g j) ≠ w i) :
    k ≤ finrank ℝ (LinearMap.range (step g) ⊓ (step g).ker : Submodule ℝ (ι → ℝ)) := by
  let A := step g
  let U := LinearMap.range A
  let B : Module.End ℝ U := A.rangeRestrict.comp U.subtype
  let P : U →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i => x.val (w i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have col (j : ι) : A (Pi.single j 1) = Pi.single (g j) 1 :=
    Nonlinear.columns_single (fun i => (Pi.single (g i) 1 : ι → ℝ)) j
  have onto : Function.Surjective P := by
    intro y
    have mem (i : Fin k) : (Pi.single (w i) (1 : ℝ) : ι → ℝ) ∈ U := by
      obtain ⟨j, hj⟩ := hit i
      exact ⟨Pi.single j 1, by rw [col, hj]⟩
    let e : Fin k → U := fun i => ⟨Pi.single (w i) 1, mem i⟩
    refine ⟨∑ i, y i • e i, ?_⟩
    rw [map_sum]
    funext i
    rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_univ i)]
    · rw [map_smul, Pi.smul_apply]
      change y i • (Pi.single (w i) 1 : ι → ℝ) (w i) = y i
      rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [map_smul, Pi.smul_apply]
      change y j • (Pi.single (w j) 1 : ι → ℝ) (w i) = 0
      have ne : w i ≠ w j := fun eq => hji (inj eq.symm)
      rw [Pi.single_eq_of_ne ne, smul_zero]
  have dead : LinearMap.range B ≤ P.ker := by
    rintro v ⟨x, rfl⟩
    change P (B x) = 0
    funext i
    change A x.val (w i) = 0
    obtain ⟨z, hz⟩ := x.property
    rw [← hz]
    change A (∑ j, z j • (Pi.single (g j) 1 : ι → ℝ)) (w i) = 0
    rw [map_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro j _
    rw [map_smul, col, Pi.smul_apply, Pi.single_eq_of_ne (miss i j).symm, smul_zero]
  have result := drop_bound (K := ℝ) (E := ι → ℝ) (V := Fin k → ℝ) A P onto dead
  rw [finrank_pi, Fintype.card_fin] at result
  exact result

/-- More missing successors than outputs force a nontrivial Jordan chain
at zero, regardless of the observer gain. -/
theorem no_observer {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (g : ι → ι) (w : Fin k → ι) (inj : Function.Injective w)
    (hit : ∀ i, ∃ j, g j = w i) (miss : ∀ i j, g (g j) ≠ w i)
    (large : finrank ℝ Y < k) (C : (ι → ℝ) →ₗ[ℝ] Y) (L : Y →ₗ[ℝ] (ι → ℝ)) :
    ∃ x, (step g - L.comp C) ((step g - L.comp C) x) = 0 ∧ (step g - L.comp C) x ≠ 0 := by
  classical
  by_contra h
  have ss : ∀ x, (step g - L.comp C) ((step g - L.comp C) x) = 0 →
      (step g - L.comp C) x = 0 := by
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  exact large.not_ge ((missing_successors g w inj hit miss).trans
    (GridObstruction.rank_obstruction (step g) C L ss))

end LeanOptimization.OnlineControl.GridRank
