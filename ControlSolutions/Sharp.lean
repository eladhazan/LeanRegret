module

public import ControlSolutions.Hinges

/-! Exercise 6.2(b). All three choices per coordinate are attained on open sets. -/

@[expose] public section
noncomputable section
namespace ControlSolutions.Sharp
open ControlSolutions.Hinges Finset

abbrev Space (ι : Type*) := EuclideanSpace ℝ ι
variable {ι : Type*} [Fintype ι]

def clip (x : Space ι) : Space ι :=
  WithLp.toLp _ fun i => min 1 (max 0 (x i))

private theorem scalar (x : ℝ) : fits (min 1 (max 0 x)) (x - min 1 (max 0 x)) := by
  rcases le_total x 0 with h|h
  · simp [fits, max_eq_left h]
  rw [max_eq_right h]
  rcases le_total x 1 with g|g
  · simp [fits, h, g]
  · simp [fits, min_eq_left g, max_eq_right (sub_nonneg.mpr g)]

/-- For coordinate normals and zero thresholds the unique minimizer is
the coordinatewise clip. The gap bounds the squared distance to it. -/
theorem clip_optimal [DecidableEq ι] (x v : Space ι) :
    let a := fun i : ι => EuclideanSpace.single i (1:ℝ)
    cost a 0 x (clip x) + ‖clip x - v‖^2 / 2 ≤ cost a 0 x v := by
  intro a
  apply optimal (p := (clip x).ofLp)
  constructor
  · ext i
    simp [synth, a, WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply, mul_ite]
  · intro i
    simp only [a, EuclideanSpace.inner_single_left, map_one, one_mul,
      WithLp.ofLp_sub, Pi.sub_apply, Pi.zero_apply, sub_zero]
    exact scalar (x i)

def formula (k : ι → Fin 3) (x : Space ι) : Space ι :=
  WithLp.toLp _ fun i => if k i = 0 then 0 else if k i = 1 then x i else 1

def interval (j : Fin 3) : Set ℝ :=
  if j = 0 then Set.Iio 0 else if j = 1 then Set.Ioo 0 1 else Set.Ioi 1

def region (k : ι → Fin 3) : Set (Space ι) :=
  ⋂ i, (fun x : Space ι => x i) ⁻¹' interval (k i)

omit [Fintype ι] in
/-- Interpolation holds for arbitrary real coefficients summing to one. -/
theorem affine (k : ι → Fin 3) (x y : Space ι) {s t : ℝ} (h : s+t=1) :
    formula k (s • x + t • y) = s • formula k x + t • formula k y := by
  ext i
  simp only [formula, WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp [h]

theorem attained (k : ι → Fin 3) :
    IsOpen (region k) ∧ (region k).Nonempty ∧ ∀ x ∈ region k, clip x = formula k x := by
  refine ⟨isOpen_iInter_of_finite fun i => ?_, ?_, ?_⟩
  · apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) i)
    unfold interval
    split_ifs
    · exact isOpen_Iio
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  · refine ⟨WithLp.toLp _ (fun i => if k i = 0 then -1 else if k i = 1 then 1/2 else 2),
      Set.mem_iInter.mpr fun i => ?_⟩
    simp only [Set.mem_preimage, interval]
    split_ifs <;> norm_num
  · intro x hx
    ext i
    have hi : x i ∈ interval (k i) := Set.mem_iInter.mp hx i
    change min 1 (max 0 (x i)) = if k i = 0 then 0 else if k i = 1 then x i else 1
    unfold interval at hi
    split_ifs at hi ⊢
    · simp [max_eq_left (le_of_lt (show x i < 0 from hi))]
    · exact (congrArg (min (1:ℝ)) (max_eq_right hi.1.le)).trans (min_eq_right hi.2.le)
    · exact min_eq_left ((show 1 < x i from hi).le.trans (le_max_right _ _))

omit [Fintype ι] in
/-- The same test point distinguishes every pair of affine extensions. -/
theorem distinct : Function.Injective (formula (ι := ι)) := by
  intro k l he
  funext i
  have hi := congrArg (fun x : Space ι => x i)
    (congrFun he (WithLp.toLp _ (fun _ => (1:ℝ)/2)))
  simp only [formula] at hi
  generalize k i = a, l i = b at hi ⊢
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hi

theorem sharp : Nat.card (Set.range (formula (ι := ι))) = 3 ^ Fintype.card ι := by
  classical
  rw [← Nat.card_congr (Equiv.ofInjective _ distinct), Nat.card_eq_fintype_card, count]

end ControlSolutions.Sharp
