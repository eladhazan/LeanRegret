module

public import LeanOptML.Chapter01

/-!
# Lemma 1.1. Additive approximation on the box

Use one ordered pair per undirected edge. The normalized uncut objective
has integer numerator and a positive common denominator. The analytic
conditions use the Euclidean length in coordinates. We give the linear
differential, its Lipschitz estimate in dual form, and a quadratic bound
on the absolute Taylor remainder. All three are uniform in dimension.

The last theorem uses Håstad's MAX-CUT hardness and closure of the
algorithm class under the explicit reduction as external inputs.
-/

@[expose] public section

namespace LeanOptML.Chapter01

open Finset LeanOCO.Chapter14.MaxCut

variable {V : Type*} (E : Finset (V × V))

/-- The extension of the fraction of uncut edges, equation (1.4). -/
noncomputable def uncut (x : V → ℝ) : ℝ :=
  (∑ e ∈ E, (1 + x e.1 * x e.2) / 2) / E.card

theorem uncut_eq (hm : 0 < E.card) (x : V → ℝ) :
    uncut E x = 1 - objective E x / E.card := by
  have he : (∑ e ∈ E, (1 + x e.1 * x e.2) / 2) + objective E x = (E.card : ℝ) := by
    rw [objective, ← sum_add_distrib]
    calc
      _ = ∑ _e ∈ E, (1 : ℝ) := by apply sum_congr rfl; intros; ring
      _ = _ := by simp
  rw [uncut, eq_sub_iff_add_eq, ← add_div, he, div_self (by positivity)]

theorem uncut_mem (hm : 0 < E.card) {x : V → ℝ} (hx : InBox x) :
    uncut E x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro e _
    have ht : |x e.1 * x e.2| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hx _) (hx _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [(abs_le.mp ht).1]
  · rw [uncut_eq E hm]
    exact sub_le_self _ (div_nonneg (objective_nonneg E hx) (by positivity))

/-- The differential at x applied to a displacement v. -/
noncomputable def uncutSlope (x : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (∑ e ∈ E, (x e.1 * v e.2 + x e.2 * v e.1) / 2) / E.card
  map_add' v w := by
    simp only [Pi.add_apply, ← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intros
    ring
  map_smul' a v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intros
    ring

private theorem slope_apply (x v : V → ℝ) :
    uncutSlope E x v = (∑ e ∈ E, (x e.1 * v e.2 + x e.2 * v e.1) / 2) / E.card := rfl

private theorem uncut_identity (x y : V → ℝ) :
    2 * (uncut E x - uncut E y) = uncutSlope E x (x-y) + uncutSlope E y (x-y) := by
  rw [uncut, uncut, slope_apply, slope_apply, ← sub_div, ← mul_div_assoc, ← add_div,
    ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  simp only [Pi.sub_apply]
  ring

private theorem slope_bound (hm : 0 < E.card) {x v : V → ℝ} {a b : ℝ}
    (hx : ∀ i, |x i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |uncutSlope E x v| ≤ a * b := by
  have hp (i j : V) : |x i * v j| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (hx i) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
  rw [slope_apply, abs_div, abs_of_nonneg (by positivity : 0 ≤ (E.card : ℝ)),
    div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ E, a * b := by
      apply sum_le_sum
      intro e _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [abs_add_le (x e.1 * v e.2) (x e.2 * v e.1), hp e.1 e.2, hp e.2 e.1]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

variable [Fintype V]

noncomputable def length₂ (v : V → ℝ) := Real.sqrt (∑ i, v i ^ 2)

private theorem coord_le (v : V → ℝ) (i : V) : |v i| ≤ length₂ v := by
  have h : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, length₂] using Real.sqrt_le_sqrt h

theorem uncut_lipschitz (hm : 0 < E.card) {x y : V → ℝ} (hx : InBox x) (hy : InBox y) :
    |uncut E x - uncut E y| ≤ length₂ (x-y) := by
  have h := abs_le.mp (slope_bound E hm hx (coord_le (x-y)))
  have g := abs_le.mp (slope_bound E hm hy (coord_le (x-y)))
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, g.1, g.2, uncut_identity E x y]

theorem uncut_differential_lipschitz (hm : 0 < E.card) (x y v : V → ℝ) :
    |uncutSlope E x v - uncutSlope E y v| ≤ length₂ (x-y) * length₂ v := by
  have h : uncutSlope E x v - uncutSlope E y v = uncutSlope E (x-y) v := by
    rw [slope_apply, slope_apply, slope_apply, ← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intros
    simp only [Pi.sub_apply]
    ring
  rw [h]
  exact slope_bound E hm (coord_le _) (coord_le _)

theorem uncut_smooth (hm : 0 < E.card) (x y : V → ℝ) :
    |uncut E x - uncut E y - uncutSlope E y (x-y)| ≤ length₂ (x-y) ^ 2 / 2 := by
  have h := abs_le.mp (uncut_differential_lipschitz E hm x y (x-y))
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, uncut_identity E x y]

/-- Analytic promises on the input quadratic. -/
def RegularOnBox (f : (V → ℝ) → ℝ) : Prop :=
  (∀ x, InBox x → f x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ x y, InBox x → InBox y → |f x - f y| ≤ length₂ (x-y)) ∧
  ∃ g : (V → ℝ) → (V → ℝ) →ₗ[ℝ] ℝ,
    (∀ x y v, |g x v - g y v| ≤ length₂ (x-y) * length₂ v) ∧
    ∀ x y, |f x - f y - g y (x-y)| ≤ length₂ (x-y) ^ 2 / 2

theorem uncut_regular (hm : 0 < E.card) : RegularOnBox (uncut E) :=
  ⟨fun _ => uncut_mem E hm, fun _ _ => uncut_lipschitz E hm,
    uncutSlope E, uncut_differential_lipschitz E hm, uncut_smooth E hm⟩

variable [DecidableEq V]

/-- The graph gives a rational input, with common denominator 4m. -/
theorem uncut_integer_data (hm : 0 < E.card) (x : V → ℝ) :
    intQuadratic (2 * (E.card : ℤ)) (coefficients E) x / ((4 * E.card : ℕ) : ℝ) = uncut E x := by
  have hs := scaled_cost E x
  rw [cost, quadratic_eq, intQuadratic] at hs
  rw [uncut_eq E hm, intQuadratic]
  push_cast at hs ⊢
  field_simp
  linarith only [hs]

theorem uncut_minimum (hm : 0 < E.card) (hl : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ s : V → Bool, IsGreatest (Set.range (cutSize E)) (cutSize E s) ∧
      IsLeast (uncut E '' {x | InBox x}) (1 - (cutSize E s : ℝ) / E.card) := by
  obtain ⟨s, hs, hmin⟩ := box_minimum E hl
  refine ⟨s, hs, ⟨vertex s, vertex_mem s, ?_⟩, ?_⟩
  · rw [uncut_eq E hm, objective_vertex]
  · rintro _ ⟨x, hx, rfl⟩
    have h := hmin.2 (show cost E x ∈ cost E '' {x | InBox x} from ⟨x, hx, rfl⟩)
    rw [cost, quadratic_eq] at h
    rw [uncut_eq E hm]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (neg_le_neg_iff.mp h) (by positivity)) _

/-- Lemma 1.1. The zero vector has value 1/2, so any additive solution
gives both a relative and an absolute bound after deterministic rounding. -/
theorem additive_maxCut (hm : 0 < E.card) (hl : ∀ e ∈ E, e.1 ≠ e.2)
    {x : V → ℝ} (hx : InBox x)
    (ha : ∀ y, InBox y → uncut E x ≤ uncut E y + 1/40) :
    EndpointSteps E x (Fintype.card V) (vertex (roundedCut E x)) ∧
    ∀ s, 19/20 * (cutSize E s : ℝ) ≤ (cutSize E (roundedCut E x) : ℝ) := by
  obtain ⟨steps, h⟩ := round_spec E hl hx
  have hnear (y : V → ℝ) (hy : InBox y) :
      objective E y - (E.card : ℝ) / 40 ≤ (cutSize E (roundedCut E x) : ℝ) := by
    have hh := ha y hy
    rw [uncut_eq E hm, uncut_eq E hm] at hh
    field_simp at hh
    linarith only [hh, h]
  refine ⟨steps, fun s => ?_⟩
  have hv := hnear (vertex s) (vertex_mem s)
  rw [objective_vertex] at hv
  have hz := hnear 0 (by intro i; simp)
  have he : objective E 0 = (E.card : ℝ) / 2 := by
    rw [objective]
    simp only [Pi.zero_apply, zero_mul, sub_zero, sum_const, nsmul_eq_mul]
    ring
  rw [he] at hz
  linarith only [hv, hz]

/-- Rational input represented by integer numerator data and a common denominator. -/
abbrev RationalSolver := (d : ℕ) → ℤ → (Fin d → Fin d → ℤ) → ℕ → Fin d → ℝ

def AdditiveGuarantee (q : RationalSolver) : Prop :=
  ∀ d c A (b : ℕ), 0 < b →
    let f := fun x => intQuadratic c A x / (b : ℝ)
    RegularOnBox f → InBox (q d c A b) ∧
      ∀ y, InBox y → f (q d c A b) ≤ f y + 1/40

noncomputable def toApproxCut (q : RationalSolver) : CutAlgorithm :=
  fun d F => if 0 < F.card then
    roundedCut F (q d (2 * (F.card : ℤ)) (coefficients F) (4 * F.card)) else fun _ => false

/-- Contrapositive of the explicit reduction for arbitrary algorithm classes.
For polynomial-time classes the MAX-CUT premise follows from Håstad's
theorem (19/20 > 16/17) and P ≠ NP. -/
theorem additive_hardness_transfer (boxes : Set RationalSolver) (cuts : Set CutAlgorithm)
    (closed : ∀ q ∈ boxes, toApproxCut q ∈ cuts)
    (hard : ¬ ∃ a ∈ cuts, CutGuarantee (19/20) a) :
    ¬ ∃ q ∈ boxes, AdditiveGuarantee q := by
  rintro ⟨q, hq, hs⟩
  refine hard ⟨toApproxCut q, closed q hq, ?_⟩
  intro d F hF
  by_cases hm : 0 < F.card
  · have he : (fun x => intQuadratic (2 * (F.card : ℤ)) (coefficients F) x /
        ((4 * F.card : ℕ) : ℝ)) = uncut F := funext (uncut_integer_data F hm)
    have hreg := uncut_regular F hm
    rw [← he] at hreg
    obtain ⟨hx, ha⟩ := hs d (2 * (F.card : ℤ)) (coefficients F) (4 * F.card) (by positivity) hreg
    simp only [uncut_integer_data F hm] at ha
    simp only [toApproxCut, ite_eq_left hm]
    exact (additive_maxCut F hm (fun e h => (hF e h).ne) hx ha).2
  · have h : F = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hm)
    subst F
    simp [cutSize]

end LeanOptML.Chapter01
