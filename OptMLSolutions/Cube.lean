module

public import OptMLSolutions.Gradient

/-! # Exercise 4.3(c). The cube calculation in Theorem 4.3

The signs for each coordinate are stored in a list, newest first, as in
LeanRegret. The pathwise optimum uses one endpoint per coordinate. Its
expectation only needs each marginal history to have the fair-coin law.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OptMLSolutions.Cube
open Finset LeanOCO.Chapter03

variable {n : ℕ} {D G : ℝ}

/-- n-dimensional cube with side D / √n. -/
def box (D : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-(D / Real.sqrt n / 2)) (D / Real.sqrt n / 2)}

/-- Cumulative linear cost, grouped by coordinate. -/
def cost (G : ℝ) (s : Fin n → List Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ i, fixedLoss (G / Real.sqrt n) (s i) (x i)

def optimum (D G : ℝ) (s : Fin n → List Bool) : ℝ :=
  -(D * G) / (2 * (n : ℝ)) * ∑ i, |walk (s i)|

/-- Pick the endpoint opposite each cumulative sign. Ties go to the left. -/
theorem minimum (hD : 0 ≤ D) (hG : 0 ≤ G) (s : Fin n → List Bool) :
    IsLeast (cost G s '' box D n) (optimum D G s) := by
  let x := fun i => bestEndpoint (D / Real.sqrt n) (s i)
  have hm (i : Fin n) := bestEndpoint_isMin
    (show 0 ≤ D / Real.sqrt n by positivity)
    (show 0 ≤ G / Real.sqrt n by positivity) (s i)
  have hc : cost G s x = optimum D G s := by
    rw [cost, optimum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hscale : D / Real.sqrt n * (G / Real.sqrt n) = D * G / (n : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    dsimp only [x, fixedLoss, bestEndpoint]
    split
    next h =>
      rw [abs_of_nonneg h]
      linear_combination -(walk (s i) / 2) * hscale
    next h =>
      rw [abs_of_neg (lt_of_not_ge h)]
      linear_combination (walk (s i) / 2) * hscale
  refine ⟨⟨x, fun i => (hm i).1, hc⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← hc]
  exact sum_le_sum fun i _ => (hm i).2 (hy i)

/-- With fair marginal histories, averaging the optimum cancels dimension.
A product of independent walks is a special case. -/
theorem expected_minimum {Ω : Type*} [Fintype Ω] (hn : 0 < n) (D G : ℝ)
    (T : ℕ) (p : Ω → ℝ) (s : Ω → Fin n → List Bool)
    (hm : ∀ i (f : List Bool → ℝ), ∑ ω, p ω * f (s ω i) = signMean T f) :
    ∑ ω, p ω * optimum D G (s ω) =
      -(D * G) / 2 * signMean T (fun b => |walk b|) := by
  have hs (i : Fin n) := hm i (fun b => |walk b|)
  unfold optimum
  simp only [mul_left_comm (p _) (-(D * G) / (2 * (n : ℝ))),
    ← mul_sum]
  simp_rw [mul_sum _ _ (p _)]
  rw [sum_comm]
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- The Euclidean norm of the gradient is exactly G. -/
theorem gradient_norm (hn : 0 < n) (hG : 0 ≤ G) (b : Fin n → Bool) :
    Real.sqrt (∑ i, (G / Real.sqrt n * coin (b i)) ^ 2) = G := by
  have hi (i : Fin n) : (G / Real.sqrt n * coin (b i)) ^ 2 = G^2 / (n : ℝ) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    cases b i <;> simp [coin]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn', Real.sqrt_sq hG]

/-- Condition on any past history. For the fixed decision x, it suffices
that each fresh coordinate has conditional mean zero. -/
theorem fresh_loss {Ω : Type*} [Fintype Ω] (G : ℝ) (x : Fin n → ℝ)
    (p : Ω → ℝ) (b : Ω → Fin n → Bool)
    (hf : ∀ i, ∑ ω, p ω * coin (b ω i) = 0) :
    ∑ ω, p ω * (∑ i, G / Real.sqrt n * coin (b ω i) * x i) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  calc
    _ = (G / Real.sqrt n * x i) * (∑ ω, p ω * coin (b ω i)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hf, mul_zero]

/-- The bound on squared distance is attained at opposite corners. -/
theorem diameter (hn : 0 < n) (hD : 0 ≤ D) :
    IsGreatest {r : ℝ | ∃ x ∈ box D n, ∃ y ∈ box D n, r = ∑ i, (x i - y i)^2} (D^2) := by
  let a := D / Real.sqrt n / 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hsum : ∑ _i : Fin n, (D / Real.sqrt n)^2 = D^2 := by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn']
  constructor
  · refine ⟨fun _ => a, fun _ => ⟨neg_le_self ha, le_rfl⟩,
      fun _ => -a, fun _ => ⟨le_rfl, neg_le_self ha⟩, ?_⟩
    simpa only [show a - -a = D / Real.sqrt n by unfold a; ring] using hsum.symm
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← hsum]
    refine sum_le_sum fun i _ => ?_
    apply sq_le_sq'
    · linarith only [(hx i).1, (hy i).2]
    · linarith only [(hx i).2, (hy i).1]

end OptMLSolutions.Cube
end
