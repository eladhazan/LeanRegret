module

public import LeanOCO.Chapter05.MirrorDescent
public import LeanOCO.Chapter05.Exponentiated

/-!
# A common step size for mirror descent and exponential weights

The bound with coefficient four follows directly from the two local-norm
terms. The rate uses only a uniform bound and the horizon.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset

private theorem simple_bound {D G : ℝ} {T : ℕ} (hd : 0 < D) (hg : 0 < G)
    (ht : 0 < T) :
    D ^ 2 / (D / (2 * G * Real.sqrt T)) +
      2 * (D / (2 * G * Real.sqrt T)) * (T * G ^ 2) ≤ 4 * D * G * Real.sqrt T := by
  have hr : 0 < Real.sqrt T := by positivity
  refine le_trans (b := 3 * D * G * Real.sqrt T) (le_of_eq ?_) (by gcongr; norm_num)
  field_simp
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {R : E → ℝ} {dR : E → E} {T : ℕ}
  {x y g : ℕ → E} {u : E} {f : ℕ → E → ℝ} {D G : ℝ}

/-- Agile mirror descent with the local norm of §5.1. -/
theorem IsAgileOMDRun.regret_le_simple
    (run : IsAgileOMDRun K R dR (D / (2 * G * Real.sqrt T)) T x y g)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2)
    {d : ℕ → ℝ} (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x t) (x (t+1))) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 4 * D * G * Real.sqrt T := by
  have hη : 0 < D / (2 * G * Real.sqrt T) := by positivity
  refine (run.regret_le_reverse hη hK hcont hs hu hsub (G := fun _ => G) hpair hcurv).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (hd u hu _ (run.mem 0 (Nat.zero_le T))) hη.le) le_rfl).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact simple_bound hD hG hT

/-- The experts specialization of §5.4.2 with costs of magnitude at most one. -/
theorem eg_regret_le_simple {ι : Type*} [Fintype ι] [Nonempty ι]
    (hn : 1 < Fintype.card ι) (ht : 0 < T)
    {p : ι → ℝ} (hp : InSimplex p)
    {a : ℕ → ι → ℝ} {l : ℕ → (ι → ℝ) → ℝ}
    (ha : ∀ t < T, ∀ i, |a t i| ≤ 1)
    (hs : ∀ t < T, let z := egPlay (Real.sqrt (Real.log (Fintype.card ι)) /
        (2 * Real.sqrt T)) a t;
      l t z + (∑ i, a t i * (p i - z i)) ≤ l t p) :
    ∑ t ∈ range T, (l t (egPlay (Real.sqrt (Real.log (Fintype.card ι)) /
        (2 * Real.sqrt T)) a t) - l t p) ≤ 4 * Real.sqrt (T * Real.log (Fintype.card ι)) := by
  have hl : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hn)
  have hd := Real.sqrt_pos.mpr hl
  have he : 0 < Real.sqrt (Real.log (Fintype.card ι)) / (2 * Real.sqrt T) := by positivity
  refine (eg_regret_le he hp ha hs).trans ?_
  have h := simple_bound hd zero_lt_one ht
  rw [Real.sqrt_mul (Nat.cast_nonneg T)]
  simpa only [Real.sq_sqrt hl.le, one_mul, mul_one, one_pow, mul_assoc, mul_left_comm, mul_comm] using h

end LeanOCO.Chapter05
