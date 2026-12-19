module

public import Lemmata.FrankWolfe.HilbertDefs
public import Lemmata.FrankWolfe.Proof.Quadratic
public import LeanOCO.Chapter07.OnlineConditionalGradient

/-!
# Algorithm 27 from a linear minimization oracle

This construction uses Sebastian Pokutta's *Frank–Wolfe: the core*
(https://lemmata.iol.berlin/frank-wolfe-core/). Each round calls the
Hilbert-space Frank–Wolfe step once on the current objective. The exact
leaders from the analysis do not appear in the recursion.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Lemmata.FrankWolfe.Hilbert
open scoped Gradient
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {oracle : E → E}

/-- A compact nonempty feasible set admits a linear minimization oracle. -/
theorem exists_oracle (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ oracle, IsLinearMinimizationOracle K oracle := by
  have hex : ∀ w : E, ∃ v ∈ K, ∀ z ∈ K, inner ℝ w v ≤ inner ℝ w z := by
    intro w
    have hcont : Continuous (fun z : E => inner ℝ w z) :=
      continuous_const.inner continuous_id
    obtain ⟨v, hv, hm⟩ := hc.exists_isMinOn hne hcont.continuousOn
    exact ⟨v, hv, fun z hz => hm hz⟩
  exact Classical.axiomOfChoice hex

variable [CompleteSpace E]

/-- Lemmata's derivative of squared distance identifies the exact gradient.
The factor 2 here corresponds to the unhalved regularizer in the book. -/
theorem gradient_quadratic (c b x : E) :
    ∇ (quadratic c b) x = quadGrad c b x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (Lemmata.FrankWolfe.hasFDerivAt_norm_sub_sq c x).add
    (innerSL ℝ b).hasFDerivAt
  have heq : InnerProductSpace.toDual ℝ E (quadGrad c b x) =
      (2 : ℝ) • innerSL ℝ (x - c) + innerSL ℝ b := by
    ext z
    simp [quadGrad, InnerProductSpace.toDual_apply_apply]
  rw [heq]
  exact h

/-- State at the start of round t. The two entries are the current play and
the scaled sum of earlier gradients. Feedback updates only the second entry. -/
noncomputable def ocgState (oracle : E → E) (grad : ℕ → E → E) (c : E) (η : ℝ) :
    ℕ → E × E
  | 0 => (c, 0)
  | t + 1 =>
    let p := ocgState oracle grad c η t
    (fwStep oracle (quadratic c p.2) p.1 (ocgStep t), p.2 + η • grad t p.1)

/-- The play at round t of Algorithm 27. -/
noncomputable def ocg (oracle : E → E) (grad : ℕ → E → E) (c : E) (η : ℝ) (t : ℕ) : E :=
  (ocgState oracle grad c η t).1

@[simp] theorem ocg_zero (grad : ℕ → E → E) (c : E) (η : ℝ) :
    ocg oracle grad c η 0 = c := by simp [ocg, ocgState]

theorem ocg_accumulator (grad : ℕ → E → E) (c : E) (η : ℝ) (t : ℕ) :
    (ocgState oracle grad c η t).2 =
      prefixGrad η (fun s => grad s (ocg oracle grad c η s)) t := by
  induction t with
  | zero => simp [ocgState]
  | succ t ih =>
    rw [ocgState, prefixGrad_succ]
    exact congrArg (fun b => b + η • grad t (ocg oracle grad c η t)) ih

/-- The recursive construction satisfies all the run conditions. -/
theorem ocg_isRun (ho : IsLinearMinimizationOracle K oracle) {c : E} (hc : c ∈ K)
    (grad : ℕ → E → E) (η : ℝ) (T : ℕ) :
    IsOCGRun K T η (ocg oracle grad c η) (fun t => grad t (ocg oracle grad c η t)) := by
  refine ⟨by simpa only [ocg_zero] using hc, ?_⟩
  intro t _
  rw [ocg_zero, ← ocg_accumulator]
  let w := quadGrad c (ocgState oracle grad c η t).2 (ocg oracle grad c η t)
  refine ⟨oracle w, (ho w).1, (ho w).2, ?_⟩
  change (ocgState oracle grad c η (t + 1)).1 = _
  rw [ocgState]
  simp only [fwStep, gradient_quadratic, ocg, w]

/-- Express the fourth-root calculation in the notation of the book. -/
theorem three_quarters (T : ℕ) :
    (Real.sqrt (Real.sqrt T)) ^ 3 = (T : ℝ) ^ (3 / 4 : ℝ) := by
  have ht : (0 : ℝ) ≤ T := by positivity
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht,
    ← Real.rpow_mul_natCast ht]
  norm_num

/-- Theorem 7.3 for the explicit oracle algorithm. For each loss, any
bounded subgradient selection on K is allowed. -/
theorem ocg_regret {T : ℕ} {D G : ℝ} {c : E} {grad : ℕ → E → E} {f : ℕ → E → ℝ}
    (ho : IsLinearMinimizationOracle K oracle) (hc : c ∈ K)
    (hcompact : IsCompact K) (hK : Convex ℝ K)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hg : ∀ t < T, ∀ x ∈ K, ‖grad t x‖ ≤ G)
    (hsub : ∀ t < T, ∀ x ∈ K, ∀ z ∈ K,
      f t x + inner ℝ (grad t x) (z - x) ≤ f t z) :
    (∑ t ∈ range T, f t (ocg oracle grad c (ocgRate D G T) t)) -
      (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      115 / 24 * D * G * (T : ℝ) ^ (3 / 4 : ℝ) := by
  rw [← three_quarters]
  have run := ocg_isRun ho hc grad (ocgRate D G T) T
  exact run.regret_le_best hcompact hK hD hG hT hd
    (fun t ht => hg t ht _ (run.mem hK t ht.le))
    (fun t ht => hsub t ht _ (run.mem hK t ht.le))

end LeanOCO.Chapter07
