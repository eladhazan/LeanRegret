import LeanOptimization
import LeanOCO.Chapter02.Averaging
import LeanOCO.Chapter05.Euclidean
import LeanOptML.Chapter04
import LeanOptML.StrongConvexity
import Lean.Util.CollectAxioms

/-!
# Compatibility with the books

Each `type_of%` reads the existing declaration's full type at arbitrary
universes. The proof uses the shared library. Changing a conclusion, adding
an assumption or shifting an index must pass the original type check.
The production library has no dependency on either book.
-/

namespace BookTests

open LeanOptimization LeanOCO.Chapter03 Finset
universe v w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {η : ℕ → ℝ} {x g : ℕ → E}

/-- The two trajectory specifications are equivalent for every schedule. -/
theorem run_iff : IsOGDRun K T η x g ↔ IsProjectedRun K T η x g := by
  constructor
  · intro h
    exact ⟨h.mem, fun t ht => (h.step t ht).minimizes⟩
  · intro h
    exact ⟨h.mem 0 (Nat.zero_le _), fun t ht => ⟨h.mem (t+1) ht, h.nearest t ht⟩⟩

/-- The trajectory equivalence extends to quadratic mirror descent. -/
theorem mirror_iff {c : E} {a : ℝ} (hc : c ∈ K) :
    (∃ y, LeanOCO.Chapter05.IsAgileOMDRun K (fun z => ‖z - c‖ ^ 2 / 2)
      (fun z => z - c) a T x y g) ↔ x 0 = c ∧ IsProjectedRun K T (fun _ => a) x g := by
  rw [LeanOCO.Chapter05.agile_quadratic_iff_ogd hc, run_iff]

theorem oco31 : type_of% (@IsOGDRun.regret_le.{v}) := by
  intro E _ _ K T x g u f D G run hK hD hG hd hg hs hu
  exact (run_iff.mp run).convex_regret hK hD hG hu
    (fun t ht => hd _ (run.mem t ht.le) u hu) hg (fun t ht => hs t ht u hu)

theorem oco31_best : type_of% (@IsOGDRun.regret_le_best.{v}) := by
  intro E _ _ K T x g f D G run hK hD hG hd hg hs
  exact regret_inf ⟨_, run.start⟩ fun _ hu => oco31 run hK hD hG hd hg hs hu

theorem optml42 : type_of% (@LeanOptML.Chapter04.online_gradient_descent.{v}) := by
  intro E _ _ K T D G x g f run hK hD hG hd hg hs
  refine (oco31_best run hK hD hG hd hg hs).trans ?_
  linarith only [show 0 ≤ G * D * Real.sqrt T by positivity]

theorem oco33 : type_of% (@IsOGDRun.regret_le_log.{v}) := by
  intro E _ _ K T x g u f G α run hK hα _ hg hs hu
  exact (run_iff.mp run).strong_regret hK hα hu hg (fun t ht => hs t ht u hu)

theorem oco33_best : type_of% (@IsOGDRun.regret_le_log_best.{v}) := by
  intro E _ _ K T x g f G α run hK hα hT hg hs
  exact regret_inf ⟨_, run.start⟩ fun _ hu => oco33 run hK hα hT hg hs hu

theorem optml44 : type_of% (@LeanOptML.Chapter04.strongly_convex.{v}) := by
  intro E _ _ K T G α x g f run hK hα hg hs
  refine ⟨regret_inf ⟨_, run.start⟩ ?_, observed_le_log hα hg⟩
  intro u hu
  exact (run_iff.mp run).strong_observed hK hα hu (fun t ht => hs t ht u hu)

theorem oco210 : type_of% (@LeanOCO.Chapter02.weighted_descent_bound.{v}) := by
  intro E _ _ K T x g u α G f run hf hα hT hg hu hs
  have heq : linearAverage T x = LeanOCO.Chapter02.weightedAverage T x :=
    linearAverage_eq_sum T x
  rw [← heq]
  apply (run_iff.mp run).linearAverage_bound hf hα hT hu
    (fun t ht => gap_of_support (hs t ht))
  calc
    _ ≤ ∑ _t ∈ range T, G ^ 2 := sum_le_sum fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem oco34 : type_of% (@sgd_measure_bound.{v, w}) := by
  intro E _ _ Ω _ P _ K T D G f grad x g u run hf hD hG hT hd hs hunb hi he hi2 hg hu
  refine uniformAverage_expected_bound (x := x) (g := g) (grad := grad)
    (run.mono fun _ h => run_iff.mp h) hf hD hG hT hd hs ?_ hi he hi2 hg hu
  exact fun t ht => hunb t ht (fun y => y - u) (continuous_id.sub continuous_const) (he t ht)

theorem oco34_best : type_of% (@sgd_measure_bound_best.{v, w}) := by
  intro E _ _ Ω _ P _ K T D G f grad x g hne run hf hD hG hT hd hs hunb hi he hi2 hg
  let _ : Nonempty K := hne.to_subtype
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro z
  exact sub_le_iff_le_add.mpr (oco34 run hf hD hG hT hd hs hunb hi
    (fun t ht => he t ht z.val z.property) hi2 hg z.property)

theorem optml45 : type_of% (@LeanOptML.Chapter04.stochastic_gradient_descent.{v, w}) := by
  intro E _ _ Ω _ P _ K T D G f grad x g hne run hf hD hG hT hd hs hunb hi he hi2 hg
  refine (oco34_best hne run hf hD hG hT hd hs hunb hi he hi2 hg).trans ?_
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith only [Real.sqrt_nonneg (T : ℝ)]

/-- Compose the OptML relative subgradient theorem with the shared proof
for every feasible comparator, including points on the boundary. -/
theorem strong_from_mathlib {α : ℝ} {f : ℕ → E → ℝ}
    (run : IsOGDRun K T (ogdStrongRate α) x g) (hK : Convex ℝ K) (hα : 0 < α)
    (hc : ∀ t < T, StrongConvexOn K α (f t))
    (hs : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      ∑ t ∈ range T, ‖g t‖ ^ 2 / (2 * α * ((t : ℝ) + 1)) := by
  apply regret_inf ⟨_, run.start⟩
  intro u hu
  exact (run_iff.mp run).strong_observed hK hα hu fun t ht =>
    LeanOptML.strong_lower_of_subgradient (hc t ht) (run.mem t ht.le) hu (hs t ht)

open Lean in
run_cmd do
  let results := [``oco31, ``oco31_best, ``oco33, ``oco33_best, ``oco210, ``oco34,
    ``oco34_best, ``optml42, ``optml44, ``optml45]
  for name in results ++ [``run_iff, ``mirror_iff, ``strong_from_mathlib] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} book signatures, two trajectory equivalences and the strong convexity bridge."

end BookTests
