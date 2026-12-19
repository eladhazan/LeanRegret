module

public import LeanOptML.Chapter11
public import LeanOptML.Sensing
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-!
# Attainment in the spectral algorithm

Every sample table admits a LASSO solution, a choice of k retained terms
and a minimizer of the truncated polynomial. The proof on a compact box
also gives attainment for the noisy basis-pursuit problem.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {T k : ℕ}

theorem continuous_predict (row : ι → ℝ) : Continuous (predict row) := by
  unfold predict
  exact continuous_finsetSum univ fun i _ => continuous_const.mul (continuous_apply i)

omit [Fintype ι] in
theorem continuous_mass (s : Finset ι) : Continuous (mass s) := by
  unfold mass
  exact continuous_finsetSum s fun i _ => (continuous_apply i).abs

theorem continuous_resid (A : Fin T → ι → ℝ) (y : Fin T → ℝ) : Continuous (resid A y) := by
  unfold resid
  exact continuous_finsetSum univ fun t _ =>
    ((continuous_predict (A t)).sub continuous_const).pow 2

private theorem box_of_mass {a b : ι → ℝ} (h : mass univ b ≤ mass univ a) :
    b ∈ Set.Icc (fun _ => -mass univ a) (fun _ => mass univ a) := by
  have he (i : ι) : |b i| ≤ mass univ a :=
    le_trans (single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) (mem_univ i)) h
  exact ⟨fun i => (abs_le.mp (he i)).1, fun i => (abs_le.mp (he i)).2⟩

/-- Existence of an optimizer for (11.3) when the true signal is feasible. -/
theorem basis_pursuit_exists {A : Fin T → ι → ℝ} {a : ι → ℝ} {y : Fin T → ℝ} {δ : ℝ}
    (hy : resid A y a ≤ T * δ^2) : ∃ z, IsBasisPursuit A y z δ := by
  let box : Set (ι → ℝ) := Set.Icc (fun _ => -mass univ a) (fun _ => mass univ a)
  have hc : IsCompact (box ∩ {z | resid A y z ≤ T * δ^2}) :=
    isCompact_Icc.inter_right (isClosed_le (continuous_resid A y) continuous_const)
  have ha : a ∈ box ∩ {z | resid A y z ≤ T * δ^2} := ⟨box_of_mass le_rfl, hy⟩
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨a, ha⟩ (continuous_mass univ).continuousOn
  refine ⟨z, hz.2, ?_⟩
  intro b hb
  rcases le_total (mass univ b) (mass univ a) with h | h
  · exact hm (show b ∈ box ∩ {w | resid A y w ≤ T * δ^2} from ⟨box_of_mass h, hb⟩)
  · exact (hm ha).trans h

/-- The sublevel at the true coefficients is contained in the compact box. -/
theorem lasso_exists (A : Fin T → ι → ℝ) (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ z, IsLasso A a z r := by
  let box : Set (ι → ℝ) := Set.Icc (fun _ => -mass univ a) (fun _ => mass univ a)
  have hc : IsCompact box := isCompact_Icc
  have ha : a ∈ box := box_of_mass le_rfl
  have hf : Continuous (fun z => lassoLoss A a z r) :=
    (continuous_resid A (fun t => predict (A t) a)).add
      (continuous_const.mul (continuous_mass univ))
  obtain ⟨z, _, hm⟩ := hc.exists_isMinOn ⟨a, ha⟩ hf.continuousOn
  refine ⟨z, ?_⟩
  intro b
  rcases le_total (mass univ b) (mass univ a) with h | h
  · exact hm (show b ∈ box from box_of_mass h)
  · refine (hm ha).trans ?_
    have he : lassoLoss A a a r = r * mass univ a := by simp [lassoLoss]
    change lassoLoss A a a r ≤ lassoLoss A a b r
    rw [he]
    exact (mul_le_mul_of_nonneg_left h hr.le).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))

/-- Selecting a maximum-mass k-set always succeeds for k at most the dimension. -/
theorem topK_exists (z : ι → ℝ) (hk : k ≤ Fintype.card ι) : ∃ K, TopK z k K := by
  have hk' : k ≤ (univ : Finset ι).card := by simpa only [card_univ] using hk
  let s := powersetCard k (univ : Finset ι)
  have hs : s.Nonempty := powersetCard_nonempty.mpr hk'
  obtain ⟨K, hK, hm⟩ := exists_max_image s (fun J => mass J z) hs
  refine ⟨K, (mem_powersetCard.mp hK).2, ?_⟩
  intro J hJ
  obtain ⟨L, hJL, hL, hcard⟩ := exists_subsuperset_card_eq (subset_univ J) hJ hk'
  exact (sum_le_sum_of_subset_of_nonneg hJL (fun _ _ _ => abs_nonneg _)).trans
    (hm L (mem_powersetCard.mpr ⟨hL, hcard⟩))

/-- Even off the high-probability event all three optimization steps attain. -/
theorem harmonica_exists {n d : ℕ} (w : Fin T → Cube n) (a : Terms n d → ℝ)
    (hT : 0 < T) (hk : 0 < k) (hle : k ≤ Fintype.card (Terms n d))
    {ε : ℝ} (he : 0 < ε) :
    ∃ z K x, IsLasso (fun t => features (w t)) a z (T * ε / (16 * k)) ∧ TopK z k K ∧
      ∀ y : Cube n, predict (features x) (truncate K z) ≤ predict (features y) (truncate K z) := by
  obtain ⟨z, hz⟩ := lasso_exists (fun t => features (w t)) a
    (by positivity : 0 < T * ε / (16 * k))
  obtain ⟨K, hK⟩ := topK_exists z hle
  obtain ⟨x, _, hx⟩ := exists_min_image (univ : Finset (Cube n))
    (fun x => predict (features x) (truncate K z)) univ_nonempty
  exact ⟨z, K, x, hz, hK, fun y => hx y (mem_univ _)⟩

end LeanOptML.Chapter11
