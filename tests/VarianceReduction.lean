import LeanOptimization.VarianceReduction.SVRG
import LeanOptML.Chapter07
import Lean.Util.CollectAxioms

/-!
# Compatibility with the finite-table variance reduction algorithm

The book supplies the radius invariant and its finite-table concentration
argument. The shared library handles centering, noise control and the
projected-epoch estimate, including the boundary case.
-/

namespace BookTests.VarianceReduction

open LeanOptML.Chapter07 LeanOCO.Chapter03 Finset
open scoped Classical
universe w

theorem centered : type_of% (@LeanOptML.Chapter07.centered.{w}) := by
  intro E _ _ K grad c m g hg hc x hx u
  have h : LeanOptimization.VarianceReduction.IsMean K g grad := by
    intro y hy
    rw [Fintype.card_fin]
    exact hg y hy
  exact h.centered hc hx u

theorem noise_bound : type_of% (@EpochModel.noise_bound.{w}) := by
  intro E _ _ K f grad c u m g α L D h hD hc hgap z hz j
  have hL := h.pos.le.trans h.le
  have hb := (h.gradLip z hz.1 c hc).trans (mul_le_mul_of_nonneg_left (epochSet_dist hz) hL)
  exact (LeanOptimization.VarianceReduction.noise_bound j (by positivity)
    (h.variation hc hz j) hb (h.radius hD hc hgap hz)).trans_eq (by ring)

theorem noise_width : type_of% (@EpochModel.noise_width.{w}) := by
  intro E _ _ K f grad c u m g α L D h hD hc hgap z hz j k
  have hL := h.pos.le.trans h.le
  exact (LeanOptimization.VarianceReduction.noise_width j k (by positivity)
    (h.variation hc hz) (h.radius hD hc hgap hz) grad).trans_eq (by ring)

theorem pathwise : type_of% (@epoch_pathwise.{w}) := by
  intro E _ _ K f grad c u m T g i x α L D h hD hc hgap hT hx hr
  have hm : ∀ t ≤ T, x t ∈ epochSet K c D := by
    rintro (_ | t) ht
    · rw [hx]
      exact epochSet_center hD hc
    · exact (hr t ht).mem
  have hlast := hm T le_rfl
  exact LeanOptimization.VarianceReduction.epoch_pathwise (i := i) (g := g) (grad := grad)
    ⟨hm, fun t ht => (hr t ht).minimizes⟩ h.convex (epochSet_convex h.convex.1 c D)
    (fun _ hz => hz.1) (h.contains hD hc hgap) h.pos h.le hT hx hgap
    (h.minimum _ hlast.1) (epochSet_dist hlast) (h.upper c hc _ hlast.1)
    (fun t ht => h.lower _ (hm t ht.le).1 u h.opt)
    (fun t ht => h.variation hc (hm t ht.le) (i t))

theorem run_pathwise : type_of% (@runEpoch_pathwise.{w}) := by
  intro E _ _ K f grad P c u m T g α L D h hD hc hgap hT hP i
  exact pathwise (i := i) h hD hc hgap hT rfl
    (ogd_isRun hP (epochSet_center hD hc) T (ogdStrongRate α)
      (fun t y => estimate g grad c y (i t))).step

theorem contraction : type_of% (@epoch_contraction.{w}) := by
  intro E _ _ K f grad P c u m T g α L D p _ h hg hD hc hgap hP hp hp1 ht
  have ha := h.pos
  have hl := ha.trans_le h.le
  have hT := (length_conditions ((one_le_div ha).mpr h.le) hp hp1 ht).1
  let z := fun (t : ℕ) (w : Fin T → Fin m) =>
    noise g grad c u (runEpoch g grad c α P (draws w) t)
  have hz (t : ℕ) (w : Fin T → Fin m) :=
    runEpoch_mem hD.le hc hP g grad α (draws w) t
  refine azuma z (B := 4 * L * D^2) hT (by positivity) hp hp1 ?_ ?_ ?_ _ ?_
  · intro t hlt w v hw
    exact congrArg (fun x => noise g grad c u x) (adapted g grad c α P hlt.le hw)
  · intro t _ w
    exact centered hg hc (hz t w).1 u
  · intro t _ w j
    exact noise_bound h hD.le hc hgap (hz t w) j
  · intro w hw
    have he : (∑ t : Fin T, z t.val w (w t)) = ∑ t ∈ range T, z t w (draws w t) := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => z t w (draws w t))]
      exact sum_congr rfl fun t _ => by simp [draws, t.isLt]
    rw [he]
    change ¬ f (sgdAverage T (runEpoch g grad c α P (draws w))) - f u ≤ α * D^2 / 4 at hw
    unfold z
    linarith only [not_le.mp hw, run_pathwise h hD.le hc hgap hT hP (draws w),
      error_budget ha h.le hp hp1 ht D]

open Lean in
run_cmd do
  let results := [``centered, ``noise_bound, ``noise_width, ``pathwise, ``run_pathwise, ``contraction]
  for n in results do
    let axs ← collectAxioms n
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{n} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} variance reduction signatures."

end BookTests.VarianceReduction
