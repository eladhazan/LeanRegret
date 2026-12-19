import LeanOptimization.Regularization.Mirror
import LeanOptimization.Regularization.Leader
import LeanOptML.Chapter05
import Lean.Util.CollectAxioms

/-!
# Replay of the two Chapter 5 interfaces

The book declarations supply the types. For agile mirror descent, the OCO
proofs use supporting vectors while the OptML proofs use gradients. They
meet at the very same variational inequality and regret theorem.
-/

namespace RegularizationTests

open LeanOptimization LeanOCO.Chapter05 Finset
universe w

theorem stationary : type_of% (@bregman_stationary.{w}) := by
  intro E _ _ K R v a b z hK ha hz hc hs hm
  exact stationary_of_support (R := R) (b := b) hK ha hc hs hm hz

theorem pythagorean : type_of% (@bregman_projection_le.{w}) := by
  intro E _ _ K R v a b z hK ha hz hc hs hm
  exact projection_pythagorean (R := R) (stationary hK ha hz hc hs hm)

theorem quadratic : type_of% (@bregman_quadratic_center.{w}) := by
  intro E _ _ c a b
  exact divergence_sq c a b

theorem origin : type_of% (@bregman_quadratic.{w}) := by
  intro E _ _ a b
  simpa only [sub_zero, id_eq, bregman, divergence] using divergence_sq (0 : E) a b

theorem oco_step : type_of% (@IsAgileOMDRun.one_step.{w}) := by
  intro E _ _ K R v η T x y g u r hK hc hs t ht hu
  have mr := MirrorRun.of_support (R := R) r.mem r.start r.step r.proj hK hc hs
  exact mirror_step R (mr.step t ht u hu)

theorem oco_movement : type_of% (@IsAgileOMDRun.regret_le_movement.{w}) := by
  intro E _ _ K R v η T x y g u f r hη hK hc hs hu hsub cost hcost
  have mr := MirrorRun.of_support (R := R) r.mem r.start r.step r.proj hK hc hs
  exact mr.movement hη hu (divergence_nonneg (hs _ (r.mem T le_rfl) _ hu)) hsub hcost

theorem oco_forward : type_of% (@IsAgileOMDRun.regret_le.{w}) := by
  intro E _ _ K R v η T x y g u f r hη hK hc hs hu hsub d G hp hd
  have mr := MirrorRun.of_support (R := R) r.mem r.start r.step r.proj hK hc hs
  exact mr.regret_forward hη hu (divergence_nonneg (hs _ (r.mem T le_rfl) _ hu)) hsub hp hd

theorem oco_reverse : type_of% (@IsAgileOMDRun.regret_le_reverse.{w}) := by
  intro E _ _ K R v η T x y g u f r hη hK hc hs hu hsub d G hp hd
  have mr := MirrorRun.of_support (R := R) r.mem r.start r.step r.proj hK hc hs
  exact mr.regret_reverse hη hu (divergence_nonneg (hs _ (r.mem T le_rfl) _ hu)) hsub hp hd
    fun t ht => divergence_nonneg (hs _ (r.mem t ht.le) _ (r.mem (t+1) ht))

theorem oco_forward_tuned : type_of% (@IsAgileOMDRun.regret_le_tuned.{w}) := by
  intro E _ _ K R v T x y g u f D G r hD hG hT hK hc hs hu hsub hr d hp hd
  refine (oco_forward r (by positivity) hK hc hs hu hsub (G := fun _ => G) hp hd).trans ?_
  exact forward_tuning hD hG hT (hr _ hu _ (r.mem 0 (Nat.zero_le _))) (by simp)

theorem oco_reverse_tuned : type_of% (@IsAgileOMDRun.regret_le_reverse_tuned.{w}) := by
  intro E _ _ K R v T x y g u f D G r hD hG hT hK hc hs hu hsub hr d hp hd
  refine (oco_reverse r (by positivity) hK hc hs hu hsub (G := fun _ => G) hp hd).trans ?_
  exact regularized_tuning hD hG hT (hr _ hu _ (r.mem 0 (Nat.zero_le _))) (by simp)

theorem oco_quadratic : type_of% (@IsAgileOMDRun.quadratic_regret_le.{w}) := by
  intro E _ _ K η T x y g u f r hη hK hu hsub
  refine oco_forward r hη hK continuousOn_id ?_ hu hsub
    (d := fun t => ‖x t - x (t+1)‖) (G := fun t => ‖g t‖)
    (fun _ _ => real_inner_le_norm _ _) ?_
  · intro a _ b _
    have h := origin b a
    unfold bregman at h
    linarith only [h, sq_nonneg ‖b - a‖]
  · intro t _
    rw [origin, norm_sub_rev]

theorem ml_projection : type_of% (@LeanOptML.Chapter05.projection_optimality.{w}) := by
  intro E _ _ _ K R v u a b hK ha hd hm hu
  exact stationary_of_gradient (v := v) (b := b) hK ha hd hm hu

theorem ml_step : type_of% (@LeanOptML.Chapter05.agile_step.{w}) := by
  intro E _ _ _ K R v η T x y g u r hK t ht hd hu
  have h := ml_projection hK (r.mem (t+1) ht) hd (r.proj _ ht) hu
  rw [r.step t ht] at h
  exact mirror_step R h

theorem ml57 : type_of% (@LeanOptML.Chapter05.agile_regret.{w}) := by
  intro E _ _ _ K R v η T x y g f u r hη hK hd hs hu hsub d G hp hc
  have mr := MirrorRun.of_gradient (R := R) r.mem r.start r.step r.proj hK hd
  exact mr.regret_reverse hη hu (divergence_nonneg (hs T le_rfl _ hu)) hsub hp hc
    fun t ht => divergence_nonneg (hs t ht.le _ (r.mem (t+1) ht))

theorem ml57_tuned : type_of% (@LeanOptML.Chapter05.agile_regret_tuned.{w}) := by
  intro E _ _ _ K R v T x y g f u D G r hD hG hT hK hd hs hu hsub hr d hp hc
  refine (ml57 r (by positivity) hK hd hs hu hsub (G := fun _ => G) hp hc).trans ?_
  exact regularized_tuning hD hG hT (hr _ hu _ (r.mem 0 (Nat.zero_le _))) (by simp)

section Adapters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {R : E → ℝ} {v : E → E} {g x y : ℕ → E} {η : ℝ} {T : ℕ}

theorem leader_iff : IsRFTLRun K R g x η T ↔ LeaderRun K R g x η T :=
  ⟨fun r => ⟨r.positive, r.mem, r.optimal⟩, fun r => ⟨r.positive, r.mem, r.optimal⟩⟩

theorem lazy_iff : IsLazyOMDRun K R v g x y η T ↔ LazyRun K R v g x y η T :=
  ⟨fun r => ⟨r.positive, r.initial, r.step, r.mem, r.project⟩,
   fun r => ⟨r.positive, r.initial, r.step, r.mem, r.project⟩⟩

end Adapters

theorem oco_exists : type_of% (@exists_rftlRun.{w}) := by
  intro E _ _ K R η hc hn hR hη g T
  simpa only [leader_iff] using exists_leader hc hn hR hη g T

theorem oco_dual : type_of% (@lazyOMD_dual.{w}) := by
  intro E _ _ v g y η T h0 hstep
  exact lazy_dual h0 hstep

theorem oco_prefix : type_of% (@lazyOMD_iff_rftl.{w}) := by
  intro E _ _ K R v g y η T h0 hstep t ht a
  exact lazy_min_iff (R := R) (K := K) h0 hstep ht a

theorem oco_equiv : type_of% (@lazyOMDRun_iff_rftlRun.{w}) := by
  intro E _ _ K R v g x y η T h0 hstep
  rw [lazy_iff, leader_iff, lazy_iff_leader h0 hstep]

theorem oco_to_leader : type_of% (@IsLazyOMDRun.toRFTL.{w}) := by
  intro E _ _ K R v g x y η T r
  exact (oco_equiv r.initial r.step).mp r

theorem oco_exists_equiv : type_of% (@exists_lazyOMDRun_iff_rftlRun.{w}) := by
  intro E _ _ K R v g x η T hv
  simp only [lazy_iff, leader_iff]
  exact exists_lazy_iff_leader fun _ _ => hv _

theorem oco_lead : type_of% (@IsRFTLRun.be_the_leader.{w}) := by
  intro E _ _ K R g x η T u r hu
  exact (leader_iff.mp r).be_the_leader hu

theorem oco_stability : type_of% (@IsRFTLRun.regret_le_stability.{w}) := by
  intro E _ _ K R g x η T u f r hu hsub
  exact (leader_iff.mp r).stability hu hsub

theorem oco_diameter : type_of% (@IsRFTLRun.regret_le_diameter.{w}) := by
  intro E _ _ K R g x η T u f D r hu hsub hd
  exact (oco_stability r hu hsub).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (hd _ hu _ (r.mem 0 (Nat.zero_le _))) r.positive.le))

theorem oco_growth : type_of% (@IsRFTLRun.growth.{w}) := by
  intro E _ _ K R g x η T p q r hK geom t ht
  exact leader_growth (g := g) (η := η) (n := t+1) hK (r.mem _ ht) (r.mem _ ht.le)
    (r.optimal _ ht) (geom.directional t ht)

theorem oco_stability_bound : type_of% (@IsRFTLRun.stability_le.{w}) := by
  intro E _ _ K R g x η T p q r hK geom t ht
  exact (leader_iff.mp r).stability_bound ht (geom.pairing t ht _ _) (oco_growth r hK geom ht)

theorem oco52 : type_of% (@IsRFTLRun.regret_le.{w}) := by
  intro E _ _ K R g x η T u f p q r hK geom hu hs
  exact (leader_iff.mp r).regret hu hs (d := fun t => p t (x t - x (t+1)))
    (G := fun t => q t (g t)) (fun t ht => geom.pairing t ht _ _)
    (fun _ ht => oco_growth r hK geom ht)

theorem oco52_tuned : type_of% (@IsRFTLRun.regret_le_tuned.{w}) := by
  intro E _ _ K R g x T u f D G p q r hK geom hu hs hD hG hT hd hg
  refine (oco52 r hK geom hu hs).trans ?_
  rw [add_comm]
  apply regularized_tuning hD hG hT (hd _ hu _ (r.mem 0 (Nat.zero_le T)))
  calc
    _ ≤ ∑ _t ∈ range T, G ^ 2 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hl, hh⟩ := hg t (mem_range.mp ht)
      exact pow_le_pow_left₀ hl hh 2
    _ = _ := by simp

theorem oco_lazy : type_of% (@IsLazyOMDRun.regret_le.{w}) := by
  intro E _ _ K R v g x y η T f u p q r hK geom hu hs
  exact oco52 (oco_to_leader r) hK geom hu hs

open Lean in
run_cmd do
  let results := [``stationary, ``pythagorean, ``quadratic, ``origin, ``oco_step,
    ``oco_movement, ``oco_forward, ``oco_reverse, ``oco_forward_tuned, ``oco_reverse_tuned,
    ``oco_quadratic, ``ml_projection, ``ml_step, ``ml57, ``ml57_tuned, ``oco_exists,
    ``oco_dual, ``oco_prefix, ``oco_equiv, ``oco_to_leader, ``oco_exists_equiv, ``oco_lead,
    ``oco_stability, ``oco_diameter, ``oco_growth, ``oco_stability_bound, ``oco52,
    ``oco52_tuned, ``oco_lazy]
  for name in results ++ [``leader_iff, ``lazy_iff] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} Chapter 5 signatures and two trajectory equivalences."

end RegularizationTests
