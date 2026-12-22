import LeanOptimization.SecondOrder.Preconditioned
import LeanOptimization.SecondOrder.Local
import LeanOptML.Preconditioner
import Lean.Util.CollectAxioms

/-! # Damped Newton and preconditioned descent in OptML Chapter 10 -/

namespace BookTests.LocalNewton

open LeanOptimization LeanOptML.Chapter10 Real

universe v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f l : E → ℝ} {g : E → E} {H : E → E → ℝ}
    {x u : E} {T : ℕ} {ε : ℝ}

example (solve : E → E) (t : ℕ) : preconditioned solve g x (t+1) =
    preconditioned solve g x t - (1/2 : ℝ) • solve (g (preconditioned solve g x t)) := rfl

/-- The local certificates follow from the actual self-concordance,
duality and feasibility conditions in the pinned book. -/
theorem model (m : NewtonModel K f g H l u) : Newton.LocalModel K f g H l u :=
  ⟨m.minimum, fun _ hx => m.stationary hx, m.pos,
   fun _ hx => m.small_gap hx, fun _ hx v _ => m.local_taylor hx v⟩

theorem short : type_of% (@LeanOptML.Chapter10.short_step) := by
  intro q r hq hr
  obtain ⟨hp,hs⟩ := Newton.conservative_policy.short hq hr
  exact ⟨hp, min_le_left _ _, hs⟩

theorem direction_error : type_of% (@good_of_error.{v}) := by
  intro E _ _ K f l g H x u w _ _ R p hn hg hl he
  exact Newton.good_of_error hn hg hl he

theorem direction_sandwich : type_of% (@good_of_sandwich.{v}) := by
  intro E _ _ l g H x P B J hn hl hi hj hs hlo hup
  exact Newton.good_of_sandwich hn hl hi hj hs hlo hup

theorem progress_iff {h h' : ℝ} :
    Progress h h' ↔ Newton.Progress 1024 64 h h' := by
  norm_num [Progress, Newton.Progress]

theorem count : type_of% (@count_steps) := by
  intro h T hn hs
  exact Newton.count_steps (by norm_num) (by norm_num) hn
    (fun t ht => progress_iff.mp (hs t ht))

theorem rate : type_of% (@progress_rate) := by
  intro h T ε hn hs he h1 ht
  exact Newton.progress_rate (by norm_num) (by norm_num) hn
    (fun t ht => progress_iff.mp (hs t ht)) he h1 ht

theorem one_step : type_of% (@newton_step.{v}) := by
  intro E _ _ K f l g H x u w m hx hw
  obtain ⟨hm, hp⟩ := (model m).progress Newton.conservative_policy hx (w := w) hw
  refine ⟨hm, progress_iff.mpr ?_⟩
  rcases hp with hd | hc
  · exact Or.inl (hd.trans (sub_le_sub_left (by norm_num : (1:ℝ)/1024 ≤ 1/512) _))
  · exact Or.inr hc

/-- The original algorithm already permits the sharper large-gap constant. -/
theorem improved (m : NewtonModel K f g H l u) (hx : x ∈ K) {v : ℕ → E → E}
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : 512 * (f x - f u) + 64 * log (1/ε) ≤ (T:ℝ)) :
    f (robustNewton g v x T) - f u ≤ ε :=
  (model m).rate Newton.conservative_policy (a := robustNewton g v x)
    (v := fun t => v t (robustNewton g v x t)) hx (fun _ _ => rfl) hv hε h1 hT

theorem robust : type_of% (@robustNewton_rate.{v}) := by
  intro E _ _ K f l g H x u v T ε m hx hv he h1 ht
  exact improved m hx hv he h1 (by linarith only [ht, m.minimum x hx])

theorem optml105 : type_of% (@robustNewton_bound.{v}) := by
  intro E _ _ K f l g H x u v T ε m hx hv he h1 M hm ht
  exact robust m hx hv he h1.le (by linarith only [hm,ht])

theorem rounded : type_of% (@robustNewton_ceiling.{v}) := by
  intro E _ _ K f l g H x u v T ε m hx hv he h1 M hm ht
  have h : ((⌈1024 * M⌉₊ + 1 + ⌈64 * log (1/ε)⌉₊ : ℕ) : ℝ) ≤ (T:ℝ) :=
    Nat.cast_le.mpr ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
  exact robust m hx hv he h1 (by
    linarith only [hm, h, Nat.le_ceil (1024 * M), Nat.le_ceil (64 * log (1/ε))])

theorem chord : type_of% (@chord_lower) := by
  intro F G r hf hg
  exact Preconditioned.chord_lower hf hg

theorem hessian : type_of% (@HessianComparison.models.{v}) := by
  intro E _ _ K f g P x h y hx hy
  obtain ⟨hl, hu⟩ := Preconditioned.models (grad := g) (P := P) (f := f)
    (μ := 1/2) (L := 2) h.convex hx hy (h.grad x (y-x)) (by
      intro t ht
      obtain ⟨c, hc, hc₁, hc₂⟩ := h.hess _ _ t ht
      exact ⟨c, hc, by linarith only [hc₁], hc₂⟩)
  constructor <;> linarith only [hl,hu]

theorem half_step : type_of% (@preconditioned_step.{v}) := by
  intro E _ _ K f g x u solve P m hx hy
  exact Preconditioned.exact_step m.positive m.symmetric (m.inverse x hx)
    (m.lower x hx u m.opt) (m.upper x hx _ hy) rfl

theorem optml107 : type_of% (@preconditioned_rate.{v}) := by
  intro E _ _ K f g x u T solve P m hm
  have h := Preconditioned.exact_exp_rate (a := preconditioned solve g x) (T := T)
    (m.minimum _ (hm 0 (Nat.zero_le _))) (fun t ht =>
      half_step m (hm t ht.le) (hm (t+1) ht))
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) T]))
    (sub_nonneg.mpr (m.minimum _ (hm 0 (Nat.zero_le _)))))

theorem optml107_hessian : type_of% (@preconditioned_hessian_rate.{v}) := by
  intro E _ _ K f g solve P x u T h hu hmin hpos hs hi hm
  have m : FixedModel K f g solve P u := ⟨hu, hmin, hpos, hs, hi,
    fun _ ha _ hb => (hessian h ha hb).1, fun _ ha _ hb => (hessian h ha hb).2⟩
  exact optml107 m hm

open Lean in
run_cmd do
  let results := [``short, ``direction_error, ``direction_sandwich, ``count, ``rate, ``one_step,
    ``robust, ``optml105, ``rounded, ``chord, ``hessian, ``half_step, ``optml107, ``optml107_hessian]
  for name in results ++ [``model, ``progress_iff, ``improved] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} OptML Newton and preconditioned descent signatures."

end BookTests.LocalNewton
