import LeanOptimization.FrankWolfe.ConditionalGradient
import LeanOptML.Chapter09
import LeanOCO.Chapter07.Progress
import Lean.Util.CollectAxioms

/-!
# Frank–Wolfe compatibility

Keep the original Hilbert-space iterates and the calculus results of
Lemmata. Both books then use the same finite-horizon recurrence.
-/

namespace BookTests.FrankWolfe

open Lemmata.FrankWolfe.Hilbert LeanOptimization.FrankWolfe
open scoped Gradient

universe w

section OCO

open LeanOCO.Chapter07

theorem schedule (t : ℕ) : fwWeight t = weight 1 t := by
  simp only [weight, fwWeight, mul_one]

theorem oco72 : type_of% (@offline_rate) := by
  intro h c T hc hrec hT
  have hr := clipped_rate (H := 1) le_rfl hc (h := h) (T := T)
    (by simpa only [schedule] using hrec) hT
  simpa only [mul_one] using hr

theorem one_mem : type_of% (@fwStep_mem.{w}) := by
  intro E _ _ _ K oracle f x hK ho hx σ hσ
  exact step_mem hK hx (ho (∇ f x)).1 hσ

theorem iterates_mem : type_of% (@conditionalGradient_mem.{w}) := by
  intro E _ _ _ K oracle f x₀ hK ho hx t
  let x := conditionalGradient oracle f x₀
  have r : Run K t fwWeight x (fun i => oracle (∇ f (x i))) := by
    refine ⟨hx, fun _ _ => (ho _).1, ?_, fun _ _ => rfl⟩
    intro i _
    rw [schedule]
    exact weight_mem zero_le_one i
  exact r.mem hK t le_rfl

theorem exact_descent : type_of% (@fw_descent.{w}) := by
  intro E _ _ _ K oracle f β D x u hK ho hd hβ hl hs hx hu σ hσ
  have hv := (ho (∇ f x)).1
  exact descent_exact hσ.1 hβ (hd _ hv _ hx) (hl x hx u hu)
    (hs x hx _ (step_mem hK hx hv hσ)) ((ho _).2 _ hu)

theorem oco71 : type_of% (@conditionalGradient_rate_on.{w}) := by
  intro E _ _ _ K oracle f β D x₀ u hK ho hd hβ hl hs hx hu T hT
  have h := rate_on (grad := ∇ f) (x := conditionalGradient oracle f x₀)
    (H := 1) hK ho hd hβ hl hs hx hu le_rfl hT (by
      intro t _
      rw [← schedule]
      rfl)
  simpa only [mul_one] using h

theorem oco71_smooth : type_of% (@conditionalGradient_rate.{w}) := by
  intro E _ _ _ K oracle f D x₀ u hK ho hd hf L hs hx hu T hT
  have hid (a b : E) : inner ℝ (∇ f a) b = fderiv ℝ f a b := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  refine oco71 hK ho hd L.coe_nonneg ?_ ?_ hx hu hT
  · intro a _ b _
    rw [hid]
    exact Lemmata.FrankWolfe.add_fderiv_le_of_convexOn hf hs.1 a b
  · intro a _ b _
    rw [hid]
    exact hs.le_quadratic a b

/-- The per-round quadratic in online conditional gradient has curvature 2. -/
theorem online_step : type_of% (@quadratic_progress.{w}) := by
  intro E _ _ c b x y v x' σ D hσ hd hx ho
  have expand (z : E) : quadratic c b z = quadratic c b x +
      inner ℝ (quadGrad c b x) (z - x) + ‖z - x‖ ^ 2 := by
    have h : z - c = (x - c) + (z - x) := by abel
    unfold quadratic quadGrad
    rw [h, norm_add_sq_real, inner_add_left, real_inner_smul_left, inner_sub_right b]
    ring
  have hl : quadratic c b x + inner ℝ (quadGrad c b x) (y - x) ≤ quadratic c b y := by
    rw [expand y]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [hx]
  have h := descent_exact (β := 2) hσ (by norm_num) hd hl
    (by rw [expand (x + σ • (v - x))]; norm_num) ho
  simpa only [show (2 : ℝ) / 2 = 1 by norm_num, one_mul] using h

end OCO

section ML

open LeanOptML.Chapter09 (conditionalGradient)

theorem ml_weight : type_of% (@LeanOptML.Chapter09.weight_mem) := by
  intro H hH t
  exact weight_mem (zero_le_one.trans hH) t

theorem ml_recursion : type_of% (@LeanOptML.Chapter09.clipped_rate) := by
  intro h H c T hH hc hrec hT
  exact clipped_rate hH hc (fun t _ => hrec t) hT

theorem unit : type_of% (@LeanOptML.Chapter09.unit_schedule.{w}) := by
  intro E _ _ _ oracle f x₁
  simp only [conditionalGradient, LeanOptML.Chapter09.weight, weight, mul_one,
    LeanOCO.Chapter07.conditionalGradient, LeanOCO.Chapter07.fwWeight]

theorem ml_mem : type_of% (@LeanOptML.Chapter09.feasible.{w}) := by
  intro E _ _ _ K oracle f x₁ H hK ho hH hx t
  let x := conditionalGradient oracle f x₁ H
  have r : Run K t (weight H) x (fun i => oracle (∇ f (x i))) :=
    ⟨hx, fun _ _ => (ho _).1, fun i _ => weight_mem (zero_le_one.trans hH) i, fun _ _ => rfl⟩
  exact r.mem hK t le_rfl

theorem ml91 : type_of% (@LeanOptML.Chapter09.conditionalGradient_rate_on.{w}) := by
  intro E _ _ _ K oracle f x₁ u H β D T hK ho hd hβ hl hs hx hu hH hT
  exact rate_on (grad := ∇ f) (x := conditionalGradient oracle f x₁ H)
    hK ho hd hβ hl hs hx hu hH hT (fun _ _ => rfl)

theorem ml91_smooth : type_of% (@LeanOptML.Chapter09.conditionalGradient_rate.{w}) := by
  intro E _ _ _ K oracle f x₁ u H D T hK ho hd hf L hs hx hu hH hT
  have hid (a b : E) : inner ℝ (∇ f a) b = fderiv ℝ f a b := by
    rw [← InnerProductSpace.toDual_apply_apply, gradient,
      LinearIsometryEquiv.apply_symm_apply]
  refine ml91 hK ho hd L.coe_nonneg ?_ ?_ hx hu hH hT
  · intro a _ b _
    rw [hid]
    exact Lemmata.FrankWolfe.add_fderiv_le_of_convexOn hf hs.1 a b
  · intro a _ b _
    rw [hid]
    exact hs.le_quadratic a b

end ML

open Lean in
run_cmd do
  let results := [``oco72, ``one_mem, ``iterates_mem, ``exact_descent, ``oco71, ``oco71_smooth,
    ``online_step, ``ml_weight, ``ml_recursion, ``unit, ``ml_mem, ``ml91, ``ml91_smooth]
  for name in results ++ [``schedule] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "{name} uses unexpected axioms in {axs}"
  logInfo m!"Checked {results.length} Frank–Wolfe signatures and the unit schedule identity."

end BookTests.FrankWolfe
