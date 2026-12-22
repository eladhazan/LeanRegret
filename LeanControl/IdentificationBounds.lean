module

public import LeanControl.FittedDAC
public import LeanControl.ShortBounds

/-!
# The sample size and step size in Chapter 8

We keep the block length k+1 in the experiment. Only the logarithm
in the sample bound changes. For fitted GPC the looser Lipschitz
bound gives the step size obtained by doubling the scale in Theorem 7.2
at stability parameter 2γ.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification

open Finset
noncomputable section

section
open Concentration Real Matrix
open scoped Matrix.Norms.L2Operator Classical

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
  {k n : ℕ} {γ κ Δ ε : ℝ}

/-- Theorem 8.1 with k inside the logarithm, for positive dimensions. -/
theorem identify_book [Nonempty X] [Nonempty U] (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 1 ≤ γ) (hκ : 1 ≤ κ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < Δ) (hd' : Δ ≤ 1)
    (gain : ∀ T, HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) T γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (rank : (blocks k 0 (moments A B)).rank = Fintype.card X)
    (gram : let C := blocks k 0 (moments A B)
            ∀ z, ‖((C * Cᵀ)⁻¹).toEuclideanLin z‖ ≤ κ * ‖z‖)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (fit : ∀ ω, let H := fun j => estimate A B w n k j ω
                IsFrobFit (est ω) (blocks k 0 H) (blocks k 1 H))
    (budget : 4608 * (Fintype.card U : ℝ)^2 * γ^4 * k * κ / ε^2 *
      log (((Fintype.card X : ℝ) + Fintype.card U) * k / Δ) ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖estimate A B w n k 0 ω - B‖ ∨
      ε < ‖est ω - A‖}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  apply identify_azuma A B w hn hk hγ hκ he he' hd hd' gain hb hw rank gram est fit
  have hX : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hU : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  have d : (2 : ℝ) ≤ (Fintype.card X : ℝ) + Fintype.card U := by linarith
  have hl := ShortBounds.lag_log d (show (1:ℝ) ≤ k by exact_mod_cast hk) hd hd'
  unfold logSize
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  convert budget using 1 <;> ring

end

/-- The fitted step uses the original estimate at a Lipschitz upper bound
between L and 2L. This choice does not depend on the loss sequence. -/
private theorem calibrate {L γ b : ℝ} (hL : 0 < L) (hg : 1 ≤ γ) (hb : 1 ≤ b) (h : ℕ) :
    ∃ l : ℝ, L ≤ l ∧ l ≤ 2 * L ∧ fittedScale l h γ b = 8 * L * γ * b^2 * h := by
  have hx : 1 ≤ γ * b^2 := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ hb)
  have den : 0 < 1 + 2 * γ * b^2 := by linarith
  refine ⟨4 * L * γ * b^2 / (1 + 2 * γ * b^2), ?_, ?_, ?_⟩
  · apply (le_div_iff₀ den).mpr
    linarith only [mul_le_mul_of_nonneg_left hx hL.le, hL]
  · apply (div_le_iff₀ den).mpr
    linarith only [hL]
  · unfold fittedScale
    field_simp
    <;> ring

variable {E F P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {h T : ℕ} {γ ε r R L D : ℝ}
  {M : Fin h → P →ₗ[ℝ] E →ₗ[ℝ] F}

variable {A Â : E →L[ℝ] E} {B B' : F →L[ℝ] E}
  {x y w X : ℕ → E} {u : ℕ → F}
  {m g : ℕ → P} {q : P} {K : Set P} {c : ℕ → E × F → ℝ}

/-- Lemma 8.5 with the stated GPC update. The constants on the right
are independent of the fitted matrices and the horizon. -/
theorem fitted_policy_book
    (hT : 0 < T) (hh : 0 < h) (hL : 0 < L) (hD : 0 < D)
    (hA : ‖Â - A‖ ≤ ε) (hB : ‖B' - B‖ ≤ ε) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hr : 0 ≤ r) (hg : 1 ≤ γ)
    (gain : HasGain (fun _ => A.toLinearMap.toAddMonoidHom) T γ)
    (init : x 0 = 0) (actual : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t)
    (noise : ∀ t < T, ‖w t‖ ≤ 1)
    (radius : γ * (‖B‖ * (r*2) + 1) + r*2 ≤ R) (small : ε * R ≤ 1)
    (stable : 2 * γ * ε ≤ 1)
    (op : ∀ j p v, ‖M j p v‖ ≤ ‖p‖ * ‖v‖)
    (budget : ∀ p ∈ K, (∑ j, ‖lagBlock op j p‖) ≤ r)
    (diam : ∀ p ∈ K, ∀ p' ∈ K, ‖p - p'‖ ≤ D) (cv : Convex ℝ K)
    (lip : ∀ t < T, ∀ a z, |c t a - c t z| ≤ L * ‖a - z‖)
    (act : ∀ t < T, u t = history M (residual Â B' x u) 1 t (m t))
    (update : IsProjectedRun K T
      (fun _ => D / (8 * L * γ * (max 1 ‖B'‖)^2 * h * Real.sqrt T)) m g)
    (support : ∀ t < T, ∀ p, let l := dacLoss Â B' M c (residual Â B' x u) t
      l (m t) + inner ℝ (g t) (p - m t) ≤ l p) :
    let b := 1 + ‖B‖
    (∑ t ∈ range T, c t (x t, u t)) - (⨅ p : K, ∑ t ∈ range T, dacLoss A B M c w t p) ≤
      D * (fittedScale (2 * L) h γ b + 2 * L * (2 * γ) ^ 2 * (b * (2 * h))) * Real.sqrt T +
      T * (2 * L * (2 * γ * (2 + b * r) + r) * (ε * R)) := by
  have hγ : 0 ≤ γ := zero_le_one.trans hg
  obtain ⟨l, hlo, hhi, heq⟩ := calibrate hL hg (le_max_left 1 ‖B'‖) h
  rw [← heq] at update
  have lips (t : ℕ) (ht : t < T) (a z : E × F) :
      |c t a - c t z| ≤ l * ‖a - z‖ :=
    (lip t ht a z).trans (mul_le_mul_of_nonneg_right hlo (norm_nonneg _))
  have hR : 0 ≤ R := le_trans (by positivity) radius
  refine (fitted_policy_regret hT hh (hL.trans_le hlo) hD hA hB hε hε' hr hγ
    gain init actual noise radius small stable op budget diam cv lips act update support).trans ?_
  dsimp only [fittedScale]
  gcongr

end
end LeanOptimization.OnlineControl.Identification
