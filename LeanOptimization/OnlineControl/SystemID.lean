module

public import LeanOptimization.OnlineControl.Concentration
public import LeanOptimization.OnlineControl.Reconstruction

/-!
# A corrected identification guarantee

Algorithm 5, Theorem 8.1. The disturbances are fixed before the probe
cube is sampled. In particular they cannot encode earlier probes. See
Identification.half_fail for what goes wrong under the weaker assumption.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Identification
open Finset Concentration
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
  [Nonempty U] {k n : ℕ} {R γ σ δ : ℝ}

/-- Simultaneous Frobenius errors for both estimated matrices.
The moment tolerance δ is a free choice below σ / √k. The only
optimization hypothesis is Algorithm 5's least-squares criterion. -/
theorem identify (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hR : 0 < R) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (bounded : ∀ ω : Cube (n*(k+1)) U, ∀ p ≤ n*(k+1), energy (state A B w ω p) ≤ R)
    (op : Bounded A γ) (cond : Excited (blocks k 0 (moments A B)) σ)
    (small : Real.sqrt k * δ < σ)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (fit : ∀ ω, let H := fun j => estimate A B w n k j ω
                ∀ V : Matrix X X ℝ, ‖blocks k 1 H - est ω * blocks k 0 H‖ ≤
                  ‖blocks k 1 H - V * blocks k 0 H‖) :
    (↑(#{ω : Cube (n*(k+1)) U | δ < ‖estimate A B w n k 0 ω - B‖ ∨
      2 * (1 + γ) * (Real.sqrt k * δ) / (σ - Real.sqrt k * δ) < ‖est ω - A‖}) : ℝ) /
      Fintype.card (Cube (n*(k+1)) U) ≤
        Fintype.card (Fin (k+1) × U) * Real.exp (1/2 - n * δ^2 / (4 * Fintype.card U * R)) := by
  refine le_trans ?_ (moment_tail A B w hn hR hδ bounded)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! good
  have b := reconstruct (H := fun j => estimate A B w n k j ω)
    hγ hδ.le op cond small (fun j hj => good ⟨j,Nat.lt_succ_of_le hj⟩) (fit ω A)
  exact (mem_filter.mp hω).2.elim (not_lt_of_ge b.1) (not_lt_of_ge b.2)

/-- A common target error ε for both matrix estimates. Setting the
moment tolerance to εσ / (4(1+γ)√k) suffices. -/
theorem uniform_target {ε : ℝ} (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hR : 0 < R) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hs : σ ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1)
    (bounded : ∀ ω : Cube (n*(k+1)) U, ∀ p ≤ n*(k+1), energy (state A B w ω p) ≤ R)
    (op : Bounded A γ) (cond : Excited (blocks k 0 (moments A B)) σ)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (fit : ∀ ω, let H := fun j => estimate A B w n k j ω
                ∀ V : Matrix X X ℝ, ‖blocks k 1 H - est ω * blocks k 0 H‖ ≤
                  ‖blocks k 1 H - V * blocks k 0 H‖) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖estimate A B w n k 0 ω - B‖ ∨
      ε < ‖est ω - A‖}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤
        Fintype.card (Fin (k+1) × U) * Real.exp (1/2 -
          n * ε^2 * σ^2 / (64 * Fintype.card U * R * k * (1+γ)^2)) := by
  let δ := ε * σ / (4 * (1+γ) * Real.sqrt k)
  have hδ : 0 < δ := by unfold δ; positivity
  have hroot : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have raw : δ ≤ ε := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ he.le
    exact hs.trans (one_le_mul_of_one_le_of_one_le (by linarith) hroot)
  have id : 4 * (1+γ) * (Real.sqrt k * δ) = ε * σ := by
    unfold δ
    field_simp
  have scale : Real.sqrt k * δ ≤ σ / 2 := by
    have nonneg : 0 ≤ γ * (Real.sqrt k * δ) := by positivity
    nlinarith only [id, nonneg, mul_le_of_le_one_left hσ.le he', hσ]
  have small : Real.sqrt k * δ < σ := by linarith
  have bd : 2 * (1+γ) * (Real.sqrt k * δ) / (σ - Real.sqrt k * δ) ≤ ε := by
    rw [div_le_iff₀ (sub_pos.mpr small)]
    linarith only [id, mul_le_mul_of_nonneg_left scale he.le]
  have rate : n * δ^2 / (4 * Fintype.card U * R) =
      n * ε^2 * σ^2 / (64 * Fintype.card U * R * k * (1+γ)^2) := by
    unfold δ
    rw [div_pow, mul_pow (4 * (1 + γ)), Real.sq_sqrt (by positivity)]
    have hcard : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
    field_simp
    ring
  have b := identify A B w hn hR hδ hγ bounded op cond small est fit
  rw [rate] at b
  refine le_trans ?_ b
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.imp (lt_of_le_of_lt raw)
    (lt_of_le_of_lt bd)⟩

/-- Corrected Theorem 8.1 with a block count for confidence 1−Δ.
In the usual Gramian convention one may take σ² = 1/κ.
The proof never calls matrix Azuma. -/
theorem sample_bound {ε Δ : ℝ} (A : Matrix X X ℝ) (B : Matrix X U ℝ) (w : ℕ → X → ℝ)
    (hn : 0 < n) (hk : 0 < k) (hγ : 0 < γ) (hσ : 0 < σ) (hs : σ ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < Δ)
    (gain : HasGain (fun _ => A.toEuclideanLin.toAddMonoidHom) (n*(k+1)) γ)
    (hb : ∀ z, ‖B.toEuclideanLin z‖ ≤ ‖z‖)
    (hw : ∀ t < n*(k+1), ‖WithLp.toLp 2 (w t)‖ ≤ 1)
    (op : Bounded A γ) (cond : Excited (blocks k 0 (moments A B)) σ)
    (est : Cube (n*(k+1)) U → Matrix X X ℝ)
    (fit : ∀ ω, let H := fun j => estimate A B w n k j ω
                ∀ V : Matrix X X ℝ, ‖blocks k 1 H - est ω * blocks k 0 H‖ ≤
                  ‖blocks k 1 H - V * blocks k 0 H‖)
    (budget : 256 * (Fintype.card U : ℝ)^2 * γ^2 * k * (1+γ)^2 / (ε^2 * σ^2) *
      (1/2 + Real.log (((k : ℝ)+1) * Fintype.card U / Δ)) ≤ n) :
    (↑(#{ω : Cube (n*(k+1)) U | ε < ‖estimate A B w n k 0 ω - B‖ ∨
      ε < ‖est ω - A‖}) : ℝ) / Fintype.card (Cube (n*(k+1)) U) ≤ Δ := by
  have hc : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (uniform_target A B w hn hk (R := 4 * Fintype.card U * γ^2) (by positivity)
    hγ.le hσ hs he he' (state_energy A B w gain hb hw) op cond est fit).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_succ]
  have aux : 1/2 + Real.log (((k : ℝ)+1) * Fintype.card U / Δ) ≤
      n * ε^2 * σ^2 / (64 * Fintype.card U * (4 * Fintype.card U * γ^2) * k * (1+γ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at budget
    convert budget using 1 <;> ring
  rw [← le_div_iff₀' (by positivity), ← Real.le_log_iff_exp_le (by positivity),
    ← inv_div (((k : ℝ)+1) * Fintype.card U) Δ, Real.log_inv]
  linarith only [aux]

end
end LeanOptimization.OnlineControl.Identification
