module

public import LeanOptimization.OnlineControl.ObserverChecks
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanOptimization.OnlineControl.Stabilization

/-!
# Observer decay in a complex eigenbasis

Hazan and Singh, *Introduction to Online Control*, Theorem 12.5.
The change of coordinates can take real states into complex coordinates.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.DiagonalDecay

variable {ι S : Type*} [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The diagonal action contracts in the Euclidean norm, including for nonreal poles. -/
theorem contraction {x y : EuclideanSpace ℂ ι} {a : ι → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (poles : ∀ i, ‖a i‖ ≤ r) (diagonal : ∀ i, y i = a i * x i) :
    ‖y‖ ≤ r * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (poles i) 2) (sq_nonneg _)

/-- Theorem 12.5 for any eigenbasis, in particular a best-conditioned one. -/
theorem observer (F : S →L[ℝ] S) (H : EuclideanSpace ℂ ι →L[ℝ] S)
    (J : S →L[ℝ] EuclideanSpace ℂ ι) (a : ι → ℂ)
    (left : ∀ v, H (J v) = v) (diag : ∀ v i, J (F v) i = a i * J v i)
    {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1) (poles : ∀ i, ‖a i‖ ≤ 1 - δ)
    {e : ℕ → S} (step : ∀ n, e (n+1) = F (e n)) :
    (∀ n : ℕ, ‖e n‖ ≤ ‖H‖ * ‖J‖ * (1 - δ) ^ n * ‖e 0‖) ∧
    ∀ (ε : ℝ) (t : ℕ), 0 < ε →
      δ⁻¹ * Real.log (‖H‖ * ‖J‖ * ‖e 0‖ / ε) ≤ t → ‖e t‖ ≤ ε := by
  have hr := sub_nonneg.mpr hd₁
  have bound : ∀ v, ‖J (F v)‖ ≤ (1 - δ) * ‖J v‖ :=
    fun v => contraction hr poles (diag v)
  have decay := FiniteMemory.observer_decay F H J left hr bound step
  exact ⟨decay, fun _ _ he ht =>
    FiniteMemory.burn_in (mul_nonneg (norm_nonneg H) (norm_nonneg J)) hd₁ decay he
      ((inv_mul_le_iff₀ hd).mp ht)⟩

/-- The compactness step for normalized inverse pairs. In the application,
the closed constraints on pairs are HJ = JH = I and FH = HD, for fixed D.
After normalizing H, only the inverse norm has to be minimized. -/
theorem normalized_minimum {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [ProperSpace E] [ProperSpace V] {s : Set (E × V)} (closed : IsClosed s)
    {p : E × V} (hp : p ∈ s) (unit : ‖p.1‖ = 1) :
    ∃ q ∈ s, ‖q.1‖ = 1 ∧ ∀ z ∈ s, ‖z.1‖ = 1 → ‖q.2‖ ≤ ‖z.2‖ := by
  have compact := ((isCompact_sphere (0 : E) 1).prod
    (isCompact_closedBall (0 : V) ‖p.2‖)).inter_right closed
  have mem (z : E × V) (hz : z ∈ s) (hu : ‖z.1‖ = 1) (hb : ‖z.2‖ ≤ ‖p.2‖) :
      z ∈ (Metric.sphere (0 : E) 1 ×ˢ Metric.closedBall (0 : V) ‖p.2‖) ∩ s :=
    ⟨⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hu,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hb⟩, hz⟩
  obtain ⟨q, hq, best⟩ := compact.exists_isMinOn ⟨p, mem p hp unit le_rfl⟩
    (show Continuous (fun z : E × V => ‖z.2‖) from continuous_snd.norm).continuousOn
  refine ⟨q, hq.2, ?_, ?_⟩
  · simpa only [Metric.mem_sphere, dist_zero_right] using hq.1.1
  · intro z hz hu
    rcases le_total ‖z.2‖ ‖p.2‖ with h | h
    · exact best (mem z hz hu h)
    · exact (best (mem p hp unit le_rfl)).trans h

end LeanOptimization.OnlineControl.DiagonalDecay
