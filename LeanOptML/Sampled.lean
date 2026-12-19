module

public import LeanOptML.Batch
public import LeanOptML.RandomNewton

/-!
# Section 10.4. Newton iterations with the recursive estimator

A uniform table has one row per iteration, one entry per independent
copy, and one letter per level of the recursion. All operators used to
generate a direction can depend on the current iterate.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Finset
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι] [Nonempty ι]
    {K : Set E} {f l : E → ℝ} {g : E → E} {H : E → E → ℝ}
    {x u : E} {L r δ ε : ℝ} {T j n : ℕ}

/-- Write Dᵢ = I − Xᵢ and B = I − H/L. The mean is B, and r = 1 − μ.
The linear map R represents the local norm. The exact Newton direction p
is used only in the proof. -/
structure Samples (K : Set E) (g : E → E) (H : E → E → ℝ) (l : E → ℝ)
    (D : E → ι → E →ₗ[ℝ] E) (L r : ℝ) where
  B : E → E →ₗ[ℝ] E
  R : E → E →ₗ[ℝ] E
  p : E → E
  scale : 0 < L
  nonneg : 0 ≤ r
  lt_one : r < 1
  bound : ∀ a ∈ K, ∀ i, PositiveBound (D a i) 1
  mean : ∀ a ∈ K, ∀ z, sampleMean (fun i => D a i z) = B a z
  spectrum : ∀ a ∈ K, PositiveBound (B a) r
  local_norm : ∀ a ∈ K, ∀ z, H a z = ‖R a z‖
  quadratic : ∀ a ∈ K, ∀ z, ‖R a z‖ ^ 2 = L * (‖z‖^2 - inner ℝ (B a z) z)
  solve : ∀ a ∈ K, L⁻¹ • g a = p a - B a (p a)
  pairing : ∀ a ∈ K, ∀ z, inner ℝ (R a (p a)) (R a z) = inner ℝ (g a) z
  decrement : ∀ a ∈ K, l a = ‖R a (p a)‖

variable {D : E → ι → E →ₗ[ℝ] E}

/-- Average n recursive estimates, each of depth j. -/
noncomputable def direction (D : E → ι → E →ₗ[ℝ] E) (g : E → E) (L : ℝ)
    (j n : ℕ) (a : E) (w : Fin n → Fin j → ι) : E :=
  batch (recursiveEstimator (D a) (L⁻¹ • g a) j) w

theorem direction_accuracy (m : NewtonModel K f g H l u)
    (s : Samples K g H l D L r) (hx : x ∈ K)
    {p : ℝ} (hp : 0 < p) (hj : r^(j+1) ≤ 1/4) (hn : 16 * ((j:ℝ)+1)^2 ≤ p * n) :
    ((univ.filter (fun w : Fin n → Fin j → ι =>
      ¬ GoodDirection g H l x (direction D g L j n x w))).card : ℝ) ≤
      p * Fintype.card (Fin n → Fin j → ι) := by
  by_cases hg : g x = 0
  · have allgood (v : E) : GoodDirection g H l x v := fun h => (h hg).elim
    simp only [allgood, not_true_eq_false, filter_false, card_empty, Nat.cast_zero]
    positivity
  have hn' : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hn
    exact (not_lt.mpr hn) (by positivity)
  have hl := m.pos x hx hg
  let F := recursiveEstimator (D x) (L⁻¹ • g x) j
  have hb (i : Fin j → ι) : ‖s.R x (F i)‖ ≤ ((j : ℝ)+1) * l x := by
    rw [s.decrement x hx]
    exact recursiveEstimator_local_norm (s.bound x hx) (s.spectrum x hx) s.lt_one.le
      s.scale.le (fun a => ‖s.R x a‖) (fun _ => norm_nonneg _) (s.quadratic x hx)
      (s.solve x hx) j i
  have h : ‖s.R x (s.p x - sampleMean F)‖ ≤ l x / 4 := by
    have he := recursiveEstimator_local (s.mean x hx) (s.spectrum x hx) s.nonneg s.lt_one.le
      s.scale.le (fun a => ‖s.R x a‖) (fun _ => norm_nonneg _) (s.quadratic x hx)
      (s.solve x hx) j
    rw [s.decrement x hx]
    refine he.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hj (norm_nonneg (s.R x (s.p x)))]
  refine le_trans ?_ (batch_accuracy (s.R x) F hn' hp hl hb h hn)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  apply lt_of_not_ge
  intro he
  exact (mem_filter.mp hw).2 (good_of_error m hx (s.local_norm x hx)
    (s.pairing x hx) (s.decrement x hx) he)

/-- With the stated batch size the output guarantee holds with probability
at least 1 − δ. The conclusion counts bad tables over the whole run. -/
theorem sampled_newton_rate (m : NewtonModel K f g H l u)
    (s : Samples K g H l D L r) (hx : x ∈ K)
    (hδ : 0 < δ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hj : r^(j+1) ≤ 1/4) (hn : 16 * ((j : ℝ) + 1)^2 * T / δ ≤ n)
    (hT : 1024 * (f x - f u) + 64 * Real.log (1/ε) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin T → Fin n → Fin j → ι =>
      ε < f (randomNewton g (fun _ => direction D g L j n) x w T) - f u)).card : ℝ) ≤
      δ * Fintype.card (Fin T → Fin n → Fin j → ι) := by
  refine randomNewton_rate m hx ?_ hδ hε h1 hT
  intro t ht' a ha
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  refine direction_accuracy m s ha (div_pos hδ ht) hj ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm δ]
  exact (div_le_iff₀ hδ).mp hn

end LeanOptML.Chapter10
