module

public import LeanOCO.Chapter12.Extension
public import LeanOCO.Chapter12.Regret
public import LeanOCO.Chapter02.Reduction

/-!
# Online boosting against a convex hull of policies

Hazan, *Introduction to Online Convex Optimization*, Theorem 12.5.
We apply the cascade to the ball-smoothed penalty with its full 2G
Lipschitz constant. The book balances smoothing error and curvature using the dimension.
-/

@[expose] public section

namespace LeanOCO.Chapter12

open Finset MeasureTheory LeanOCO.Chapter02
open scoped NNReal Gradient

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {T N : ℕ} {K : Set E} {c : E} {γ D δ R : ℝ} {G : ℝ≥0}
variable {H : Set (A → E)} {h : A → E} {W : ℕ → Learner A E}
variable {p : E → E} {f : ℕ → E → ℝ}
local notation "d" => (Module.finrank ℝ E : ℝ)

/-- The gradient used in line 10 before normalization. -/
noncomputable def feedback (p : E → E) (G : ℝ≥0) (δ : ℝ) (f : ℕ → E → ℝ)
    (t : ℕ) : E → E := ∇ (extension μ p G δ (f t))

theorem extension_models (hp : ∀ x, IsProjection K x (p x)) (hK : Convex ℝ K)
    (hδ : 0 < δ) (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hl : ∀ t < T, LipschitzWith G (f t)) :
    Models (fun t => extension μ p G δ (f t)) (feedback μ p G δ f) (2 * G)
      (d * (2 * G) / δ) T := by
  have hm (t : ℕ) (ht : t < T) := ballSmooth_models μ hδ (penalty_lipschitz hp (hl t ht) G)
    (convex_univ (𝕜 := ℝ) (E := E)) (α := 0) (by
      intro z _
      rw [strongConvexOn_zero]
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      have h := (penalty_convex hp hK (hf t ht) G).2 (Set.mem_univ (x+z)) (Set.mem_univ (y+z))
        ha hb hab
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at h
      exact h)
  refine ⟨fun t ht => (hm t ht).1, fun t ht => ?_, fun t ht x => ?_⟩
  · simpa only [feedback, extension, NNReal.coe_add, two_mul] using (hm t ht).2
  · unfold feedback extension
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
    simpa only [NNReal.coe_add, two_mul] using
      norm_fderiv_le_of_lipschitz (x₀ := x) ℝ
        (ballSmooth_lipschitz μ hδ (penalty_lipschitz hp (hl t ht) G))

/-- Algorithm 37. If the center is zero this uses the book's rescaling.
The feedback range is at most 2GD, so we divide by 2GD before passing
the linear functions to the weak learners. -/
noncomputable def boost (p : E → E) (W : ℕ → Learner A E) (a : ℕ → A) (c : E)
    (γ D δ : ℝ) (G : ℝ≥0) (f : ℕ → E → ℝ) (N : ℕ) : ℕ → E :=
  predict p W a c γ (2 * G * D) (feedback μ p G δ f) N

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem boost_mem (hp : ∀ x, IsProjection K x (p x)) (W : ℕ → Learner A E)
    (a : ℕ → A) (c : E) (γ D δ : ℝ) (G : ℝ≥0) (f : ℕ → E → ℝ) (N t : ℕ) :
    boost μ p W a c γ D δ G f N t ∈ K := (hp _).mem

variable [Nontrivial E]

theorem boost_regret (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hG : 0 < G) (hD : 0 < D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hp : ∀ x, IsProjection K x (p x))
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ p ∈ H, ∀ x, p x ∈ K)
    (hδ : 0 < δ) :
    (∑ t ∈ range T, (f t (boost μ p W a c γ D δ G f N t) - f t (h (a t)))) ≤
      4 * d * G * D^2 * T / (δ * γ^2 * N) + 2 * G * D * R / γ +
        2 * G * T * (δ * d / (d+1)) := by
  have hs := proxy_regret hw hK hc hγ (by positivity : 0 < 2 * (G : ℝ) * D) hd
    (by positivity) (extension_models μ hp hK hδ hf hl) a hN hh hH (proj := p)
    (f := f) (C₁ := 0) (C₂ := 2 * G * (δ * d / (d+1))) (by
      intro t ht x
      rw [add_zero]
      exact projection_le_extension μ hp hK hδ (hf t ht) (hl t ht) x) (by
      intro t ht u hu
      have he := (abs_le.mp (extension_error μ hp hK hδ (hf t ht) (hl t ht) G hu)).2
      linarith only [he])
  exact hs.trans_eq (by ring)

/-- A convenient radius. Keeping γ outside the square root compensates
for the diameter of the rescaled points. -/
noncomputable def radius (D γ : ℝ) (N : ℕ) : ℝ := 2 * D / (γ * Real.sqrt N)

/-- An alternative radius independent of the dimension gives a bound
with coefficient 4d using the mean distance within the smoothing ball. -/
theorem boost_tuned (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ p ∈ H, ∀ x, p x ∈ K) :
    (∑ t ∈ range T, (f t (boost μ (projection ⟨c,hc⟩ hcl hK) W a c γ D
      (radius D γ N) G f N t) - f t (h (a t)))) ≤
      4 * d * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  have hδ : 0 < radius D γ N := by unfold radius; positivity
  have hs := boost_regret μ hw hK hc hγ hG hD hd (projection_spec ⟨c,hc⟩ hcl hK)
    hf hl a hN hh hH hδ
  have hdim : 1 ≤ d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hz : radius D γ N * d / (d+1) ≤ radius D γ N * d / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  refine hs.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 2 * (G : ℝ) * T by positivity))).trans_eq ?_)
  unfold radius
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- The two costs at the book radius contribute 4√m and 2√m respectively,
in units of GDT/(γ√N). This identity also applies to the expected bound. -/
theorem book_radius_cost {m : ℝ} (hm : 0 < m) (hD : 0 < D) (hγ : 0 < γ)
    (hN : 0 < N) (G R : ℝ) (T : ℕ) :
    let δ := D * Real.sqrt m / (γ * Real.sqrt N)
    2 * (m * (2 * G) / δ) * D^2 * T / (γ^2 * N) + 2 * G * D * R / γ +
      T * (2 * G * δ) =
      6 * Real.sqrt m * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  intro δ
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hu := Real.sqrt_pos.mpr hm
  have hv := Real.sqrt_pos.mpr hn
  have eu := Real.sq_sqrt hm.le
  have ev := Real.sq_sqrt hn.le
  unfold δ
  generalize Real.sqrt m = u at hu eu ⊢
  generalize Real.sqrt (N : ℝ) = v at hv ev ⊢
  rw [← eu, ← ev]
  field_simp; ring

/-- Theorem 12.5 with δ = D√d/(γ√N) and leading coefficient 6√d.
Projection adds no error and the comparator costs at most 2Gδ per round. -/
theorem boost_book (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ p ∈ H, ∀ x, p x ∈ K) :
    (∑ t ∈ range T, (f t (boost μ (projection ⟨c,hc⟩ hcl hK) W a c γ D
      (D * Real.sqrt d / (γ * Real.sqrt N)) G f N t) - f t (h (a t)))) ≤
      6 * Real.sqrt d * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  let δ := D * Real.sqrt d / (γ * Real.sqrt N)
  let p := projection ⟨c,hc⟩ hcl hK
  have hp : ∀ x, IsProjection K x (p x) := projection_spec ⟨c,hc⟩ hcl hK
  have hdim : 0 < d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs := proxy_regret hw hK hc hγ (by positivity : 0 < 2 * (G : ℝ) * D) hd
    (by positivity) (extension_models μ hp hK hδ hf hl) a hN hh hH (proj := p)
    (f := f) (C₁ := 0) (C₂ := 2 * G * δ) (by
      intro t ht x
      rw [add_zero]
      exact projection_le_extension μ hp hK hδ (hf t ht) (hl t ht) x) (by
      intro t ht u hu
      have he := (abs_le.mp (extension_error_book μ hp hδ (hl t ht) hu)).2
      linarith only [he])
  rw [zero_add] at hs
  exact hs.trans_eq (book_radius_cost hdim hD hγ hN G R T)

end LeanOCO.Chapter12
