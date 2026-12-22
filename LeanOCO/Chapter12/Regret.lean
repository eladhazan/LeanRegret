module

public import LeanOCO.Chapter12.Weak
public import LeanOCO.Chapter02.Descent

/-!
# Smooth regret for the contextual cascade

Hazan, *Introduction to Online Convex Optimization*, Lemma 12.6.
The proof applies unchanged to other smooth upper and lower models.
-/

@[expose] public section

namespace LeanOCO.Chapter12

open Finset LeanOCO.Chapter02 LeanOCO.Chapter07

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T N : ℕ} {K : Set E} {c : E} {γ D L β R : ℝ} {a : ℕ → A}
variable {H : Set (A → E)} {h : A → E} {W : ℕ → Learner A E}
variable {F : ℕ → E → ℝ} {g : ℕ → E → E}

/-- Smooth convex proxy losses and a global bound on their gradients. -/
structure Models (F : ℕ → E → ℝ) (g : ℕ → E → E) (L β : ℝ) (T : ℕ) : Prop where
  lower : ∀ t < T, LowerModelOn Set.univ (F t) (g t) 0
  upper : ∀ t < T, UpperModelOn Set.univ (F t) (g t) β
  bound : ∀ t < T, ∀ x, ‖g t x‖ ≤ L

theorem round_bound (hm : Models F g L β T) (hb : 0 ≤ β) {t : ℕ} (ht : t < T)
    {x w u : E} (hd : ‖w - x‖ ≤ D / γ) {η : ℝ} (hη : 0 ≤ η) :
    F t (x + η • (w - x)) - F t u ≤
      (1 - η) * (F t x - F t u) + η * inner ℝ (g t x) (w - u) +
        β / 2 * (D / γ) ^ 2 * η ^ 2 := by
  have h := hm.upper t ht x (Set.mem_univ _) (x + η • (w - x)) (Set.mem_univ _)
  have hl := hm.lower t ht x (Set.mem_univ _) u (Set.mem_univ _)
  unfold LeanOptimization.SupportsAt at hl
  unfold LeanOptimization.SmoothAt at h
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη] at h
  simp only [inner_sub_right] at hl h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hl hη,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (by positivity : 0 ≤ β / 2 * η^2)]

/-- The smoothness step before applying weak regret. It holds for
each realization of the learner randomness, using only feasibility. -/
theorem cascade_gap (hw : ∀ i < N, ∀ a g, ∀ t < T, response (W i) a g t ∈ K)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (a : ℕ → A) (h : A → E)
    {i : ℕ} (hi : i < N) :
    let x := cascade W a c γ (L*D) g
    let Δ := fun j => ∑ t ∈ range T, (F t (x j t) - F t (h (a t)))
    let v := fun t => g t (x i t)
    let w := response (W i) a (normalize (L*D) v)
    Δ (i+1) ≤ (1 - fwWeight i) * Δ i +
      fwWeight i * (∑ t ∈ range T, inner ℝ (v t) (amplify c γ (w t) - h (a t))) +
      T * (β / 2 * (D / γ)^2 * fwWeight i ^ 2) := by
  let x := cascade W a c γ (L*D) g
  let v t := g t (x i t)
  let w := response (W i) a (normalize (L*D) v)
  let C := β / 2 * (D / γ)^2 * fwWeight i^2
  have hdist (t : ℕ) (ht : t < T) : ‖amplify c γ (w t) - x i t‖ ≤ D / γ := by
    obtain ⟨z,hz,he⟩ := cascade_mem_of_feasible (γ := γ) hw hK hc a (L*D) g ht hi.le
    change x i t = _ at he
    have hz' : w t ∈ K := hw i hi _ _ _ ht
    rw [he, amplify, amplify, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hd _ hz' _ hz) (by positivity)
  refine le_trans (b := ∑ t ∈ range T,
      ((1 - fwWeight i) * (F t (x i t) - F t (h (a t))) +
        fwWeight i * inner ℝ (v t) (amplify c γ (w t) - h (a t)) + C)) ?_ ?_
  · exact sum_le_sum (fun t ht =>
      round_bound hm hb (mem_range.mp ht) (hdist t (mem_range.mp ht)) (fwWeight_pos i).le)
  · apply le_of_eq
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]

/-- The same scalar recurrence controls a deterministic gap and its expectation. -/
theorem gap_rate (hb : 0 ≤ β) (hN : 0 < N) (gap : ℕ → ℝ) (r : ℝ)
    (hs : ∀ i < N, gap (i+1) ≤ (1 - fwWeight i) * gap i + fwWeight i * r +
      T * (β / 2 * (D / γ)^2 * fwWeight i ^ 2)) :
    gap N ≤ 2 * β * D^2 * T / (γ^2 * N) + r := by
  let Δ := fun i => gap i - r
  let C := (T : ℝ) * (β / 2 * (D / γ)^2)
  have hr : ∀ i < N, Δ (i+1) ≤ (1 - fwWeight i) * Δ i + C * fwWeight i ^ 2 := by
    intro i hi
    dsimp only [Δ, C]
    linarith only [hs i hi]
  have hrec := offline_rate (by unfold C; positivity) hr hN
  have he : 4 * C / ((N : ℝ) + 1) ≤ 2 * β * D^2 * T / (γ^2 * N) := by
    refine le_trans (div_le_div_of_nonneg_left (by unfold C; positivity)
      (by positivity : (0 : ℝ) < N) (by linarith : (N : ℝ) ≤ N + 1)) (le_of_eq ?_)
    unfold C
    ring
  exact sub_le_iff_le_add.mp (hrec.trans he)

/-- Lemma 12.6. The comparison policy can be any finite mixture from
the convex hull. Normalization is internal to the cascade. -/
theorem smooth_regret (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) :
    (∑ t ∈ range T, (F t (cascade W a c γ (L*D) g N t) - F t (h (a t)))) ≤
      2 * β * D^2 * T / (γ^2 * N) + L * D * R / γ := by
  let x := cascade W a c γ (L*D) g
  let gap := fun i => ∑ t ∈ range T, (F t (x i t) - F t (h (a t)))
  refine gap_rate (γ := γ) (D := D) (T := T) hb hN gap (L * D * R / γ) ?_
  intro i hi
  let v t := g t (x i t)
  have hcomp := (hw i hi).scaled hγ hB hd a v (fun t ht => hm.bound t ht _) hh
  have hs := cascade_gap (W := W) (N := N) (T := T) (fun j hj => (hw j hj).feasible)
    hK hc hγ hd hb hm a h hi
  exact hs.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hcomp (fwWeight_pos i).le)) le_rfl)

/-- Algorithm 37 projects just the final state. -/
noncomputable def predict (proj : E → E) (W : ℕ → Learner A E) (a : ℕ → A) (c : E)
    (γ B : ℝ) (g : ℕ → E → E) (N t : ℕ) : E :=
  proj (cascade W a c γ B g N t)

/-- Move from proxy losses to actual losses, charging separate costs
for the prediction and the comparator. -/
theorem proxy_regret (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H)
    (hH : ∀ p ∈ H, ∀ x, p x ∈ K)
    {f : ℕ → E → ℝ} {proj : E → E} {C₁ C₂ : ℝ}
    (h₁ : ∀ t < T, ∀ x, f t (proj x) ≤ F t x + C₁)
    (h₂ : ∀ t < T, ∀ u ∈ K, F t u ≤ f t u + C₂) :
    (∑ t ∈ range T, (f t (predict proj W a c γ (L*D) g N t) - f t (h (a t)))) ≤
      2 * β * D^2 * T / (γ^2 * N) + L * D * R / γ + T * (C₁+C₂) := by
  have hs := smooth_regret hw hK hc hγ hB hd hb hm a hN hh
  let x := cascade W a c γ (L*D) g N
  refine le_trans (b := ∑ t ∈ range T, (F t (x t) - F t (h (a t)) + (C₁+C₂))) ?_ ?_
  · refine sum_le_sum (fun t ht => ?_)
    have ht' := mem_range.mp ht
    change f t (proj (x t)) - f t (h (a t)) ≤ _
    linarith only [h₁ t ht' (x t), h₂ t ht' _ (hull_mem hK hH hh (a t))]
  · rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add hs le_rfl

end LeanOCO.Chapter12
