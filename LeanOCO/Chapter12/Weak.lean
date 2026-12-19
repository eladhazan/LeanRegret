module

public import LeanOCO.Chapter07.OfflineRate
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Contextual weak learners and the boosting cascade

Hazan, *Introduction to Online Convex Optimization*, §§12.2–12.4.
The weak learner sees the current context and past feedback. A shared
baseline c allows us to work in arbitrary coordinates. Taking c = 0
recovers the scaling operation in Algorithm 37.
-/

@[expose] public section

namespace LeanOCO.Chapter12

open Finset LeanOCO.Chapter07

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T N : ℕ} {K : Set E} {c : E} {γ D L B R : ℝ} {a : ℕ → A}
variable {H : Set (A → E)} {h : A → E}

/-- A contextual learner sees t + 1 contexts and only t feedback vectors. -/
abbrev Learner (A E : Type*) := (t : ℕ) → (Fin (t+1) → A) → (Fin t → E) → E

def response (W : Learner A E) (a : ℕ → A) (g : ℕ → E) (t : ℕ) : E :=
  W t (fun s => a s.val) (fun s => g s.val)

/-- Definition 12.1, with a fixed comparison policy in place of a
minimum. This also handles classes without an attaining minimizer. -/
structure IsWeak (W : Learner A E) (K : Set E) (c : E) (H : Set (A → E))
    (γ R : ℝ) (T : ℕ) : Prop where
  feasible : ∀ a g, ∀ t < T, response W a g t ∈ K
  compete : ∀ a g, (∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (g t) (x-y) ≤ 1) →
    ∀ h ∈ H, (∑ t ∈ range T, inner ℝ (g t) (response W a g t)) ≤
      γ * (∑ t ∈ range T, inner ℝ (g t) (h (a t))) +
        (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R

/-- The left side can be a realized loss or its expectation.
The comparator uses one fixed mixture over all contexts. -/
theorem linear_hull {z : ℝ} (a : ℕ → A) (g : ℕ → E)
    (hcand : ∀ u ∈ H, z ≤ γ * (∑ t ∈ range T, inner ℝ (g t) (u (a t))) +
      (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R)
    (hh : h ∈ convexHull ℝ H) :
    z ≤ γ * (∑ t ∈ range T, inner ℝ (g t) (h (a t))) +
      (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R := by
  let score := fun p : A → E => ∑ t ∈ range T, inner ℝ (g t) (p (a t))
  let C := (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R
  let S := {p : A → E | z ≤ γ * score p + C}
  have hsub : H ⊆ S := by
    intro p hp
    simpa only [S, Set.mem_ofPred, score, C, add_assoc] using hcand p hp
  have hc : Convex ℝ S := by
    intro p hp q hq s r hs hr' hsr
    change z ≤ γ * score (s • p + r • q) + C
    change z ≤ γ * score p + C at hp
    change z ≤ γ * score q + C at hq
    have he : score (s • p + r • q) = s * score p + r * score q := by
      simp only [score, Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
        sum_add_distrib, mul_sum]
    rw [he]
    calc
      z = s * z + r * z := by rw [← add_mul, hsr, one_mul]
      _ ≤ s * (γ * score p + C) + r * (γ * score q + C) :=
        add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq hr')
      _ = _ := by linear_combination C * hsr
  have hm := convexHull_min hsub hc hh
  simpa only [S, Set.mem_ofPred, score, C, add_assoc] using hm

/-- Linear scores extend the weak guarantee to mixtures of policies.
The same mixture weights must be used at every context. -/
theorem IsWeak.compete_hull {W : Learner A E} (hw : IsWeak W K c H γ R T)
    (a : ℕ → A) (g : ℕ → E)
    (hr : ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (g t) (x-y) ≤ 1)
    (hh : h ∈ convexHull ℝ H) :
    (∑ t ∈ range T, inner ℝ (g t) (response W a g t)) ≤
      γ * (∑ t ∈ range T, inner ℝ (g t) (h (a t))) +
        (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R := by
  exact linear_hull a g (hw.compete a g hr) hh

theorem hull_mem (hc : Convex ℝ K) (hH : ∀ p ∈ H, ∀ x, p x ∈ K)
    (hh : h ∈ convexHull ℝ H) (x : A) : h x ∈ K := by
  have hsub : H ⊆ {p : A → E | p x ∈ K} := fun p hp => hH p hp x
  exact convexHull_min hsub (fun _ hp _ hq _ _ hs hr hsr => hc hp hq hs hr hsr) hh

/-- Amplify about c, so that subtracting the baseline in the weak
guarantee commutes with the scaling. -/
noncomputable def amplify (c : E) (γ : ℝ) (w : E) : E := c + γ⁻¹ • (w - c)

noncomputable def normalize (B : ℝ) (g : ℕ → E) (t : ℕ) : E := B⁻¹ • g t

theorem normalized_range (hB : 0 < L * D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) {g : ℕ → E}
    (hg : ∀ t < T, ‖g t‖ ≤ L) :
    ∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (normalize (L*D) g t) (x-y) ≤ 1 := by
  intro t ht x hx y hy
  rw [normalize, real_inner_smul_left, inv_mul_le_iff₀ hB, mul_one]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul (hg t ht) (hd x hx y hy) (norm_nonneg _) ((norm_nonneg _).trans (hg t ht)))

theorem IsWeak.scaled {W : Learner A E} (hw : IsWeak W K c H γ R T)
    (hγ : 0 < γ) (hB : 0 < L * D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (a : ℕ → A) (g : ℕ → E)
    (hg : ∀ t < T, ‖g t‖ ≤ L) (hh : h ∈ convexHull ℝ H) :
    (∑ t ∈ range T, inner ℝ (g t) (amplify c γ (response W a (normalize (L*D) g) t) -
      h (a t))) ≤ L * D * R / γ := by
  have hcomp := hw.compete_hull a _ (normalized_range hB hd hg) hh
  let w := response W a (normalize (L*D) g)
  change (∑ t ∈ range T, inner ℝ (normalize (L*D) g t) (w t)) ≤ _ at hcomp
  simp only [normalize, real_inner_smul_left, ← mul_sum] at hcomp
  change (∑ t ∈ range T, inner ℝ (g t) (amplify c γ (w t) - h (a t))) ≤ _
  simp only [amplify, inner_sub_right, inner_add_right, real_inner_smul_right,
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hh' := mul_le_mul_of_nonneg_left hcomp hB.le
  rw [mul_inv_cancel_left₀ hB.ne', mul_add, mul_add, mul_left_comm (L*D) γ,
    mul_inv_cancel_left₀ hB.ne', mul_left_comm (L*D) (1-γ), mul_inv_cancel_left₀ hB.ne'] at hh'
  field_simp
  linarith only [hh']

/-- The state after i weak learners, as a function of the example index.
The recursive call fixes the feedback for the next copy. -/
noncomputable def cascade (W : ℕ → Learner A E) (a : ℕ → A) (c : E) (γ B : ℝ)
    (g : ℕ → E → E) : ℕ → ℕ → E
  | 0 => fun _ => c
  | i + 1 =>
    let x := cascade W a c γ B g i
    let s := normalize B (fun t => g t (x t))
    fun t => x t + fwWeight i • (amplify c γ (response (W i) a s t) - x t)

/-- Two loss and context streams agreeing on the past give the same
state on the current example, provided its context also agrees. -/
theorem cascade_causal (W : ℕ → Learner A E) (c : E) (γ B : ℝ)
    {a b : ℕ → A} {g g' : ℕ → E → E} {t : ℕ}
    (ha : ∀ s ≤ t, a s = b s) (hg : ∀ s < t, g s = g' s) (i : ℕ) :
    cascade W a c γ B g i t = cascade W b c γ B g' i t := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    have h₁ : (fun s : Fin (t + 1) => a s.val) = (fun s : Fin (t + 1) => b s.val) :=
      funext fun s => ha _ (Nat.le_of_lt_succ s.isLt)
    have h₂ : (fun s : Fin t => B⁻¹ • g s.val (cascade W a c γ B g i s.val)) =
        (fun s : Fin t => B⁻¹ • g' s.val (cascade W b c γ B g' i s.val)) := by
      funext s
      rw [hg _ s.isLt, ih (fun j hj => ha j (hj.trans s.isLt.le))
          (fun j hj => hg j (hj.trans s.isLt))]
    simp only [cascade, response, normalize, h₁, h₂, ih ha hg]

/-- At every stage the state belongs to the domain dilated by 1/γ
around c. This is the diameter estimate needed for Lemma 12.6. -/
theorem cascade_mem_of_feasible {W : ℕ → Learner A E}
    (hw : ∀ i < N, ∀ a g, ∀ t < T, response (W i) a g t ∈ K)
    (hK : Convex ℝ K) (hc : c ∈ K)
    (a : ℕ → A) (B : ℝ) (g : ℕ → E → E) {t : ℕ} (ht : t < T) {i : ℕ} (hi : i ≤ N) :
    ∃ z ∈ K, cascade W a c γ B g i t = amplify c γ z := by
  induction i with
  | zero => exact ⟨c, hc, by simp [cascade, amplify]⟩
  | succ i ih =>
    obtain ⟨z,hz,he⟩ := ih (Nat.le_of_succ_le hi)
    let w := response (W i) a (normalize B (fun s => g s (cascade W a c γ B g i s))) t
    have hm : w ∈ K := hw i hi _ _ _ ht
    refine ⟨_, hK hz hm (sub_nonneg.mpr (fwWeight_le_one i)) (fwWeight_pos i).le
      (by ring), ?_⟩
    change cascade W a c γ B g i t + fwWeight i • (amplify c γ w - cascade W a c γ B g i t) = _
    rw [he]
    unfold amplify
    module

theorem cascade_mem {W : ℕ → Learner A E} (hw : ∀ i < N, IsWeak (W i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K)
    (a : ℕ → A) (B : ℝ) (g : ℕ → E → E) {t : ℕ} (ht : t < T) {i : ℕ} (hi : i ≤ N) :
    ∃ z ∈ K, cascade W a c γ B g i t = amplify c γ z := by
  exact cascade_mem_of_feasible (N := N) (W := W) (T := T) (γ := γ) (fun i hi => (hw i hi).feasible) hK hc a B g ht hi

end LeanOCO.Chapter12
