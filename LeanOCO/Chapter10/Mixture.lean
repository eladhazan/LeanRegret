module

public import LeanOCO.Chapter04.ExpConcave
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Adaptive regret and the exp-concave mixture

Hazan, *Introduction to Online Convex Optimization*, §§10.2–10.5.
For the history algorithms rounds and expert start dates are one-based.
The closed interval [r,s] is represented by Ico r (s+1).
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset Real LeanOCO.Chapter04

variable {ι E : Type*} {S : Finset ι} {p q l : ι → ℝ} {α : ℝ}

/-- Strictly positive probability weights on the current working set.
Coordinates outside the working set play no role. -/
structure Weights (S : Finset ι) (p : ι → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < p i
  mass : ∑ i ∈ S, p i = 1

theorem Weights.nonempty (hp : Weights S p) : S.Nonempty := by
  by_contra h
  have he := hp.mass
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at he
  exact zero_ne_one he

theorem Weights.le_one (hp : Weights S p) {i : ι} (hi : i ∈ S) : p i ≤ 1 :=
  (single_le_sum (fun j hj => (hp.pos j hj).le) hi).trans_eq hp.mass

/-- Exponential reweighting before the share, birth or pruning step. -/
noncomputable def posterior (S : Finset ι) (α : ℝ) (p l : ι → ℝ) (i : ι) : ℝ :=
  p i * exp (-α * l i) / ∑ j ∈ S, p j * exp (-α * l j)

theorem Weights.den_pos (hp : Weights S p) (α : ℝ) (l : ι → ℝ) :
    0 < ∑ j ∈ S, p j * exp (-α * l j) :=
  sum_pos (fun i hi => mul_pos (hp.pos i hi) (exp_pos _)) hp.nonempty

theorem Weights.posterior (hp : Weights S p) (α : ℝ) (l : ι → ℝ) :
    Weights S (posterior S α p l) := by
  have hz := hp.den_pos α l
  refine ⟨fun i hi => div_pos (mul_pos (hp.pos i hi) (exp_pos _)) hz, ?_⟩
  unfold LeanOCO.Chapter10.posterior
  rw [← sum_div, div_self hz.ne']

/-- The restarted learner starting at time r incurs at most B regret
on every prefix of its own run, including against any fixed comparator. -/
def RestartBound (K : Set E) (f : ℕ → E → ℝ) (a : ℕ → ℕ → E) (T : ℕ) (B : ℝ) : Prop :=
  ∀ r s : ℕ, 1 ≤ r → r ≤ s → s ≤ T → ∀ u ∈ K,
    ∑ t ∈ Ico r (s+1), (f t (a t r) - f t u) ≤ B

/-- Definition 10.2 as an upper-bound predicate. This avoids any
attainment or compactness requirement on the comparator set. -/
def AdaptiveLE (K : Set E) (f : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) (B : ℝ) : Prop :=
  ∀ r s : ℕ, 1 ≤ r → r ≤ s → s ≤ T → ∀ u ∈ K,
    ∑ t ∈ Ico r (s+1), (f t (x t) - f t u) ≤ B

/-- The supremum over intervals in Definition 10.2. The inner
infimum also covers domains where a best comparator is not attained. -/
noncomputable def adaptiveRegret (K : Set E) (f : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) : ℝ :=
  sSup {z | ∃ r s : ℕ, 1 ≤ r ∧ r ≤ s ∧ s ≤ T ∧
    z = (∑ t ∈ Ico r (s+1), f t (x t)) - ⨅ u : K, ∑ t ∈ Ico r (s+1), f t u.val}

theorem AdaptiveLE.bound {K : Set E} {f : ℕ → E → ℝ} {x : ℕ → E} {T : ℕ} {B : ℝ}
    (h : AdaptiveLE K f x T B) (hK : K.Nonempty) (hT : 1 ≤ T) :
    adaptiveRegret K f x T ≤ B := by
  let _ : Nonempty K := ⟨⟨hK.choose, hK.choose_spec⟩⟩
  apply csSup_le
  · exact ⟨_,1,1,le_rfl,le_rfl,hT,rfl⟩
  · rintro z ⟨r,s,hr,hrs,hs,rfl⟩
    apply sub_le_comm.mp
    apply le_ciInf
    intro u
    have hu := h r s hr hrs hs u u.property
    rw [sum_sub_distrib] at hu
    exact sub_le_comm.mp hu

/-- Add the cost of competing with one expert to its own regret. -/
theorem transfer_regret {r s : ℕ} {a b c : ℕ → ℝ} {B M : ℝ}
    (h₁ : ∑ t ∈ Ico r (s+1), (a t - b t) ≤ M)
    (h₂ : ∑ t ∈ Ico r (s+1), (b t - c t) ≤ B) :
    ∑ t ∈ Ico r (s+1), (a t - c t) ≤ B + M := by
  simp only [sum_sub_distrib] at *
  linarith

variable [AddCommGroup E] [Module ℝ E] {K : Set E} {f : E → ℝ} {a : ι → E}

/-- The prediction returned to the environment. -/
noncomputable def mix (S : Finset ι) (p : ι → ℝ) (a : ι → E) : E :=
  ∑ i ∈ S, p i • a i

theorem Weights.mix_mem (hp : Weights S p) (hK : Convex ℝ K) (ha : ∀ i ∈ S, a i ∈ K) :
    mix S p a ∈ K :=
  hK.sum_mem (fun i hi => (hp.pos i hi).le) hp.mass ha

/-- The raw log-potential estimate behind Lemma 10.4 and Proposition 10.8. -/
theorem Weights.loss_step (hp : Weights S p) (hf : ExpConcaveOn K α f)
    (ha : ∀ i ∈ S, a i ∈ K) {i : ι} (hi : i ∈ S) :
    α * (f (mix S p a) - f (a i)) ≤
      log (LeanOCO.Chapter10.posterior S α p (fun j => f (a j)) i) - log (p i) := by
  let Z := ∑ j ∈ S, p j * exp (-α * f (a j))
  have hz : 0 < Z := hp.den_pos α (fun j => f (a j))
  have hj : Z ≤ exp (-α * f (mix S p a)) := by
    unfold ExpConcaveOn at hf
    exact hf.le_map_sum (w := p) (fun j hj => (hp.pos j hj).le) hp.mass ha
  have hl := log_le_log hz hj
  rw [log_exp] at hl
  change _ ≤ log (p i * exp (-α * f (a i)) / Z) - log (p i)
  rw [log_div (mul_pos (hp.pos i hi) (exp_pos _)).ne' hz.ne',
    log_mul (hp.pos i hi).ne' (exp_pos _).ne', log_exp]
  linarith only [hl]

end LeanOCO.Chapter10
