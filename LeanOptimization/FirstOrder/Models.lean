module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

/-!
# Fixed-comparator regret and first-order models

Pointwise inequalities let a proof use only the played points and the one
comparator in the conclusion. Domain-wide models provide those inequalities
for every pair of feasible points.
-/

@[expose] public section

namespace LeanOptimization
open Finset

/-- Cumulative regret relative to one comparator, over rounds 0 through T-1. -/
noncomputable abbrev regret {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) (u : E) : ℝ :=
  ∑ t ∈ range T, (f t (x t) - f t u)

theorem regret_eq_sub {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (T : ℕ) (u : E) :
    regret f x T u = (∑ t ∈ range T, f t (x t)) - ∑ t ∈ range T, f t u :=
  sum_sub_distrib (fun t => f t (x t)) (fun t => f t u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic lower support at x, tested only at u. -/
abbrev SupportsAt (f : E → ℝ) (α : ℝ) (x g u : E) : Prop :=
  f x + inner ℝ g (u - x) + α / 2 * ‖u - x‖ ^ 2 ≤ f u

/-- Quadratic upper model at x, tested only at u. -/
abbrev SmoothAt (f : E → ℝ) (β : ℝ) (x g u : E) : Prop :=
  f u ≤ f x + inner ℝ g (u - x) + β / 2 * ‖u - x‖ ^ 2

def LowerModelOn (K : Set E) (f : E → ℝ) (g : E → E) (α : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, SupportsAt f α x (g x) y

def UpperModelOn (K : Set E) (f : E → ℝ) (g : E → E) (β : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, SmoothAt f β x (g x) y

variable {f : E → ℝ} {x g u : E} {α : ℝ}

@[simp] theorem supportsAt_zero :
    SupportsAt f 0 x g u ↔ f x + inner ℝ g (u - x) ≤ f u := by
  simp [SupportsAt]

theorem SupportsAt.gap (h : SupportsAt f α x g u) :
    f x - f u + α / 2 * ‖x - u‖ ^ 2 ≤ inner ℝ g (x - u) := by
  unfold SupportsAt at h
  rw [norm_sub_rev u, ← neg_sub x u, inner_neg_right] at h
  linarith only [h]

theorem SupportsAt.linear_gap (h : SupportsAt f 0 x g u) :
    f x - f u ≤ inner ℝ g (x - u) := by
  simpa using h.gap

end LeanOptimization
