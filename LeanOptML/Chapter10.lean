module

meta import LeanOCO.BookAliases

public import LeanOptimization.SecondOrder.Local
public import LeanOptimization.SecondOrder.Preconditioned
public import LeanOptML.NewtonLocal
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Chapter 10 · Robust Newton and fixed preconditioning

Iteration zero is the initial point. A direction can change at every
iteration. Only its two directional bounds at the current iterate enter
the proof. The two kinds of progress may occur in arbitrary order.
-/

@[expose] public section

namespace LeanOptML.Chapter10

open Real LeanOptimization
open scoped Classical

/-- Damping uses the available pairing of the gradient and direction. -/
noncomputable def damping (q : ℝ) : ℝ :=
  LeanOptimization.Newton.conservative q

run_cmd LeanOCO.bookAliases `LeanOptimization.Newton.conservative `LeanOptML.Chapter10.damping [`_proof_1, `_proof_2, `eq_1]

/-- The trial step is short enough to invoke the local Taylor estimate. -/
theorem short_step {q r : ℝ} (hq : 0 < q) (hr : r^2 ≤ 2*q) :
    0 < damping q ∧ damping q ≤ 1/8 ∧ damping q * r ≤ 1/4 := by
  obtain ⟨hp,hs⟩ := Newton.conservative_policy.short hq hr
  exact ⟨hp, min_le_left _ _, hs⟩

/-- Lemma 10.6. A damped step decreases the gap by a fixed amount. -/
theorem damped_decrease {q h h' : ℝ} (hq : 0 < q) (hd : 1/8 ≤ √q)
    (ht : h' - h ≤ -(damping q) * q / 2) : h' ≤ h - 1/1024 := by
  have hp := Real.sqrt_pos.mpr hq
  have hu : 1/(64*√q) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd]
  have he : damping q * q = √q / 64 := by
    rw [damping.eq_1, min_eq_right hu, div_mul_eq_mul_div, div_eq_div_iff (by positivity)
      (by norm_num)]
    linarith only [Real.sq_sqrt hq.le]
  linarith only [ht, he, hd]

/-- Every step either gives a fixed decrease or a contraction from a gap
of at most one. A stopped trajectory at its minimum also satisfies this. -/
def Progress (h h' : ℝ) : Prop :=
  h' ≤ h - 1/1024 ∨ (h ≤ 1 ∧ h' ≤ (63/64)*h)

private theorem progress_iff {h h' : ℝ} :
    Progress h h' ↔ Newton.Progress 1024 64 h h' := by
  change _ ↔ h' ≤ h - 1/1024 ∨ (h ≤ 1 ∧ h' ≤ (1 - 1/64)*h)
  rw [show (1:ℝ) - 1/64 = 63/64 by norm_num]
  rfl

/-- Count the damped steps and retain a geometric bound indexed by the
number of constant-step iterations. -/
theorem count_steps {h : ℕ → ℝ} {T : ℕ}
    (hn : ∀ t ≤ T, 0 ≤ h t) (hs : ∀ t < T, Progress (h t) (h (t+1))) :
    ∃ d s : ℕ, d + s = T ∧ h T ≤ h 0 - (d:ℝ)/1024 ∧
      (0 < s → h T ≤ exp (-(s:ℝ)/64)) := by
  exact Newton.count_steps (by norm_num) (by norm_num) hn
    (fun t ht => progress_iff.mp (hs t ht))

/-- The iteration bound holds even if the two cases alternate. -/
theorem progress_rate {h : ℕ → ℝ} {T : ℕ} {ε : ℝ}
    (hn : ∀ t ≤ T, 0 ≤ h t) (hs : ∀ t < T, Progress (h t) (h (t+1)))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : 1024 * h 0 + 64 * log (1/ε) ≤ (T:ℝ)) : h T ≤ ε := by
  exact Newton.progress_rate (by norm_num) (by norm_num) hn
    (fun t ht => progress_iff.mp (hs t ht)) hε h1 hT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f l : E → ℝ} {g : E → E} {H : E → E → ℝ}
    {x u w : E} {v : ℕ → E → E} {T : ℕ} {ε : ℝ}

noncomputable def newtonStep (g : E → E) (x w : E) : E :=
  if g x = 0 then x else x - damping (inner ℝ (g x) w) • w

/-- Algorithm 14. The direction oracle may use a different estimate at
each step. A vanishing gradient leaves the returned point fixed. -/
noncomputable def robustNewton (g : E → E) (v : ℕ → E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t+1 =>
    let a := robustNewton g v x₀ t
    newtonStep g a (v t a)

/-- Both the inverse-Hessian sandwich and the relative direction error
criterion give these two bounds. -/
def GoodDirection (g : E → E) (H : E → E → ℝ) (l : E → ℝ) (x w : E) : Prop :=
  LeanOptimization.Newton.GoodDirection g H l x w

/-- The sampled direction criterion. Here R is a square root of the
Hessian at x and p is the exact Newton direction at that point. -/
theorem good_of_error (m : NewtonModel K f g H l u) (hx : x ∈ K)
    {R : E →ₗ[ℝ] E} {p : E} (hn : ∀ a, H x a = ‖R a‖)
    (hgrad : ∀ a, inner ℝ (R p) (R a) = inner ℝ (g x) a)
    (hl : l x = ‖R p‖) (he : ‖R (w-p)‖ ≤ l x / 2) : GoodDirection g H l x w := by
  intro _
  have hd := (abs_le.mp (m.dual x hx (w-p))).1
  have hp := hgrad p
  rw [real_inner_self_eq_norm_sq, ← hl] at hp
  rw [inner_sub_right, hn] at hd
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [map_sub, norm_sub_sq_real, real_inner_comm (R p), hgrad, ← hl] at hs
  constructor
  · linarith only [hd, hp, mul_le_mul_of_nonneg_left he (m.nonneg x hx)]
  · rw [hn]
    linarith only [hs, sq_nonneg (l x)]

/-- In the matrix version, A is the Hessian, J its inverse and B the
approximation. Test positivity of B on A(Bg) − 2g to prove the norm
bound without assuming the two matrices commute. -/
theorem good_of_sandwich {A B J : E →ₗ[ℝ] E}
    (hn : ∀ a, H x a ^ 2 = inner ℝ (A a) a)
    (hl : l x ^ 2 = inner ℝ (g x) (J (g x)))
    (hi : ∀ a, J (A a) = a) (hj : ∀ a, A (J a) = a)
    (hs : ∀ a b, inner ℝ a (B b) = inner ℝ (B a) b)
    (hlo : ∀ a, inner ℝ a (J a) / 2 ≤ inner ℝ a (B a))
    (hup : ∀ a, inner ℝ a (B a) ≤ 2 * inner ℝ a (J a)) :
    GoodDirection g H l x (B (g x)) := by
  exact Newton.good_of_sandwich hn hl hi hj hs hlo hup

private theorem localModel (m : NewtonModel K f g H l u) : Newton.LocalModel K f g H l u :=
  ⟨m.minimum, fun _ hx => m.stationary hx, m.pos,
   fun _ hx => m.small_gap hx, fun _ hx v _ => m.local_taylor hx v⟩

theorem newton_step (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hw : GoodDirection g H l x w) :
    newtonStep g x w ∈ K ∧ Progress (f x - f u) (f (newtonStep g x w) - f u) := by
  rw [newtonStep]
  obtain ⟨hm, hp⟩ := (localModel m).progress Newton.conservative_policy hx (w := w) hw
  refine ⟨hm, progress_iff.mpr ?_⟩
  rcases hp with hd | hc
  · exact Or.inl (hd.trans (sub_le_sub_left (by norm_num : (1:ℝ)/1024 ≤ 1/512) _))
  · exact Or.inr hc

/-- Robust Newton with the actual initial gap. The hypotheses on directions
concern only the path up to time T. The first contracting step already counts. -/
theorem robustNewton_rate (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hT : 1024 * (f x - f u) + 64 * log (1/ε) ≤ (T:ℝ)) :
    f (robustNewton g v x T) - f u ≤ ε := by
  -- The library proves the same guarantee with coefficient 512 on the initial gap.
  refine (localModel m).rate Newton.conservative_policy (a := robustNewton g v x)
    (v := fun t => v t (robustNewton g v x t)) hx (fun _ _ => rfl) hv hε h1 ?_
  change 512 * (f x - f u) + 64 * log (1/ε) ≤ (T:ℝ)
  linarith only [hT, m.minimum x hx]

/-- Theorem 10.5. An upper bound M on the initial gap suffices.
Compare the integer iteration count directly with the real threshold. -/
theorem robustNewton_bound (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε < 1) {M : ℝ} (hM : f x - f u ≤ M)
    (hT : 1024 * M + 64 * log (1/ε) ≤ (T:ℝ)) :
    f (robustNewton g v x T) - f u ≤ ε :=
  robustNewton_rate m hx hv hε h1.le (by linarith only [hM, hT])

/-- Compatibility with the rounded bound in earlier versions of the notes. -/
theorem robustNewton_ceiling (m : NewtonModel K f g H l u) (hx : x ∈ K)
    (hv : ∀ t < T, let a := robustNewton g v x t; a ∈ K → GoodDirection g H l a (v t a))
    (hε : 0 < ε) (h1 : ε ≤ 1) {M : ℝ} (hM : f x - f u ≤ M)
    (hT : ⌈1024 * M⌉₊ + 1 + ⌈64 * log (1/ε)⌉₊ ≤ T) :
    f (robustNewton g v x T) - f u ≤ ε := by
  have ht : ((⌈1024 * M⌉₊ + 1 + ⌈64 * log (1/ε)⌉₊ : ℕ) : ℝ) ≤ (T:ℝ) :=
    Nat.cast_le.mpr hT
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at ht
  exact robustNewton_rate m hx hv hε h1 (by
    linarith only [hM, ht, Nat.le_ceil (1024 * M), Nat.le_ceil (64 * log (1/ε))])

/-- Algorithm 15 with step size 1/2. The map solve applies the inverse
of the fixed positive definite preconditioner to the supplied gradient. -/
noncomputable def preconditioned (solve g : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t+1 =>
    let a := preconditioned solve g x₀ t
    a - (1/2 : ℝ) • solve (g a)

/-- The first-order implications of the comparison P/2 ≤ Hess f ≤ 2P
on the domain of the iterates. -/
structure FixedModel (K : Set E) (f : E → ℝ) (g solve : E → E) (P : E →ₗ[ℝ] E)
    (u : E) : Prop where
  opt : u ∈ K
  minimum : ∀ x ∈ K, f u ≤ f x
  positive : ∀ a, 0 ≤ inner ℝ (P a) a
  symmetric : ∀ a b, inner ℝ (P a) b = inner ℝ a (P b)
  inverse : ∀ x ∈ K, P (solve (g x)) = g x
  lower : ∀ x ∈ K, ∀ y ∈ K,
    f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x) / 4 ≤ f y
  upper : ∀ x ∈ K, ∀ y ∈ K,
    f y ≤ f x + inner ℝ (g x) (y-x) + inner ℝ (P (y-x)) (y-x)

variable {solve : E → E} {P : E →ₗ[ℝ] E}

theorem preconditioned_step (m : FixedModel K f g solve P u) (hx : x ∈ K)
    (hy : x - (1/2 : ℝ) • solve (g x) ∈ K) :
    f (x - (1/2 : ℝ) • solve (g x)) - f u ≤ (3/4) * (f x - f u) := by
  exact Preconditioned.exact_step m.positive m.symmetric (m.inverse x hx)
    (m.lower x hx u m.opt) (m.upper x hx _ hy) rfl

/-- Lemma 10.7. The local model only has to hold on a set containing
the initial point, the trajectory and the minimizer. -/
theorem preconditioned_rate (m : FixedModel K f g solve P u)
    (hm : ∀ t ≤ T, preconditioned solve g x t ∈ K) :
    f (preconditioned solve g x T) - f u ≤
      (f x - f u) * exp (-(T:ℝ)/8) := by
  have h := Preconditioned.exact_exp_rate (a := preconditioned solve g x) (T := T)
    (m.minimum _ (hm 0 (Nat.zero_le _))) (fun t ht =>
      preconditioned_step m (hm t ht.le) (hm (t+1) ht))
  simp only [preconditioned] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) T]))
    (sub_nonneg.mpr (m.minimum _ (hm 0 (Nat.zero_le _)))))

end LeanOptML.Chapter10
