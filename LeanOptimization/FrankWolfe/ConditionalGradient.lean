module

public import LeanOptimization.FrankWolfe.Schedule
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Tactic.Abel

/-!
# Conditional gradients with approximate linear optimization

Each update is a convex combination of the current point and a feasible
atom. A different oracle may supply each atom. Convergence uses the two
first-order inequalities only on the segment traveled and at the chosen
comparator. In particular, the space need not be complete.
-/

@[expose] public section

namespace LeanOptimization.FrankWolfe

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {f : E → ℝ} {u : E} {D β H : ℝ} {T : ℕ}

section Step

variable {x v g z : E} {σ δ : ℝ}

theorem step_mem (hK : Convex ℝ K) (hx : x ∈ K) (hv : v ∈ K)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) : x + σ • (v - x) ∈ K := by
  rw [show x + σ • (v - x) = (1 - σ) • x + σ • v by
    rw [sub_smul, one_smul, smul_sub]
    abel]
  exact hK hx hv (sub_nonneg.mpr hσ.2) hσ.1 (by ring)

/-- Error from an approximate gradient and an inexact linear oracle
combines additively. The norm bound is needed only for `v - u`. -/
theorem oracle_error (hd : ‖v - u‖ ≤ D)
    (ho : inner ℝ z v ≤ inner ℝ z u + δ) :
    inner ℝ g v ≤ inner ℝ g u + (δ + ‖g - z‖ * D) := by
  have h := (real_inner_le_norm (g - z) (v - u)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [inner_sub_right, inner_sub_left, inner_sub_left] at h
  linarith only [h, ho]

/-- A comparator-specific first-order bound. The quadratic term retains
the actual distance to the atom when `D = ‖v - x‖`. -/
theorem descent (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hd : ‖v - x‖ ≤ D)
    (hl : f x + inner ℝ g (u - x) ≤ f u)
    (hs : f (x + σ • (v - x)) ≤ f x + inner ℝ g ((x + σ • (v - x)) - x) +
      β / 2 * ‖(x + σ • (v - x)) - x‖ ^ 2)
    (ho : inner ℝ g v ≤ inner ℝ g u + δ) :
    f (x + σ • (v - x)) - f u ≤
      (1 - σ) * (f x - f u) + β / 2 * D ^ 2 * σ ^ 2 + σ * δ := by
  have hdir : inner ℝ g (v - x) ≤ f u - f x + δ := by
    rw [inner_sub_right] at hl ⊢
    linarith only [hl, ho]
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hσ] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left hdir hσ,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (show 0 ≤ β / 2 * σ ^ 2 by positivity)]

theorem descent_exact (hσ : 0 ≤ σ) (hβ : 0 ≤ β) (hd : ‖v - x‖ ≤ D)
    (hl : f x + inner ℝ g (u - x) ≤ f u)
    (hs : f (x + σ • (v - x)) ≤ f x + inner ℝ g ((x + σ • (v - x)) - x) +
      β / 2 * ‖(x + σ • (v - x)) - x‖ ^ 2)
    (ho : inner ℝ g v ≤ inner ℝ g u) :
    f (x + σ • (v - x)) - f u ≤ (1 - σ) * (f x - f u) + β / 2 * D ^ 2 * σ ^ 2 := by
  simpa only [mul_zero, add_zero] using
    descent (δ := 0) hσ hβ hd hl hs (by simpa only [add_zero] using ho)

end Step

/-- Feasible atoms may depend on previous updates. The oracle accuracy
is imposed separately to allow comparator-specific analyses. -/
structure Run (K : Set E) (T : ℕ) (σ : ℕ → ℝ) (x v : ℕ → E) : Prop where
  start : x 0 ∈ K
  atom : ∀ t < T, v t ∈ K
  scale : ∀ t < T, σ t ∈ Set.Icc (0 : ℝ) 1
  step : ∀ t < T, x (t+1) = x t + σ t • (v t - x t)

variable {x v g z : ℕ → E} {σ e : ℕ → ℝ} {a b : ℝ}

theorem Run.mem (r : Run K T σ x v) (hK : Convex ℝ K) : ∀ t ≤ T, x t ∈ K
  | 0, _ => r.start
  | t+1, ht => by
    rw [r.step t ht]
    exact step_mem hK (r.mem hK t (Nat.le_of_succ_le ht)) (r.atom t ht) (r.scale t ht)

/-- A compact feasible set admits an exact atom for each direction.
Only existence is asserted. -/
theorem exists_run (hK : IsCompact K) {x₀ : E} (hx : x₀ ∈ K) (grad : E → E)
    (hs : ∀ t, σ t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x v : ℕ → E, x 0 = x₀ ∧ (∀ n, Run K n σ x v) ∧
      ∀ t, ∀ u ∈ K, inner ℝ (grad (x t)) (v t) ≤ inner ℝ (grad (x t)) u := by
  have h (z : E) : ∃ a ∈ K, IsMinOn (fun y => inner ℝ z y) K a :=
    hK.exists_isMinOn ⟨x₀, hx⟩ (continuous_const.inner continuous_id).continuousOn
  choose atom hm ho using h
  let X : ℕ → E := Nat.rec x₀ fun t y => y + σ t • (atom (grad y) - y)
  refine ⟨X, fun t => atom (grad (X t)), rfl, fun _ => ?_, fun t _ hu => ho _ hu⟩
  exact ⟨hx, fun _ _ => hm _, fun t _ => hs t, fun _ _ => rfl⟩

/-- One scalar recurrence accommodates varying atom distances and errors. -/
theorem Run.progress (r : Run K T σ x v) (hβ : 0 ≤ β)
    (hl : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) ≤ f u)
    (hs : ∀ t < T, f (x (t+1)) ≤ f (x t) + inner ℝ (g t) (x (t+1) - x t) +
      β / 2 * ‖x (t+1) - x t‖ ^ 2)
    (ho : ∀ t < T, inner ℝ (g t) (v t) ≤ inner ℝ (g t) u + e t)
    {d : ℕ → ℝ} (hd : ∀ t < T, ‖v t - x t‖ ≤ d t) (t : ℕ) (ht : t < T) :
    f (x (t+1)) - f u ≤ (1 - σ t) * (f (x t) - f u) +
      β / 2 * d t ^ 2 * σ t ^ 2 + σ t * e t := by
  have h := hs t ht
  rw [r.step t ht] at h ⊢
  exact descent (r.scale t ht).1 hβ (hd t ht) (hl t ht) h (ho t ht)

/-- With the unit schedule, retain observed distances and all oracle errors.
Divide by `T (T - 1)` when `T ≥ 2`. -/
theorem Run.certificate (r : Run K T (weight 1) x v) (hβ : 0 ≤ β)
    (hl : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) ≤ f u)
    (hs : ∀ t < T, f (x (t+1)) ≤ f (x t) + inner ℝ (g t) (x (t+1) - x t) +
      β / 2 * ‖x (t+1) - x t‖ ^ 2)
    (ho : ∀ t < T, inner ℝ (g t) (v t) ≤ inner ℝ (g t) u + e t) :
    (T : ℝ) * (T - 1 : ℝ) * (f (x T) - f u) ≤
      ∑ t ∈ range T, 2 * (t : ℝ) * (β / 2 * ‖v t - x t‖ ^ 2 * weight 1 t + e t) := by
  refine unit_certificate (h := fun t => f (x t) - f u) ?_
  intro t ht
  refine (r.progress hβ hl hs ho (d := fun i => ‖v i - x i‖) (fun _ _ => le_rfl) t ht).trans_eq ?_
  ring

/-- Convergence for approximate linear minimization of approximate gradients.
A persistent error produces the floor `b`. The term that decays with the
step size enters the inverse-time rate through `a`. -/
theorem Run.inexact_rate (r : Run K T (weight H) x v) (hH : 1 / 2 < H)
    (hK : Convex ℝ K) (hd : ∀ p ∈ K, ∀ q ∈ K, ‖p - q‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) ≤ f u)
    (hs : ∀ t < T, f (x (t+1)) ≤ f (x t) + inner ℝ (g t) (x (t+1) - x t) +
      β / 2 * ‖x (t+1) - x t‖ ^ 2)
    (ho : ∀ t < T, inner ℝ (z t) (v t) ≤ inner ℝ (z t) u + e t)
    (hu : u ∈ K) (ha : 0 ≤ a)
    (he : ∀ t < T, e t + ‖g t - z t‖ * D ≤ a * weight H t + b) (hT : 0 < T) :
    f (x T) - f u ≤ b + (2 * H) ^ 2 * (β / 2 * D ^ 2 + a) / (2 * H - 1) / ((T : ℝ) + 1) := by
  refine error_rate (h := fun t => f (x t) - f u) hH (by positivity) ?_ he hT
  exact r.progress hβ hl hs (fun t ht => oracle_error (hd _ (r.atom t ht) u hu) (ho t ht))
    (fun t ht => hd _ (r.atom t ht) _ (r.mem hK t ht.le))

/-- Exact oracle specialization with the textbook coefficient. -/
theorem Run.rate (r : Run K T (weight H) x v) (hH : 1 ≤ H)
    (hK : Convex ℝ K) (hd : ∀ p ∈ K, ∀ q ∈ K, ‖p - q‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) ≤ f u)
    (hs : ∀ t < T, f (x (t+1)) ≤ f (x t) + inner ℝ (g t) (x (t+1) - x t) +
      β / 2 * ‖x (t+1) - x t‖ ^ 2)
    (ho : ∀ t < T, inner ℝ (g t) (v t) ≤ inner ℝ (g t) u) (hT : 0 < T) :
    f (x T) - f u ≤ 2 * β * H * D ^ 2 / ((T : ℝ) + 1) := by
  have hr := r.progress hβ hl hs (e := fun _ => 0)
    (fun t ht => by simpa only [add_zero] using ho t ht) (d := fun _ => D)
    (fun t ht => hd _ (r.atom t ht) _ (r.mem hK t ht.le))
  have h := clipped_rate (h := fun t => f (x t) - f u) (c := β / 2 * D ^ 2)
    hH (by positivity) (by simpa only [mul_zero, add_zero] using hr) hT
  exact h.trans_eq (by ring)

/-- Interface for deterministic oracles on a feasible region. No explicit
trajectory predicate is needed to use a pre-existing iteration definition. -/
theorem rate_on {grad oracle : E → E}
    (hK : Convex ℝ K)
    (ho : ∀ z, oracle z ∈ K ∧ ∀ y ∈ K, inner ℝ z (oracle z) ≤ inner ℝ z y)
    (hd : ∀ p ∈ K, ∀ q ∈ K, ‖p - q‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ p ∈ K, ∀ q ∈ K, f p + inner ℝ (grad p) (q - p) ≤ f q)
    (hs : ∀ p ∈ K, ∀ q ∈ K,
      f q ≤ f p + inner ℝ (grad p) (q - p) + β / 2 * ‖q - p‖ ^ 2)
    (hx : x 0 ∈ K) (hu : u ∈ K) (hH : 1 ≤ H) (hT : 0 < T)
    (step : ∀ t < T, x (t+1) = x t + weight H t • (oracle (grad (x t)) - x t)) :
    f (x T) - f u ≤ 2 * β * H * D ^ 2 / ((T : ℝ) + 1) := by
  have r : Run K T (weight H) x (fun t => oracle (grad (x t))) :=
    ⟨hx, fun _ _ => (ho _).1, fun t _ => weight_mem (zero_le_one.trans hH) t, step⟩
  exact r.rate (g := fun t => grad (x t)) hH hK hd hβ
    (fun t ht => hl _ (r.mem hK t ht.le) _ hu)
    (fun t ht => hs _ (r.mem hK t ht.le) _ (r.mem hK (t+1) ht))
    (fun _ _ => (ho _).2 u hu) hT


/-- Bounded delay yields an error proportional to the *current* step.
For late rounds compare the intervening steps with twice the current one.
In the initial rounds use feasibility of both endpoints directly. -/
theorem Run.delay_distance (r : Run K T (weight H) x v) (hH : 1 / 2 < H)
    (hK : Convex ℝ K) (hd : ∀ p ∈ K, ∀ q ∈ K, ‖p - q‖ ≤ D)
    {j t τ : ℕ} (hjt : j ≤ t) (ht : t ≤ T) (hτ : t - j ≤ τ) :
    ‖x t - x j‖ ≤ 2 * τ * weight H t * D := by
  have hD := (norm_nonneg _).trans (hd _ r.start _ r.start)
  have hp : 0 < H := by linarith only [hH]
  have hw := weight_pos hp t
  rcases lt_or_ge t (2 * τ) with early | late
  · refine (hd _ (r.mem hK t ht) _ (r.mem hK j (hjt.trans ht))).trans ?_
    have he : (t : ℝ) + 1 ≤ 2 * τ := by exact_mod_cast early
    refine le_mul_of_one_le_left hD ?_
    unfold weight
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * (τ : ℝ)), mul_one,
      ← mul_div_assoc, le_min_iff, one_le_div (by positivity)]
    exact ⟨by linarith only [he, Nat.cast_nonneg t (α := ℝ)],
      he.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hH]))⟩
  have compare (i : ℕ) (hi : i ∈ Ico j t) : weight H i ≤ 2 * weight H t := by
    have hh : (t : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by
      have hle : t + 1 ≤ 2 * (i + 1) := by have := (mem_Ico.mp hi).1; omega
      exact_mod_cast hle
    unfold weight
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc 2]
    refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh hp.le]
  rw [← dist_eq_norm, dist_comm]
  refine (dist_le_Ico_sum_dist x hjt).trans ?_
  calc
    _ ≤ #(Ico j t) • (2 * weight H t * D) := by
      refine sum_le_card_nsmul _ _ _ ?_
      intro i hi
      have hits := lt_of_lt_of_le (mem_Ico.mp hi).2 ht
      rw [dist_comm, dist_eq_norm, r.step i hits, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (r.scale i hits).1]
      exact mul_le_mul (compare i hi) (hd _ (r.atom i hits) _ (r.mem hK i hits.le))
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [nsmul_eq_mul, Nat.card_Ico]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hτ) (by positivity)).trans_eq ?_
      ring

/-- Frank–Wolfe with a stale gradient. The delay and the oracle tie
choice may vary by round. A lag of at most `τ` costs a factor `1 + 4τ`
in this guarantee. The gradient needs to be Lipschitz only along the
compared pairs of iterates. -/
theorem Run.delayed_rate (r : Run K T (weight H) x v) (hH : 1 / 2 < H)
    (hK : Convex ℝ K) (hd : ∀ p ∈ K, ∀ q ∈ K, ‖p - q‖ ≤ D) (hβ : 0 ≤ β)
    (hl : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) ≤ f u)
    (hs : ∀ t < T, f (x (t+1)) ≤ f (x t) + inner ℝ (g t) (x (t+1) - x t) +
      β / 2 * ‖x (t+1) - x t‖ ^ 2)
    {j : ℕ → ℕ} {τ : ℕ} (lag : ∀ t < T, j t ≤ t ∧ t - j t ≤ τ)
    (lip : ∀ t < T, ‖g t - g (j t)‖ ≤ β * ‖x t - x (j t)‖)
    (ho : ∀ t < T, inner ℝ (g (j t)) (v t) ≤ inner ℝ (g (j t)) u)
    (hu : u ∈ K) (hT : 0 < T) :
    f (x T) - f u ≤ (2 * H) ^ 2 * (β / 2 * D ^ 2 * (1 + 4 * τ)) /
      (2 * H - 1) / ((T : ℝ) + 1) := by
  have hD := (norm_nonneg _).trans (hd _ r.start _ r.start)
  have hr := r.inexact_rate hH hK hd hβ hl hs (z := fun t => g (j t))
    (e := fun _ => 0) (fun t ht => by simpa using ho t ht) hu
    (a := 2 * τ * β * D ^ 2) (b := 0) (by positivity) (by
      intro t ht
      have h := r.delay_distance hH hK hd (lag t ht).1 ht.le (lag t ht).2
      have q := (lip t ht).trans (mul_le_mul_of_nonneg_left h hβ)
      linarith only [mul_le_mul_of_nonneg_right q hD]) hT
  exact hr.trans_eq (by ring)

end LeanOptimization.FrankWolfe
