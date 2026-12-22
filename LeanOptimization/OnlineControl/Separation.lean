module

public import LeanOptimization.OnlineControl.Quadratic

/-!
# Separation for finite-horizon control (Exercise 15.2)

Use X, U and Y for spaces of square-integrable random vectors. Linear maps
act pointwise and bilinear forms take expectations. Two policies are run on
the same initial state and the same noises. The posterior errors coincide,
even when the actions differ. The cost gap is exactly a sum of squares.

The Riccati equations are inputs on these spaces, as are the two moment
conditions: fresh process noise is orthogonal to the predicted state, and
the posterior error is orthogonal to the known action deviation. The latter
uses the conditional mean after the current measurement. The construction
of the Gaussian probability space is separate.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Separation

open Quadratic Finset

variable {X U Y : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

/-- The first posterior is shared. Subsequent posteriors assimilate the
next measurement after applying the known control. -/
structure Run (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y)
    (L : ℕ → Y →ₗ[ℝ] X) (w : ℕ → X) (v : ℕ → Y) (P : ℕ → Form X)
    (x m : ℕ → X) (u : ℕ → U) (T : ℕ) : Prop where
  dyn : ∀ t < T, x (t+1) = A (x t) + B (u t) + w t
  update : ∀ t < T, m (t+1) = A (m t) + B (u t) +
    L (t+1) (C (x (t+1)) + v (t+1) - C (A (m t) + B (u t)))
  fresh : ∀ t < T, P (t+1) (A (x t) + B (u t)) (w t) = 0

variable {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {C : X →ₗ[ℝ] Y}
    {L : ℕ → Y →ₗ[ℝ] X} {w : ℕ → X} {v : ℕ → Y} {P : ℕ → Form X}
    {x m z a : ℕ → X} {u r : ℕ → U} {T : ℕ}

/-- Controls cancel out of the filter error recursion. -/
theorem Run.error (p : Run A B C L w v P x m u T) (t : ℕ) (ht : t < T) :
    x (t+1) - m (t+1) = A (x t - m t) + w t -
      L (t+1) (C (A (x t - m t) + w t) + v (t+1)) := by
  rw [p.update t ht, p.dyn t ht]
  simp only [map_sub, map_add]
  abel

theorem common_error (p : Run A B C L w v P x m u T)
    (q : Run A B C L w v P z a r T) (hx : x 0 = z 0) (hm : m 0 = a 0)
    (t : ℕ) (ht : t ≤ T) : x t - m t = z t - a t := by
  induction t with
  | zero => rw [hx, hm]
  | succ t ih =>
    rw [p.error t ht, q.error t ht, ih (Nat.le_of_succ_le ht)]

/-- R + Bᵀ S B, evaluated on a control deviation. -/
noncomputable def weight (B : U →ₗ[ℝ] X) (R : Form U) (S : Form X) : Form U :=
  R + S.compl₁₂ B B

private theorem stage (Q : Form X) {R : Form U} {S : Form X} {K : X →ₗ[ℝ] U}
    (hs : PSD S) (hr : PSD R) (hk : Stationary A B S R K)
    (s b : X) (d : U) (fresh : S (A s + B d) b = 0) :
    Q s s + R d d + S (A s + B d + b) (A s + B d + b) =
      step A B Q S R K s s + S b b + weight B R S (d - K s) (d - K s) := by
  have fresh' := hs.1 b (A s + B d)
  have h : S (A s + B d + b) (A s + B d + b) =
      S (A s + B d) (A s + B d) + S b b := by
    rw [map_add S (A s + B d) b, LinearMap.add_apply, map_add (S (A s + B d)) (A s + B d) b,
      map_add (S b) (A s + B d) b,
      fresh', fresh, add_zero, zero_add]
  rw [h, ← add_assoc, complete Q hs hr hk]
  simp only [weight, LinearMap.add_apply, LinearMap.compl₁₂_apply]
  ring

private theorem orthogonal_split {D : Form U} (symm : ∀ i j, D i j = D j i)
    (d e : U) (orth : D e d = 0) :
    D (d - e) (d - e) = D d d + D (-e) (-e) := by
  simp only [map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply, neg_neg]
  rw [symm d e, orth]
  ring

/-- In the reference run, r is feedback from the posterior a. The
competing u may be nonlinear. The only orthogonality required of its
estimate m is against its own known deviation under the Riccati weight. -/
theorem separation {Q : Form X} {R : Form U} (hr : PSD R)
    (K : ℕ → X →ₗ[ℝ] U) (terminal : P T = 0)
    (ric : ∀ t < T, PSD (P (t+1)) ∧ Stationary A B (P (t+1)) R (K t) ∧
      P t = step A B Q (P (t+1)) R (K t))
    (p : Run A B C L w v P x m u T) (q : Run A B C L w v P z a r T)
    (hx : x 0 = z 0) (hm : m 0 = a 0) (feedback : ∀ t < T, r t = K t (a t))
    (orth : ∀ t < T, weight B R (P (t+1)) (K t (x t - m t)) (u t - K t (m t)) = 0) :
    let cost := fun (y : ℕ → X) (b : ℕ → U) =>
      ∑ t ∈ range T, (Q (y t) (y t) + R (b t) (b t))
    cost x u - cost z r =
      (∑ t ∈ range T, weight B R (P (t+1)) (u t - K t (m t)) (u t - K t (m t))) ∧
    cost z r ≤ cost x u := by
  intro cost
  let gap (t : ℕ) := weight B R (P (t+1)) (u t - K t (m t)) (u t - K t (m t))
  have one (t : ℕ) (ht : t < T) :
      (Q (x t) (x t) + R (u t) (u t)) - (Q (z t) (z t) + R (r t) (r t)) +
        (P (t+1) (x (t+1)) (x (t+1)) - P (t+1) (z (t+1)) (z (t+1))) =
      P t (x t) (x t) - P t (z t) (z t) + gap t := by
    obtain ⟨hs, hk, hp⟩ := ric t ht
    have symm (i j : U) : weight B R (P (t+1)) i j = weight B R (P (t+1)) j i := by
      change R i j + P (t+1) (B i) (B j) = R j i + P (t+1) (B j) (B i)
      rw [hr.1 i j, hs.1 (B i) (B j)]
    have hp₁ := stage Q hs hr hk (x t) (w t) (u t) (p.fresh t ht)
    have hp₂ := stage Q hs hr hk (z t) (w t) (r t) (q.fresh t ht)
    have h₁ : u t - K t (x t) = (u t - K t (m t)) - K t (x t - m t) := by
      rw [map_sub]; abel
    have h₂ : r t - K t (z t) = -K t (x t - m t) := by
      rw [feedback t ht, common_error p q hx hm t ht.le, map_sub]; abel
    rw [← p.dyn t ht, ← hp, h₁, orthogonal_split symm _ _ (orth t ht)] at hp₁
    rw [← q.dyn t ht, ← hp, h₂] at hp₂
    unfold gap
    linarith only [hp₁, hp₂]
  have prefix_sum (n : ℕ) (hn : n ≤ T) :
      (∑ t ∈ range n, (Q (x t) (x t) + R (u t) (u t))) -
      (∑ t ∈ range n, (Q (z t) (z t) + R (r t) (r t))) +
      (P n (x n) (x n) - P n (z n) (z n)) = ∑ t ∈ range n, gap t := by
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      linarith only [one n hn, ih (Nat.le_of_succ_le hn)]
  have eq : cost x u - cost z r = ∑ t ∈ range T, gap t := by
    simpa [cost, terminal] using prefix_sum T le_rfl
  refine ⟨eq, sub_nonneg.mp ?_⟩
  rw [eq]
  apply sum_nonneg
  intro t ht
  let d := u t - K t (m t)
  exact add_nonneg (hr.2 d) ((ric t (mem_range.mp ht)).1.2 (B d))

end LeanOptimization.OnlineControl.Separation
