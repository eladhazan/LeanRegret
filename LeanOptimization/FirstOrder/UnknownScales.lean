module

public import LeanOptimization.FirstOrder.Projected

@[expose] public section

/-!
# Projected updates with unknown diameter and gradient bound

For the problem in Hazan, *Optimization for Machine Learning*, Exercise 4.2.
The finite-dimensional search in `DiameterSearch` provides a rough diameter
bound `U` using only projections. The online phase works in any real inner
product space. Only the auxiliary projection uses `U`, and the bound on regret
is independent of how much it overestimates the diameter.

A phase compares the iterates with nearby points using projected descent.
Projecting a step along the cumulative gradient produces a nearby surrogate
for *every* comparator, unless a restart increases the phase radius. The two
estimates are combined in `energy_regret`.
-/

set_option autoImplicit false
noncomputable section
namespace LeanOptimization.UnknownScales

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {P : E → E} {a : E} {D U : ℝ}

/-- An exact projection, in the form returned by the Hilbert projection theorem. -/
structure IsProjection (K : Set E) (y x : E) : Prop where
  mem : x ∈ K
  nearest : ‖y - x‖ = ⨅ z : K, ‖y - (z : E)‖

/-- A complete convex feasible set admits the required projection oracle. -/
theorem exists_oracle (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) :
    ∃ P : E → E, ∀ y, IsProjection K y (P y) := by
  choose P hmem hmin using fun y : E => exists_norm_eq_iInf_of_complete_convex hne hc hK y
  exact ⟨P, fun y => ⟨hmem y, hmin y⟩⟩

/-- The phase starts at `a` with radius `B`. The state stores the decision `x`,
the sum `S` of squared gradient norms and the sum `h` of the gradients.
`L` records the sum of played linearized losses in the current phase.
No decision depends on it. -/
structure State (E : Type*) where
  x : E
  B : ℝ
  S : ℝ
  h : E
  L : ℝ

def start (a : E) (B : ℝ) : State E := ⟨a, B, 0, 0, 0⟩

/-- Use at most two projections. If either point exceeds the current radius,
restart from the anchor with at least twice the radius. -/
def step (P : E → E) (a : E) (U : ℝ) (s : State E) (g : E) : State E :=
  let S := s.S + ‖g‖ ^ 2
  if S = 0 then s else
    let h := s.h + g
    let w := P (s.x - (s.B / Real.sqrt S) • g)
    let y := P (a - (U / Real.sqrt S) • h)
    if max ‖w - a‖ ‖y - a‖ ≤ s.B then
      ⟨w, s.B, S, h, s.L + inner ℝ g s.x⟩
    else start a (max (2 * s.B) ‖y - a‖)

/-- State just before the zero-based round t. -/
def play (P : E → E) (a : E) (U : ℝ) (g : ℕ → E) : ℕ → State E
  | 0 => start a 0
  | t + 1 => step P a U (play P a U g t) (g t)

/-- A projected step toward a nearby comparator. -/
private theorem near_step {x w g z : E} {B S R : ℝ}
    (hK : Convex ℝ K) (hx : x ∈ K) (hz : z ∈ K) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (hp : 0 < Real.sqrt (S + ‖g‖ ^ 2))
    (hw : IsProjection K (x - (B / Real.sqrt (S + ‖g‖ ^ 2)) • g) w)
    (hd : ‖x - z‖ ≤ 2 * B)
    (old : R + Real.sqrt S / (2 * B) * ‖x - z‖ ^ 2 ≤ 3 * B * Real.sqrt S) :
    R + inner ℝ g (x - z) + Real.sqrt (S + ‖g‖ ^ 2) / (2 * B) * ‖w - z‖ ^ 2 ≤
      3 * B * Real.sqrt (S + ‖g‖ ^ 2) := by
  rcases hb.eq_or_lt with h | hb
  · have hx : x - z = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    simp [← h, hx] at old ⊢
    exact old
  let Q := Real.sqrt (S + ‖g‖ ^ 2)
  change 0 < Q at hp
  have hmono : Real.sqrt S ≤ Q := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hcost : ‖g‖ ^ 2 ≤ 2 * (Q - Real.sqrt S) * Q := by
    have he : Q ^ 2 = S + ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
    linarith only [he, Real.sq_sqrt hs, sq_nonneg (Q - Real.sqrt S)]
  -- The proposed update is a single round of the common projected run.
  have run : IsProjectedRun K 1 (fun _ => B / Q)
      (fun i => if i = 0 then x else w) (fun _ => g) := by
    constructor
    · intro i _
      split <;> first | exact hx | exact hw.mem
    · intro i hi u hu
      obtain rfl : i = 0 := by omega
      change ‖x - (B / Q) • g - w‖ ≤ ‖x - (B / Q) • g - u‖
      rw [hw.nearest]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨u, hu⟩ : K)
  have hd2 := run.step hK hz (t := 0) (by decide)
  change 2 * (B / Q) * inner ℝ g (x - z) ≤
    ‖x - z‖ ^ 2 - ‖w - z‖ ^ 2 + (B / Q) ^ 2 * ‖g‖ ^ 2 at hd2
  field_simp at hd2
  have hstep : 2 * B * inner ℝ g (x - z) + Q * ‖w - z‖ ^ 2 ≤
      Q * ‖x - z‖ ^ 2 + B ^ 2 * (2 * (Q - Real.sqrt S)) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hd2, mul_le_mul_of_nonneg_left hcost (sq_nonneg B)]
  change R + inner ℝ g (x - z) + Q / (2 * B) * ‖w - z‖ ^ 2 ≤ 3 * B * Q
  have hchange := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (sub_nonneg.mpr hmono)
  field_simp at old ⊢
  linarith only [old, hstep, hchange]

/-- The auxiliary projection controls the entire phase's comparator
error even if U is far larger than the diameter. -/
theorem projected_comparator {y u h : E} {q : ℝ}
    (hK : Convex ℝ K) (hu : u ∈ K) (hU : 0 < U) (hq : 0 < q)
    (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ U)
    (hy : IsProjection K (a - (U / q) • h) y) :
    inner ℝ h (y - u) ≤ ‖y - a‖ * q := by
  have p := (norm_eq_iInf_iff_real_inner_le_zero hK hy.mem).mp hy.nearest u hu
  rw [sub_right_comm, inner_sub_left, real_inner_smul_left, ← neg_sub y u,
    inner_neg_right, inner_neg_right] at p
  have hl := (real_inner_le_norm (a - y) (y - u)).trans
    (mul_le_mul_of_nonneg_left (hd y hy.mem u hu) (norm_nonneg _))
  rw [norm_sub_rev a y] at hl
  have hle : U / q * inner ℝ h (y - u) ≤ ‖y - a‖ * U := by linarith only [p, hl]
  field_simp at hle
  linarith only [hle]

/-- The price of already closed phases is charged to the current scale B.
This avoids introducing a separate list of restart times. -/
private structure Inv (K : Set E) (a : E) (D : ℝ) (s : State E) (V : ℝ)
    (R : E → ℝ) : Prop where
  feasible : s.x ∈ K
  radius : ‖s.x - a‖ ≤ s.B
  cap : s.B ≤ 2 * D
  energy : 0 ≤ s.S
  localEnergy : s.S ≤ V
  near : ∀ z ∈ K, ‖z - a‖ ≤ s.B →
    s.L - inner ℝ s.h z + Real.sqrt s.S / (2 * s.B) * ‖s.x - z‖ ^ 2 ≤
      3 * s.B * Real.sqrt s.S
  current : ∀ u ∈ K, s.L - inner ℝ s.h u ≤ 4 * s.B * Real.sqrt s.S
  closed : ∀ u ∈ K, R u - (s.L - inner ℝ s.h u) ≤ 9 * s.B * Real.sqrt V

private theorem start_inv {B V : ℝ} {R : E → ℝ}
    (ha : a ∈ K) (hb : 0 ≤ B) (hc : B ≤ 2 * D) (hv : 0 ≤ V)
    (hr : ∀ u ∈ K, R u ≤ 9 * B * Real.sqrt V) :
    Inv K a D (start a B) V R := by
  constructor <;> simp [start, ha, hb, hc, hv]
  exact hr

omit [InnerProductSpace ℝ E] in
private theorem dist_add {x z : E} (a : E) :
    ‖x - z‖ ≤ ‖x - a‖ + ‖z - a‖ := by
  rw [norm_sub_rev z a]
  exact norm_sub_le_norm_sub_add_norm_sub x a z

private theorem renew {s : State E} {V : ℝ} {R : E → ℝ} {g y w : E}
    (ha : a ∈ K) (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ D)
    (hs : Inv K a D s V R) (hw : w ∈ K) (hy : y ∈ K)
    (hcomp : ∀ u ∈ K, inner ℝ (s.h + g) (y - u) ≤ ‖y - a‖ * Real.sqrt (s.S + ‖g‖ ^ 2))
    (htest : ¬max ‖w - a‖ ‖y - a‖ ≤ s.B) :
    Inv K a D (start a (max (2 * s.B) ‖y - a‖)) (V + ‖g‖ ^ 2)
      (fun u => R u + inner ℝ g (s.x - u)) := by
  have hB := (norm_nonneg _).trans hs.radius
  have hD := (norm_nonneg _).trans (hd y hy a ha)
  have hS := hs.energy
  have hV := hS.trans hs.localEnergy
  have hsmall : s.B < D := (not_le.mp htest).trans_le (max_le (hd w hw a ha) (hd y hy a ha))
  apply start_inv ha ((norm_nonneg _).trans (le_max_right _ _))
    (max_le (by linarith) (by linarith only [hd y hy a ha, hD])) (by positivity)
  intro u hu
  let Q := Real.sqrt (V + ‖g‖ ^ 2)
  have hq : 0 ≤ Q := Real.sqrt_nonneg _
  have hinc : Real.sqrt V ≤ Q := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hlocal : Real.sqrt (s.S + ‖g‖ ^ 2) ≤ Q :=
    Real.sqrt_le_sqrt (add_le_add_left hs.localEnergy _)
  have hgrad : ‖g‖ ≤ Q := by
    exact (Real.sqrt_sq (norm_nonneg g)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left hV))
  have hlast : inner ℝ g (s.x - y) ≤ Q * (s.B + ‖y - a‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hgrad
      ((dist_add a).trans (add_le_add_left hs.radius _)) (norm_nonneg _) hq)
  have hcur : s.L - inner ℝ s.h y ≤ 4 * s.B * Q :=
    (hs.current y hy).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hs.localEnergy).trans hinc) (by positivity))
  have hbill : R u - (s.L - inner ℝ s.h u) ≤ 9 * s.B * Q :=
    (hs.closed u hu).trans (mul_le_mul_of_nonneg_left hinc (by positivity))
  have haux := (hcomp u hu).trans (mul_le_mul_of_nonneg_left hlocal (norm_nonneg _))
  rw [inner_add_left, inner_sub_right, inner_sub_right] at haux
  rw [inner_sub_right] at hlast ⊢
  let B' := max (2 * s.B) ‖y - a‖
  have hb' : 2 * s.B ≤ B' := le_max_left _ _
  have hr' : ‖y - a‖ ≤ B' := le_max_right _ _
  change _ ≤ 9 * B' * Q
  linarith only [hlast, hcur, hbill, haux,
    mul_le_mul_of_nonneg_right hb' hq, mul_le_mul_of_nonneg_right hr' hq]

private theorem accumulate {s : State E} {V : ℝ} {R : E → ℝ} {g y w : E}
    (hK : Convex ℝ K) (hs : Inv K a D s V R)
    (hq : 0 < Real.sqrt (s.S + ‖g‖ ^ 2))
    (hw : IsProjection K (s.x - (s.B / Real.sqrt (s.S + ‖g‖ ^ 2)) • g) w)
    (hy : y ∈ K)
    (hcomp : ∀ u ∈ K, inner ℝ (s.h + g) (y - u) ≤ ‖y - a‖ * Real.sqrt (s.S + ‖g‖ ^ 2))
    (htest : max ‖w - a‖ ‖y - a‖ ≤ s.B) :
    Inv K a D ⟨w, s.B, s.S + ‖g‖ ^ 2, s.h + g, s.L + inner ℝ g s.x⟩
      (V + ‖g‖ ^ 2) (fun u => R u + inner ℝ g (s.x - u)) := by
  have hb := (norm_nonneg _).trans hs.radius
  obtain ⟨hw', hy'⟩ := max_le_iff.mp htest
  have hnear (z : E) (hz : z ∈ K) (hd : ‖z - a‖ ≤ s.B) :
      s.L + inner ℝ g s.x - inner ℝ (s.h + g) z +
        Real.sqrt (s.S + ‖g‖ ^ 2) / (2 * s.B) * ‖w - z‖ ^ 2 ≤
          3 * s.B * Real.sqrt (s.S + ‖g‖ ^ 2) := by
    have hdist : ‖s.x - z‖ ≤ 2 * s.B := by
      rw [two_mul]
      exact (dist_add a).trans (add_le_add hs.radius hd)
    have hh := near_step hK hs.feasible hz hb hs.energy hq hw hdist (hs.near z hz hd)
    rw [inner_sub_right] at hh
    rw [inner_add_left]
    linarith only [hh]
  refine ⟨hw.mem, hw', hs.cap, add_nonneg hs.energy (sq_nonneg _),
    add_le_add_left hs.localEnergy _, hnear, ?_, ?_⟩
  · intro u hu
    dsimp only
    have h1 := hnear y hy hy'
    have h2 := (hcomp u hu).trans (mul_le_mul_of_nonneg_right hy' hq.le)
    rw [inner_sub_right] at h2
    have h3 : 0 ≤ Real.sqrt (s.S + ‖g‖ ^ 2) / (2 * s.B) * ‖w - y‖ ^ 2 := by positivity
    linarith only [h1, h2, h3]
  · intro u hu
    dsimp only
    have hinc : Real.sqrt V ≤ Real.sqrt (V + ‖g‖ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h := (hs.closed u hu).trans (mul_le_mul_of_nonneg_left hinc (by positivity))
    rw [inner_sub_right, inner_add_left]
    linarith only [h]

private theorem step_inv {s : State E} {V : ℝ} {R : E → ℝ} (g : E)
    (hK : Convex ℝ K) (ha : a ∈ K) (hP : ∀ x, IsProjection K x (P x))
    (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ D) (hu : D ≤ U) (hU : 0 < U)
    (hs : Inv K a D s V R) :
    Inv K a D (step P a U s g) (V + ‖g‖ ^ 2)
      (fun u => R u + inner ℝ g (s.x - u)) := by
  unfold step
  dsimp only
  split
  · rename_i hzero
    have hg : g = 0 := norm_eq_zero.mp (by nlinarith only [hzero, hs.energy])
    simpa [hg] using hs
  · rename_i hnz
    have hq := Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg hs.energy (sq_nonneg ‖g‖)) (Ne.symm hnz))
    have hupper (x : E) (hx : x ∈ K) (z : E) (hz : z ∈ K) :=
      (hd x hx z hz).trans hu
    have hw := hP (s.x - (s.B / Real.sqrt (s.S + ‖g‖ ^ 2)) • g)
    have hy := hP (a - (U / Real.sqrt (s.S + ‖g‖ ^ 2)) • (s.h + g))
    have hcomp (u : E) (hu' : u ∈ K) :=
      projected_comparator hK hu' hU hq hupper hy
    split
    · exact accumulate hK hs hq hw hy.mem hcomp (by assumption)
    · exact renew ha hd hs hw.mem hy.mem hcomp (by assumption)

/-- The current prediction depends on previous gradients only. -/
theorem nonanticipating {g g' : ℕ → E} (t : ℕ) (h : ∀ i < t, g i = g' i) :
    play P a U g t = play P a U g' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [play, play, ih (fun i hi => h i (by omega)), h t (by omega)]

private theorem play_inv (g : ℕ → E)
    (hK : Convex ℝ K) (ha : a ∈ K) (hP : ∀ x, IsProjection K x (P x))
    (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ D) (hu : D ≤ U) (hU : 0 < U)
    (t : ℕ) :
    Inv K a D (play P a U g t) (∑ i ∈ range t, ‖g i‖ ^ 2)
      (fun u => ∑ i ∈ range t, inner ℝ (g i) ((play P a U g i).x - u)) := by
  induction t with
  | zero =>
    have hD := (norm_nonneg _).trans (hd a ha a ha)
    apply start_inv ha le_rfl (by positivity) <;> simp
  | succ t ih =>
    simp only [sum_range_succ]
    rw [play]
    exact step_inv (g t) hK ha hP hd hu hU ih

/-- Every prediction is feasible, including rounds with zero gradients. -/
theorem feasible (g : ℕ → E)
    (hK : Convex ℝ K) (ha : a ∈ K) (hP : ∀ x, IsProjection K x (P x))
    (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ D) (hu : D ≤ U) (hU : 0 < U)
    (t : ℕ) : (play P a U g t).x ∈ K :=
  (play_inv g hK ha hP hd hu hU t).feasible

/-- The sharper accounting charges 9B for closed phases and 4B for the
last phase, giving 26D before rounding to 28D. The subgradient
hypothesis needs to hold only at the realized predictions and comparator. -/
theorem energy_regret (g : ℕ → E) (f : ℕ → E → ℝ) (T : ℕ)
    (hK : Convex ℝ K) (ha : a ∈ K) (hP : ∀ x, IsProjection K x (P x))
    (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ D) (hu : D ≤ U) (hU : 0 < U)
    (u : E) (hmem : u ∈ K)
    (hsub : ∀ t < T, f t (play P a U g t).x +
      inner ℝ (g t) (u - (play P a U g t).x) ≤ f t u) :
    ∑ t ∈ range T, (f t (play P a U g t).x - f t u) ≤
      28 * D * Real.sqrt (∑ t ∈ range T, ‖g t‖ ^ 2) := by
  have hs := play_inv g hK ha hP hd hu hU T
  have hb := (norm_nonneg _).trans hs.radius
  have hD := (norm_nonneg _).trans (hd a ha a ha)
  have hcur := (hs.current u hmem).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.localEnergy) (by positivity))
  have hcap := mul_le_mul_of_nonneg_right hs.cap
    (Real.sqrt_nonneg (∑ t ∈ range T, ‖g t‖ ^ 2))
  calc
    _ ≤ ∑ t ∈ range T, inner ℝ (g t) ((play P a U g t).x - u) := by
      refine sum_le_sum fun t ht => ?_
      have h := hsub t (mem_range.mp ht)
      rw [← neg_sub (play P a U g t).x u, inner_neg_right] at h
      linarith only [h]
    _ ≤ _ := by
      have hzero := mul_nonneg hD (Real.sqrt_nonneg (∑ t ∈ range T, ‖g t‖ ^ 2))
      linarith only [hs.closed u hmem, hcur, hcap, hzero]

/-- With a rough upper bound `U`, the guarantee uses the actual diameter
bound `D` and the realized gradient bound `G`. Neither is used by the step. -/
theorem regret (g : ℕ → E) (f : ℕ → E → ℝ) (T : ℕ) {G : ℝ}
    (hK : Convex ℝ K) (ha : a ∈ K) (hP : ∀ x, IsProjection K x (P x))
    (hd : ∀ x ∈ K, ∀ z ∈ K, ‖x - z‖ ≤ D) (hu : D ≤ U) (hU : 0 < U)
    (hG : 0 ≤ G) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (u : E) (hmem : u ∈ K)
    (hsub : ∀ t < T, f t (play P a U g t).x +
      inner ℝ (g t) (u - (play P a U g t).x) ≤ f t u) :
    ∑ t ∈ range T, (f t (play P a U g t).x - f t u) ≤
      28 * D * G * Real.sqrt T := by
  have hD := (norm_nonneg _).trans (hd a ha a ha)
  have hsum : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    calc
      _ ≤ ∑ _t ∈ range T, G ^ 2 :=
        sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) _
      _ = _ := by simp
  apply (energy_regret g f T hK ha hP hd hu hU u hmem hsub).trans
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum)
    (show 0 ≤ 28 * D by positivity)).trans
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hG]
  exact le_of_eq (by ring)

end LeanOptimization.UnknownScales
