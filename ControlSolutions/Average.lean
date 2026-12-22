module

public import LeanControl.InfiniteLQR
public import LeanControl.LQRCovariance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exercise 5.2. Average-cost LQR with fresh centered disturbances

A lower bound from the zero-terminal-cost Riccati iteration allows even a
different competitor for each horizon. In particular no terminal moment
condition on the competing policy is needed. As in LeanControl, a policy
is indexed by the number of decisions remaining after the current one.
-/

@[expose] public section
namespace ControlSolutions.Average

open LeanOptimization.OnlineControl LeanOptimization.OnlineControl.Quadratic
open Finset Filter MeasureTheory Topology

/-- The lower half of the Cesàro limit, with strict eventual inequalities
so that competing average costs need not have limits or be bounded. -/
private theorem lower_mean {a : ℕ → ℝ} {c b : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hb : b < c) :
    ∀ᶠ n : ℕ in atTop, b < (∑ j ∈ range n, a j) / (n : ℝ) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (lt_mem_nhds hd'))
  let C := (∑ j ∈ range N, a j) - d * (N : ℝ)
  have lower (n : ℕ) (hn : N ≤ n) : d * (n : ℝ) + C ≤ ∑ j ∈ range n, a j := by
    induction n, hn using Nat.le_induction with
    | base => unfold C; linarith
    | succ n hn ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, hN n hn]
  have lim : Tendsto (fun n : ℕ => d + C / (n : ℝ)) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := d)).add
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (lt_mem_nhds hd), eventually_ge_atTop N,
    eventually_gt_atTop 0] with n h hn hpos
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  refine lt_of_lt_of_le h ?_
  rw [le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  exact lower n hn

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X}
  {Q S : Form X} {R : Form U} {K : X →ₗ[ℝ] U}

/-- Stationary linear feedback has integrable continuation costs at every stage. -/
private theorem admissible_linear (hw : Centered μ)
    (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : Form X) (R : Form U)
    (K : X →ₗ[ℝ] U) (T : ℕ) : Admissible μ A B Q R (fun _ => K) T := by
  have rep (n : ℕ) : ∃ (D : Form X) (c : ℝ), ∀ x,
      cost μ A B Q R (fun _ => K) n x = D x x + c := by
    induction n with
    | zero => exact ⟨0, 0, by simp [cost]⟩
    | succ n ih =>
      obtain ⟨D, c, val⟩ := ih
      refine ⟨step A B Q D R K, c + ∫ w, D w w ∂μ, fun x => ?_⟩
      simp only [cost, val]
      rw [(average_step hw D (A x + B (K x)) c).2, ← add_assoc]
      rfl
  intro n _ x
  obtain ⟨D, c, val⟩ := rep n
  simp only [val]
  exact (average_step hw D _ c).1

/-- The average-cost Bellman equation, with the two nonnegative terms
giving the full excess for an action other than Kx. -/
theorem equation (hw : Centered μ) (reg : Regulator A B Q R S K) (x : X) (u : U) :
    Q x x + R u u + (∫ w, S (A x + B u + w) (A x + B u + w) ∂μ) =
      S x x + (∫ w, S w w ∂μ) +
        R (u - K x) (u - K x) + S (B (u - K x)) (B (u - K x)) := by
  simpa only [add_zero, zero_add, ← reg.fixed] using
    bellman hw Q reg.psd reg.control.psd reg.gain 0 x u

/-- For any initial state, every number strictly below the trace correction
is eventually below the average cost of every admissible competitor. -/
theorem lower (hw : Centered μ) (reg : Regulator A B Q R S K)
    (x : X) {b : ℝ} (hb : b < ∫ w, S w w ∂μ) :
    ∀ᶠ T : ℕ in atTop, ∀ π, Admissible μ A B Q R π T →
      b < cost μ A B Q R π T x / (T : ℝ) := by
  obtain ⟨P, G, seq, init, lim⟩ := reg.limit
  let a (n : ℕ) := ∫ w, P n w w ∂μ
  have ha : Tendsto a atTop (𝓝 (∫ w, S w w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => S w w)
      (fun n => (hw.square (P n)).aestronglyMeasurable) (hw.square S)
    · intro n
      filter_upwards with w
      rw [Real.norm_of_nonneg ((seq n).1.2 w)]
      exact (seq.monotone reg.control.psd init w).ge_of_tendsto (lim w) n
    · exact ae_of_all μ lim
  have bound (π : ℕ → X → U) (T : ℕ) (ok : Admissible μ A B Q R π T) (y : X) :
      P T y y + (∑ j ∈ range T, a j) ≤ cost μ A B Q R π T y := by
    induction T generalizing y with
    | zero => simp [cost, init]
    | succ n ih =>
      obtain ⟨hs, hk, hp⟩ := seq n
      have prev : Admissible μ A B Q R π n := fun i hi => ok i (Nat.lt_succ_of_lt hi)
      let z := A y + B (π n y)
      let c := ∑ j ∈ range n, a j
      have cmp := integral_mono (average_step hw (P n) z c).1
        (ok n (Nat.lt_succ_self n) y) (fun w => ih prev (z + w))
      rw [cost, hp, sum_range_succ]
      refine le_trans ?_ (add_le_add le_rfl cmp)
      unfold z
      rw [bellman hw Q hs reg.control.psd hk c y (π n y)]
      exact le_trans (le_add_of_nonneg_right (reg.control.psd.2 (π n y - G n y)))
        (le_add_of_nonneg_right (hs.2 (B (π n y - G n y))))
  filter_upwards [lower_mean ha hb] with T hT
  intro π ok
  exact hT.trans_le (div_le_div_of_nonneg_right
    ((le_add_of_nonneg_left ((seq T).1.2 x)).trans (bound π T ok x)) (Nat.cast_nonneg T))

/-- The stationary policy actually attains the bound as an ordinary limit. -/
theorem attains (hw : Centered μ) (reg : Regulator A B Q R S K) (x : X) :
    Tendsto (fun T : ℕ => cost μ A B Q R (fun _ => K) T x / (T : ℝ)) atTop
      (𝓝 (∫ w, S w w ∂μ)) := by
  let c := ∫ w, S w w ∂μ
  have upper (T : ℕ) (y : X) :
      cost μ A B Q R (fun _ => K) T y ≤ S y y + (T : ℝ) * c := by
    induction T generalizing y with
    | zero => simpa [cost] using reg.psd.2 y
    | succ n ih =>
      let z := A y + B (K y)
      have cmp := integral_mono
        (admissible_linear hw A B Q R K (n+1) n (Nat.lt_succ_self n) y)
        (average_step hw S z ((n : ℝ) * c)).1 (fun w => ih (z + w))
      rw [cost]
      refine (add_le_add (le_refl _) cmp).trans ?_
      unfold z
      rw [bellman hw Q reg.psd reg.control.psd reg.gain _ y (K y), ← reg.fixed]
      simp only [sub_self, map_zero, add_zero, Nat.cast_succ]
      unfold c
      exact le_of_eq (by ring)
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [lower hw reg x hb] with T hT
    exact hT _ (admissible_linear hw A B Q R K T)
  · intro b hb
    have lim : Tendsto (fun n : ℕ => S x x / (n : ℝ) + c) atTop (𝓝 c) := by
      simpa using ((tendsto_const_nhds (x := S x x)).div_atTop
        tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := c))
    filter_upwards [lim.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with n h hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    apply lt_of_le_of_lt _ h
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm c]
    exact upper n x

/-- Exercise 5.2. For a stabilizable system with positive definite costs, the
same regulator as in the deterministic problem is optimal under fresh
centered noise with finite second moments, including Gaussian noise. -/
theorem optimal [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ X) (hw : Centered μ)
    (st : Stabilization.Stabilizable A B) (hq : PD Q) (hr : PD R) :
    ∃ (S : Form X) (K : X →ₗ[ℝ] U), Regulator A B Q R S K ∧
      (∀ T, Admissible μ A B Q R (fun _ => K) T) ∧
      ∀ x : X, let c := Matrix.trace (formMatrix e S * secondMoment e μ)
               Tendsto (fun T : ℕ => cost μ A B Q R (fun _ => K) T x / (T : ℝ))
                 atTop (𝓝 c) ∧
               ∀ b < c, ∀ᶠ T : ℕ in atTop, ∀ π, Admissible μ A B Q R π T →
                 b < cost μ A B Q R π T x / (T : ℝ) := by
  obtain ⟨S, K, reg⟩ := regulator_exists st hq hr
  refine ⟨S, K, reg, admissible_linear hw A B Q R K, fun x => ?_⟩
  dsimp only
  rw [← quadratic_trace e hw S]
  exact ⟨attains hw reg x, fun _ hb => lower hw reg x hb⟩

end ControlSolutions.Average
