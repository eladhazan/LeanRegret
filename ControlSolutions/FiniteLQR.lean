module

public import LeanControl.LQRCovariance

/-! Exercises 5.1 and 5.3. Backward induction for the finite-horizon regulator.

Stage n has n+1 steps left. The coefficients and the fresh centered noise law may
all depend on n. The Bellman square and the trace identity come from LeanControl. -/

@[expose] public section

namespace ControlSolutions.FiniteLQR

open MeasureTheory LeanOptimization.OnlineControl.Quadratic

noncomputable section

variable {X U ι : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  [MeasurableSpace X] [Fintype ι]

omit [MeasurableSpace X] in
/-- The control Hessian (up to a factor of two) stays positive definite even
when the continuation form has a kernel. -/
theorem control_pd (B : U →ₗ[ℝ] X) {S : Form X} {R : Form U}
    (hs : PSD S) (hr : PD R) : PD (R + S.compl₁₂ B B) := by
  constructor
  · intro u v
    change R u v + S (B u) (B v) = R v u + S (B v) (B u)
    rw [hr.1 u v, hs.1 (B u) (B v)]
  · exact fun u hu => add_pos_of_pos_of_nonneg (hr.2 u hu) (hs.2 (B u))

/-- Any deviation from the prescribed gain strictly increases the one-step
objective with the optimal continuation. -/
theorem unique {μ : Measure X} [IsProbabilityMeasure μ] (h : Centered μ)
    {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {S : Form X} {R : Form U} {K : X →ₗ[ℝ] U}
    (Q : Form X) (hs : PSD S) (hr : PD R) (hk : Stationary A B S R K)
    (c : ℝ) (x : X) (u : U) (hu : u ≠ K x) :
    step A B Q S R K x x + (c + ∫ w, S w w ∂μ) <
      Q x x + R u u + (∫ w, S (A x + B u + w) (A x + B u + w) + c ∂μ) := by
  rw [bellman h Q hs hr.psd hk c x u, add_assoc]
  exact lt_add_of_pos_right _ ((control_pd B hs hr).2 _ (sub_ne_zero.mpr hu))

section Varying

variable (μ : ℕ → Measure X) (A : ℕ → X →ₗ[ℝ] X) (B : ℕ → U →ₗ[ℝ] X)
  (Q : ℕ → Form X) (R : ℕ → Form U)

def total (π : ℕ → X → U) : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => Q n x x + R n (π n x) (π n x) +
      ∫ w, total π n (A n x + B n (π n x) + w) ∂(μ n)

def admissible (π : ℕ → X → U) (T : ℕ) : Prop :=
  ∀ n < T, ∀ x, Integrable
    (fun w => total μ A B Q R π n (A n x + B n (π n x) + w)) (μ n)

variable [FiniteDimensional ℝ U]

omit [MeasurableSpace X] in
private theorem gains (hq : ∀ n, PSD (Q n)) (hr : ∀ n, PD (R n)) :
    ∃ (S : ℕ → Form X) (K : ℕ → X →ₗ[ℝ] U), S 0 = 0 ∧ ∀ n, PSD (S n) ∧
      Stationary (A n) (B n) (S n) (R n) (K n) ∧
      S (n+1) = step (A n) (B n) (Q n) (S n) (R n) (K n) := by
  let gain (n : ℕ) (p : {S : Form X // PSD S}) :=
    (gain_exists (A n) (B n) p.property (hr n)).choose
  let start : {S : Form X // PSD S} := ⟨0, by simp [PSD]⟩
  let update (n : ℕ) (p : {S : Form X // PSD S}) : {S : Form X // PSD S} :=
    ⟨step (A n) (B n) (Q n) p.val (R n) (gain n p),
      step_psd _ _ _ (hq n) p.property (hr n).psd⟩
  let seq : ℕ → {S : Form X // PSD S} := Nat.rec start update
  exact ⟨fun n => (seq n).val, fun n => gain n (seq n), rfl, fun n =>
    ⟨(seq n).property, (gain_exists _ _ (seq n).property (hr n)).choose_spec, rfl⟩⟩

/-- Exercise 5.1. The Riccati recursion and trace offset give the value for every
state at every horizon, attained by linear feedback against every admissible policy. -/
theorem varying [∀ n, IsProbabilityMeasure (μ n)] (b : Module.Basis ι ℝ X)
    (h : ∀ n, Centered (μ n)) (hq : ∀ n, PSD (Q n)) (hr : ∀ n, PD (R n)) :
    ∃ (S : ℕ → Form X) (c : ℕ → ℝ) (K : ℕ → X →ₗ[ℝ] U), S 0 = 0 ∧ c 0 = 0 ∧
      (∀ n, Stationary (A n) (B n) (S n) (R n) (K n) ∧
        S (n+1) = step (A n) (B n) (Q n) (S n) (R n) (K n) ∧
        c (n+1) = c n + Matrix.trace (formMatrix b (S n) * secondMoment b (μ n))) ∧
      ∀ T, PSD (S T) ∧ admissible μ A B Q R (fun n => K n) T ∧
        (∀ x, total μ A B Q R (fun n => K n) T x = S T x x + c T) ∧
        (∀ π, admissible μ A B Q R π T → ∀ x, S T x x + c T ≤ total μ A B Q R π T x) := by
  obtain ⟨S, K, h0, seq⟩ := gains A B Q R hq hr
  let c (T : ℕ) : ℝ := ∑ n ∈ Finset.range T, ∫ w, S n w w ∂(μ n)
  have offset (n : ℕ) : c (n+1) = c n + ∫ w, S n w w ∂(μ n) := Finset.sum_range_succ _ n
  have val (T : ℕ) (x : X) : total μ A B Q R (fun n => K n) T x = S T x x + c T := by
    induction T generalizing x with
    | zero => simp [total, c, h0]
    | succ n ih =>
      obtain ⟨hs, hk, hp⟩ := seq n
      simp only [total, ih]
      rw [bellman (h n) (Q n) hs (hr n).psd hk (c n) x (K n x), hp, offset]
      simp
  refine ⟨S, c, K, h0, by simp [c], ?_, fun T => ⟨(seq T).1, ?_, val T, ?_⟩⟩
  · intro n
    exact ⟨(seq n).2.1, (seq n).2.2, by rw [offset, quadratic_trace b (h n)]⟩
  · intro n _ x
    simp only [val]
    exact (average_step (h n) (S n) _ (c n)).1
  · intro π ok x
    induction T generalizing x with
    | zero => simp [total, c, h0]
    | succ n ih =>
      obtain ⟨hs, hk, hp⟩ := seq n
      have prev : admissible μ A B Q R π n := fun i hi => ok i (Nat.lt_succ_of_lt hi)
      let z := A n x + B n (π n x)
      have cmp := integral_mono (average_step (h n) (S n) z (c n)).1
        (ok n (Nat.lt_succ_self n) x) (fun w => ih prev (z + w))
      rw [total, hp, offset]
      refine le_trans ?_ (add_le_add le_rfl cmp)
      rw [bellman (h n) (Q n) hs (hr n).psd hk (c n) x (π n x)]
      exact le_trans (le_add_of_nonneg_right ((hr n).psd.2 (π n x - K n x)))
        (le_add_of_nonneg_right (hs.2 (B n (π n x - K n x))))

end Varying

/-- Exercise 5.3. The constant-coefficient theorem in LeanControl already allows
a semidefinite state penalty. It includes the trace correction and policy comparison. -/
theorem semidefinite {μ : Measure X} [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (b : Module.Basis ι ℝ X) (h : Centered μ) (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X)
    {Q : Form X} {R : Form U} (hq : PSD Q) (hr : PD R) :
    ∃ (S : ℕ → Form X) (c : ℕ → ℝ) (K : ℕ → X →ₗ[ℝ] U),
      c 0 = 0 ∧
      (∀ n, c (n+1) = c n + Matrix.trace (formMatrix b (S n) * secondMoment b μ)) ∧
      ∀ T, PSD (S T) ∧ Admissible μ A B Q R (fun n => K n) T ∧
        (∀ x, cost μ A B Q R (fun n => K n) T x = S T x x + c T) ∧
        (∀ π, Admissible μ A B Q R π T → ∀ x, S T x x + c T ≤ cost μ A B Q R π T x) :=
  finite_lqr_covariance b h A B hq hr

end
end ControlSolutions.FiniteLQR
