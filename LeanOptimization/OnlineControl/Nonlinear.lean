module

public import LeanOptimization.FirstOrder.Weighted

/-!
# Finite-state lifting and prediction from the observed history

Hazan and Singh, *Introduction to Online Control*, Chapters 12 and 13.
All outputs are indexed from zero. The observer predicts the current
output before assimilating it. An observer run on the observed trajectory
and the same observer run on the lifted trajectory generally disagree.
The transfer below keeps the cost of this change of inputs explicit.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Nonlinear

open Finset

section Net

variable {X Y ι : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup Y] [Module ℝ Y]

/-- Linear extension from the finite set of basis vectors. -/
noncomputable def columns (v : ι → Y) : (ι → ℝ) →ₗ[ℝ] Y where
  toFun z := ∑ i, z i • v i
  map_add' a b := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a b := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_assoc]

/-- A one-hot vector selects the corresponding column. -/
theorem columns_single (v : ι → Y) (i : ι) :
    columns v (Pi.single i 1) = v i := by
  change ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j • v j = v i
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_smul]

/-- Each column routes all mass to the selected successor. -/
noncomputable def transition (f : X → X) (s : ι → X) (q : X → ι) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  columns (fun j => Pi.single (q (f (s j))) 1)

/-- Linear observations with columns h(sᵢ). -/
noncomputable def readout (h : X → Y) (s : ι → X) : (ι → ℝ) →ₗ[ℝ] Y :=
  columns (fun j => h (s j))

variable {f : X → X} {h : X → Y} {s : ι → X} {q : X → ι} {ε : ℝ}

/-- Iterating the linear lift preserves the one-hot representation. -/
theorem one_hot (f : X → X) (s : ι → X) (q : X → ι) (a : X) (t : ℕ) :
    (transition f s q)^[t] (Pi.single (q a) 1) =
      Pi.single ((fun i => q (f (s i)))^[t] (q a)) 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact columns_single _ _

/-- The output of the finite-dimensional linear system. -/
noncomputable def lifted (f : X → X) (h : X → Y) (s : ι → X) (q : X → ι)
    (a : X) (t : ℕ) : Y :=
  readout h s ((transition f s q)^[t] (Pi.single (q a) 1))

variable [PseudoMetricSpace X]

omit [Fintype ι] [DecidableEq ι] in
/-- The covering property alone suffices for this estimate. -/
theorem grid_error (net : ∀ x, dist x (s (q x)) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (a : X) (t : ℕ) :
    dist (f^[t] a) (s ((fun i => q (f (s i)))^[t] (q a))) ≤ ((t : ℝ) + 1) * ε := by
  induction t with
  | zero => simpa using net a
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
    let b := s ((fun i => q (f (s i)))^[t] (q a))
    refine (dist_triangle _ (f b) _).trans ?_
    exact (add_le_add ((hf _ b).trans ih) (net (f b))).trans (le_of_eq (by ring))

/-- Theorem 13.1, pointwise, for any finite net and any covering selector. -/
theorem discretization (net : ∀ x, dist x (s (q x)) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hh : ∀ x y, ‖h x - h y‖ ≤ dist x y) (a : X) (t : ℕ) :
    ‖h (f^[t] a) - lifted f h s q a t‖ ≤ ((t : ℝ) + 1) * ε := by
  rw [lifted, one_hot, readout, columns_single]
  exact (hh _ _).trans (grid_error net hf a t)

end Net

/-- The sum of the squared pointwise bounds, with the exact finite constant. -/
theorem square_budget (ε : ℝ) (T : ℕ) :
    (∑ t ∈ range T, (((t : ℝ) + 1) * ε) ^ 2) =
      ε ^ 2 * T * (T + 1) * (2 * T + 1) / 6 := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem square_budget_le (ε : ℝ) (T : ℕ) :
    ε ^ 2 * T * (T + 1) * (2 * T + 1) / 6 ≤ (T : ℝ) ^ 3 * ε ^ 2 := by
  rw [← square_budget]
  calc
    _ ≤ ∑ _t ∈ range T, (T : ℝ) ^ 2 * ε ^ 2 := by
      apply sum_le_sum
      intro t ht
      rw [mul_pow]
      have h : (t : ℝ) + 1 ≤ T := by exact_mod_cast mem_range.mp ht
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Theorem 13.1, cumulative squared loss. Combine with square_budget_le for T³ ε². -/
theorem discretization_squared {X Y ι : Type*} [PseudoMetricSpace X]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [Module ℝ Y]
    {f : X → X} {h : X → Y} {s : ι → X} {q : X → ι} {ε : ℝ}
    (net : ∀ x, dist x (s (q x)) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hh : ∀ x y, ‖h x - h y‖ ≤ dist x y) (a : X) (T : ℕ) :
    (∑ t ∈ range T, ‖h (f^[t] a) - lifted f h s q a t‖ ^ 2) ≤
      ε ^ 2 * T * (T + 1) * (2 * T + 1) / 6 := by
  rw [← square_budget]
  exact sum_le_sum fun t _ =>
    pow_le_pow_left₀ (norm_nonneg _) (discretization net hf hh a t) 2

section Observer

variable {S Y Z : Type*} [AddCommGroup S] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {A : S →+ S} {C : S →+ Y} {L : Y →+ S} {D : S →+ Z}
variable {x : ℕ → S} {u : ℕ → S} {a : S} {y : ℕ → Y}
variable {ρ b c G ε : ℝ}

/-- The observer consumes the observation at t only after predicting it.
The known forcing u includes the effect of any control. -/
def observer (A : S →+ S) (C : S →+ Y) (L : Y →+ S)
    (u : ℕ → S) (a : S) (y : ℕ → Y) : ℕ → S
  | 0 => a
  | t+1 =>
    let z := observer A C L u a y t
    A z + u t + L (y t - C z)

/-- The difference between a lifted trajectory and an observer driven
by actual outputs has an extra forcing term. -/
theorem observer_difference (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (C : S →+ Y) (L : Y →+ S) (a : S) (y : ℕ → Y) (t : ℕ) :
    let z := observer A C L u a y
    x (t+1) - z (t+1) =
      (A (x t - z t) - L (C (x t - z t))) + L (C (x t) - y t) := by
  simp only [dyn t, observer, map_sub]
  abel

/-- In coordinates D where the closed loop contracts by ρ, the initial
error decays. Each observation perturbation injects an additional error.
For b bounding D ∘ L, one may take G = b / (1 - ρ). -/
theorem perturbed_state (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖)
    (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hG : 0 ≤ G) (hε : 0 ≤ ε) (budget : ρ * G + b ≤ G)
    (err : ∀ t : ℕ, ‖y t - C (x t)‖ ≤ ((t : ℝ) + 1) * ε) (a : S) (t : ℕ) :
    ‖D (x t - observer A C L u a y t)‖ ≤
      ρ ^ t * ‖D (x 0 - a)‖ + G * (t * ε) := by
  induction t with
  | zero => simp [observer]
  | succ t ih =>
    let z := observer A C L u a y
    have aux : ‖C (x t) - y t‖ ≤ ((t : ℝ) + 1) * ε := by
      rw [norm_sub_rev]
      exact err t
    have step := observer_difference dyn C L a y t
    dsimp only at step
    rw [step, map_add, Nat.cast_succ, pow_succ]
    refine (norm_add_le _ _).trans ?_
    have first := (stable (x t - z t)).trans (mul_le_mul_of_nonneg_left ih hρ)
    have second := (inject (C (x t) - y t)).trans (mul_le_mul_of_nonneg_left aux hb)
    refine (add_le_add first second).trans ?_
    linarith only [mul_le_mul_of_nonneg_right budget
      (show 0 ≤ ((t : ℝ) + 1) * ε by positivity), mul_nonneg (mul_nonneg hρ hG) hε]

/-- With exact observations the forcing cancels completely. -/
theorem observer_decay (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖) (hρ : 0 ≤ ρ)
    (a : S) (t : ℕ) :
    ‖D (x t - observer A C L u a (fun j => C (x j)) t)‖ ≤
      ρ ^ t * ‖D (x 0 - a)‖ := by
  induction t with
  | zero => simp [observer]
  | succ t ih =>
    have step := observer_difference dyn C L a (fun j => C (x j)) t
    simp only [sub_self, map_zero, add_zero] at step
    rw [step, pow_succ', mul_assoc]
    exact (stable _).trans (mul_le_mul_of_nonneg_left ih hρ)

end Observer

/-- Decay from the initial condition, including time zero. -/
theorem geometric_transient {ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < 1) (M : ℝ) (T : ℕ) :
    (∑ t ∈ range T, (M * ρ ^ t) ^ 2) ≤ M ^ 2 / (1 - ρ ^ 2) := by
  have pos : 0 < 1 - ρ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + ρ by positivity)]
  have bound : (∑ t ∈ range T, (ρ ^ 2) ^ t) * (1 - ρ ^ 2) ≤ 1 := by
    linarith only [geom_sum_mul (ρ ^ 2) T, pow_nonneg (sq_nonneg ρ) T]
  have swap (t : ℕ) : (ρ ^ t) ^ 2 = (ρ ^ 2) ^ t := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [mul_pow, swap, ← mul_sum]
  rw [le_div_iff₀ pos, mul_assoc]
  exact mul_le_of_le_one_right (sq_nonneg _) bound

/-- The book's constant for the rounds t = 1, ..., T, excluding time zero. -/
theorem geometric_after_start {ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < 1) (M : ℝ) (T : ℕ) :
    (∑ t ∈ range T, (M * ρ ^ (t+1)) ^ 2) ≤ M ^ 2 / (2 * (1 - ρ)) := by
  simp only [pow_succ' ρ, ← mul_assoc]
  refine (geometric_transient hρ hlt (M * ρ) T).trans ?_
  have pos : 0 < 1 - ρ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + ρ by positivity)]
  rw [div_le_div_iff₀ pos (mul_pos (by norm_num) (sub_pos.mpr hlt))]
  have aux := mul_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg (1 - ρ)))
    (show 0 ≤ 1 + 2 * ρ by positivity)
  linarith only [aux]

section Linear

variable {S Y Z : Type*} [NormedAddCommGroup S] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {A : S →+ S} {C : S →+ Y} {L : Y →+ S} {D : S →+ Z}
variable {x : ℕ → S} {u : ℕ → S} {ρ c R : ℝ}

/-- Theorem 12.5, contraction part, given the coordinate bounds.
For a diagonalization, D maps into the eigenbasis, and the two factors
are the operator bounds of D and its inverse. -/
theorem contraction (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖) (hρ : 0 ≤ ρ)
    {p q : ℝ} (hq : 0 ≤ q) (forward : ∀ v, ‖D v‖ ≤ p * ‖v‖)
    (backward : ∀ v, ‖v‖ ≤ q * ‖D v‖) (a : S) (t : ℕ) :
    ‖x t - observer A C L u a (fun j => C (x j)) t‖ ≤
      p * q * ρ ^ t * ‖x 0 - a‖ := by
  refine (backward _).trans ?_
  have h := (observer_decay dyn stable hρ a t).trans
    (mul_le_mul_of_nonneg_left (forward _) (pow_nonneg hρ _))
  exact (mul_le_mul_of_nonneg_left h hq).trans (le_of_eq (by ring))

/-- Theorem 12.7. Compete with an observer fed the measured outputs.
The index i denotes a comparator on this fixed observed history.
The bound follows for any admissible gain, without choosing an optimizer. -/
theorem observer_reduction (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖) (hρ : 0 ≤ ρ) (hlt : ρ < 1)
    (output : ∀ v, ‖C v‖ ≤ c * ‖D v‖) (hc : 0 ≤ c)
    (a : S) (T : ℕ) (pred : ℕ → Y) {I : Type*} (compare : I → ℕ → Y)
    (i : I) (adm : ∀ t, compare i t = C (observer A C L u a (fun j => C (x j)) t))
    (regret : ∀ k, (∑ t ∈ range T, ‖C (x (t+1)) - pred (t+1)‖ ^ 2) ≤
      (∑ t ∈ range T, ‖C (x (t+1)) - compare k (t+1)‖ ^ 2) + R) :
    let best := ⨅ k, ∑ t ∈ range T, ‖C (x (t+1)) - compare k (t+1)‖ ^ 2
    (∑ t ∈ range T, ‖C (x (t+1)) - pred (t+1)‖ ^ 2) ≤ best + R ∧
      best + R ≤ R + (c * ‖D (x 0 - a)‖) ^ 2 / (2 * (1 - ρ)) := by
  let _ : Nonempty I := ⟨i⟩
  dsimp only
  constructor
  · rw [← sub_le_iff_le_add]
    exact le_ciInf fun k => sub_le_iff_le_add.mpr (regret k)
  · rw [add_comm R]
    refine add_le_add (le_trans (ciInf_le ?_ i) ?_) le_rfl
    · exact ⟨0, Set.forall_mem_range.mpr (fun _ => sum_nonneg fun _ _ => sq_nonneg _)⟩
    refine le_trans ?_ (geometric_after_start hρ hlt (c * ‖D (x 0 - a)‖) T)
    apply sum_le_sum
    intro t _
    rw [adm, ← map_sub]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((output _).trans (mul_le_mul_of_nonneg_left
      (observer_decay dyn stable hρ a (t+1)) hc)).trans (le_of_eq (by ring))

end Linear

section Transfer

variable {S Y Z : Type*} [AddCommGroup S] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {A : S →+ S} {C : S →+ Y} {L : Y →+ S} {D : S →+ Z}
variable {x : ℕ → S} {u : ℕ → S} {y : ℕ → Y} {ρ b c G ε R : ℝ}

/-- Tracking a perturbed observation stream. The decay term depends
only on initialization. The other term accounts for perturbations in
both the label and the past inputs to the predictor. -/
theorem observed_error (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖)
    (output : ∀ v, ‖C v‖ ≤ c * ‖D v‖) (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (budget : ρ * G + b ≤ G)
    (err : ∀ t : ℕ, ‖y t - C (x t)‖ ≤ ((t : ℝ) + 1) * ε) (a : S) (t : ℕ) :
    ‖y t - C (observer A C L u a y t)‖ ≤
      ((t : ℝ) + 1) * ((1 + c * G) * ε) + (c * ‖D (x 0 - a)‖) * ρ ^ t := by
  have h := perturbed_state dyn stable inject hρ hb hG hε budget err a t
  have tri := dist_triangle (y t) (C (x t)) (C (observer A C L u a y t))
  simp only [dist_eq_norm] at tri
  refine tri.trans ?_
  rw [← map_sub]
  refine (add_le_add (err t) ((output _).trans (mul_le_mul_of_nonneg_left h hc))).trans ?_
  linarith only [mul_nonneg (mul_nonneg hc hG) hε]

/-- A regret bound against the observer on the actual data transfers to
the original signal. The observer's input gain G is essential in this proof. -/
theorem perturbed_reduction (dyn : ∀ t, x (t+1) = A (x t) + u t)
    (stable : ∀ v, ‖D (A v - L (C v))‖ ≤ ρ * ‖D v‖)
    (output : ∀ v, ‖C v‖ ≤ c * ‖D v‖) (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (budget : ρ * G + b ≤ G)
    (err : ∀ t : ℕ, ‖y t - C (x t)‖ ≤ ((t : ℝ) + 1) * ε) (a : S)
    (T : ℕ) (pred : ℕ → Y)
    (regret : (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤ R +
      ∑ t ∈ range T, ‖y t - C (observer A C L u a y t)‖ ^ 2) :
    (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤
      R + 2 * T ^ 3 * ((1 + c * G) * ε) ^ 2 + 2 * ((c * ‖D (x 0 - a)‖) ^ 2 / (1 - ρ ^ 2)) := by
  let δ := (1 + c * G) * ε
  let M := c * ‖D (x 0 - a)‖
  have total : (∑ t ∈ range T, ‖y t - C (observer A C L u a y t)‖ ^ 2) ≤
      ∑ t ∈ range T, (2 * (((t : ℝ) + 1) * δ) ^ 2 + 2 * (M * ρ ^ t) ^ 2) := by
    apply sum_le_sum
    intro t _
    have h := observed_error dyn stable output inject hρ hb hc hG hε budget err a t
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    change (((t : ℝ) + 1) * δ + M * ρ ^ t) ^ 2 ≤ _
    linarith only [sq_nonneg (((t : ℝ) + 1) * δ - M * ρ ^ t)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, square_budget] at total
  have hsum := total.trans (add_le_add
    (mul_le_mul_of_nonneg_left (square_budget_le δ T) (by norm_num))
    (mul_le_mul_of_nonneg_left (geometric_transient hρ hlt M T) (by norm_num)))
  refine (regret.trans (add_le_add le_rfl hsum)).trans (le_of_eq ?_)
  dsimp [M, δ]
  ring

end Transfer

/-- Corrected Theorem 13.3 for the one-hot construction. The measured stream
drives the observer. A coordinate map D certifies contraction and the two
operator estimates bound input injection and output readout in those
coordinates. No optimizing grid or observer is required. -/
theorem nonlinear_prediction {X Y Z ι : Type*} [PseudoMetricSpace X]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] {f : X → X} {h : X → Y} {s : ι → X} {q : X → ι}
    {ε ρ b c G R : ℝ} (net : ∀ x, dist x (s (q x)) ≤ ε)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hh : ∀ x y, ‖h x - h y‖ ≤ dist x y) (x₀ : X)
    (L : Y →+ (ι → ℝ)) (D : (ι → ℝ) →+ Z)
    (stable : ∀ v, ‖D (transition f s q v - L (readout h s v))‖ ≤ ρ * ‖D v‖)
    (output : ∀ v, ‖readout h s v‖ ≤ c * ‖D v‖) (inject : ∀ d, ‖D (L d)‖ ≤ b * ‖d‖)
    (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hG : 0 ≤ G)
    (budget : ρ * G + b ≤ G) (a : ι → ℝ) (T : ℕ) (pred : ℕ → Y)
    (regret :
      let y := fun t => h (f^[t] x₀)
      let z := observer (transition f s q).toAddMonoidHom (readout h s).toAddMonoidHom
        L (fun _ => 0) a y
      (∑ t ∈ range T, ‖y t - pred t‖ ^ 2) ≤ R +
        ∑ t ∈ range T, ‖y t - readout h s (z t)‖ ^ 2) :
    (∑ t ∈ range T, ‖h (f^[t] x₀) - pred t‖ ^ 2) ≤
      R + 2 * T ^ 3 * ((1 + c * G) * ε) ^ 2 +
        2 * ((c * ‖D (Pi.single (q x₀) 1 - a)‖) ^ 2 / (1 - ρ ^ 2)) := by
  let A := (transition f s q).toAddMonoidHom
  let C := (readout h s).toAddMonoidHom
  let x := fun t => (transition f s q)^[t] (Pi.single (q x₀) 1)
  have dyn (t : ℕ) : x (t+1) = A (x t) + (0 : ι → ℝ) := by
    rw [add_zero]
    exact Function.iterate_succ_apply' _ t _
  exact perturbed_reduction (A := A) (C := C) (D := D) (x := x) (u := fun _ => 0)
    (y := fun t => h (f^[t] x₀)) dyn stable output inject hρ hlt hb hc hG
    (dist_nonneg.trans (net x₀)) budget (discretization net hf hh x₀) a T pred regret

section LowerBound

variable {d : ℕ} [NeZero d]

/-- Rotate d coordinates and read the first coordinate. -/
def rotate (d : ℕ) [NeZero d] : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x ⟨(i.val + 1) % d, Nat.mod_lt _ (NeZero.pos _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Autonomous trajectory started at independent uniform signs. -/
noncomputable def signStream (ω : Fin d → Bool) (t : ℕ) : ℝ :=
  (rotate d)^[t] (fun i => if ω i then 1 else -1) 0

theorem sign_observation (ω : Fin d → Bool) {t : ℕ} (ht : t < d) :
    signStream ω t = if ω ⟨t, ht⟩ then 1 else -1 := by
  have h (x : Fin d → ℝ) (t : ℕ) (i : Fin d) (hi : i.val + t < d) :
      (rotate d)^[t] x i = x ⟨i.val + t, hi⟩ := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      let j : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (NeZero.pos _)⟩
      have hj : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      change (rotate d)^[t] x j = _
      rw [ih j (by omega)]
      congr 1
      apply Fin.ext
      dsimp
      omega
  unfold signStream
  rw [h _ _ _ (by simpa using ht)]
  simp

/-- Flip a single unseen coordinate. -/
def flipSign (i : Fin d) : Equiv.Perm (Fin d → Bool) where
  toFun ω j := if j = i then !(ω j) else ω j
  invFun ω j := if j = i then !(ω j) else ω j
  left_inv ω := by funext j; by_cases e : j = i <;> simp [e]
  right_inv ω := by funext j; by_cases e : j = i <;> simp [e]

/-- Pair the two signs after fixing the past and the learner's seed. -/
theorem sign_round (g : ℕ → (ℕ → ℝ) → ℝ)
    (online : ∀ t y z, (∀ i < t, y i = z i) → g t y = g t z)
    {t : ℕ} (ht : t < d) :
    (Fintype.card (Fin d → Bool) : ℝ) ≤
      ∑ ω : Fin d → Bool, (signStream ω t - g t (signStream ω)) ^ 2 := by
  let e := flipSign (⟨t, ht⟩ : Fin d)
  let cost (ω : Fin d → Bool) := (signStream ω t - g t (signStream ω)) ^ 2
  have hp (ω : Fin d → Bool) (_ : ω ∈ univ) : (2 : ℝ) ≤ cost ω + cost (e ω) := by
    have agree : g t (signStream (e ω)) = g t (signStream ω) := by
      apply online
      intro i hi
      rw [sign_observation _ (hi.trans ht), sign_observation _ (hi.trans ht)]
      have hne : (⟨i, hi.trans ht⟩ : Fin d) ≠ ⟨t, ht⟩ :=
        fun h => hi.ne (congrArg Fin.val h)
      simp [e, flipSign, hne]
    unfold cost
    rw [agree, sign_observation _ ht, sign_observation _ ht]
    have sq := sq_nonneg (g t (signStream ω))
    cases v : ω ⟨t, ht⟩ <;> simp [e, flipSign, v] <;> linarith only [sq]
  have H := sum_le_sum hp
  rw [sum_add_distrib, Equiv.sum_comp e cost, sum_const, card_univ, nsmul_eq_mul] at H
  change _ ≤ ∑ ω, cost ω
  linarith only [H]

/-- Theorem 12.1. The uniform average is at least d for every fixed
random seed of an online predictor. Conditioning on the seed avoids
any restriction on how the algorithm uses its own randomness. -/
theorem sign_lower_bound (d : ℕ) [NeZero d] {T : ℕ} (hT : d ≤ T)
    (g : ℕ → (ℕ → ℝ) → ℝ)
    (online : ∀ t y z, (∀ i < t, y i = z i) → g t y = g t z) :
    (d : ℝ) ≤ (∑ ω : Fin d → Bool, ∑ t ∈ range T,
     (signStream ω t - g t (signStream ω)) ^ 2) / Fintype.card (Fin d → Bool) := by
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos), sum_comm]
  calc
    _ = ∑ _t ∈ range d, (Fintype.card (Fin d → Bool) : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ t ∈ range d, ∑ ω : Fin d → Bool,
        (signStream ω t - g t (signStream ω)) ^ 2 :=
      sum_le_sum fun _ ht => sign_round g online (mem_range.mp ht)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hT) fun _ _ _ =>
      sum_nonneg (fun _ _ => sq_nonneg _)

end LowerBound

end LeanOptimization.OnlineControl.Nonlinear
