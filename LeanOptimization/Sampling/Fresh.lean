module

public import LeanOptimization.VarianceReduction.Estimator
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Uniform sampling with a history-dependent anchor

The sample space consists of all words of length T. Resampling one letter
leaves the uniform distribution unchanged. This gives an exact second
moment for the control variate at a random query, including the squared
mean that is often dropped in the Lipschitz bound.
-/

@[expose] public section

namespace LeanOptimization.Sampling

open Finset VarianceReduction

variable {Ω ι A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι] {T : ℕ}

/-- Uniform expectation on a finite sample space. -/
noncomputable def avg (F : Ω → ℝ) : ℝ :=
  (∑ w, F w) / (Fintype.card Ω : ℝ)

theorem avg_mono {F G : Ω → ℝ} (h : ∀ w, F w ≤ G w) : avg F ≤ avg G :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

@[simp] theorem avg_const (b : ℝ) : avg (fun _ : Ω => b) = b := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [Nonempty Ω] in
theorem avg_sub (F G : Ω → ℝ) :
    avg (fun w => F w - G w) = avg F - avg G := by
  rw [avg, sum_sub_distrib, sub_div, avg, avg]

omit [Nonempty Ω] in
theorem avg_add (F G : Ω → ℝ) :
    avg (fun w => F w + G w) = avg F + avg G := by
  rw [avg, sum_add_distrib, add_div, avg, avg]

omit [Nonempty Ω] in
theorem avg_mul (a : ℝ) (F : Ω → ℝ) :
    avg (fun w => a * F w) = a * avg F := by
  rw [avg, ← mul_sum, mul_div_assoc, avg]

omit [Nonempty Ω] in
theorem avg_sum (F : ℕ → Ω → ℝ) (T : ℕ) :
    avg (fun w => ∑ t ∈ range T, F t w) = ∑ t ∈ range T, avg (F t) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

/-- The state at round t can read only letters strictly before t. -/
def Predictable (X : (Fin T → ι) → ℕ → A) : Prop :=
  ∀ t < T, ∀ w v, (∀ j : Fin T, j.val < t → w j = v j) → X w t = X v t

omit [Fintype ι] [Nonempty ι] in
theorem Predictable.update {X : (Fin T → ι) → ℕ → A} (h : Predictable X)
    (j : Fin T) (w : Fin T → ι) (i : ι) :
    X (Function.update w j i) j = X w j := by
  apply h _ j.isLt
  intro k hk
  exact Function.update_of_ne (ne_of_lt (show k < j from hk)) _ _

/-- Swapping a letter with an independent uniform letter preserves the law. -/
theorem resample (j : Fin T) (F : (Fin T → ι) → ℝ) :
    avg F = avg (fun w => avg (fun i => F (Function.update w j i))) := by
  let swap : ((Fin T → ι) × ι) → ((Fin T → ι) × ι) :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive swap := by
    rintro ⟨w, i⟩
    simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]
  let e : ((Fin T → ι) × ι) ≃ ((Fin T → ι) × ι) := ⟨swap, swap, inv, inv⟩
  have he := e.sum_comp (fun p => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ w, ∑ i, F (Function.update w j i)) = ∑ w, ∑ _i : ι, F w at he
  simp only [avg, ← sum_div, he, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_div_cancel_left₀ _ hn.ne']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ι → E → E} {grad : E → E}
    {x c z d : (Fin T → ι) → ℕ → E}

/-- An upper bound on the noise power is unnecessary here. The variance
of the component *differences* is exactly the quantity that is paid. -/
noncomputable def residual (g : ι → E → E) (grad : E → E) (c x : E) : ℝ :=
  avg (fun i => ‖g i x - g i c‖ ^ 2) - ‖grad x - grad c‖ ^ 2

theorem residual_eq (hg : IsMean Set.univ g grad) (a b : E) :
    residual g grad a b = avg (fun i => ‖grad b - estimate g grad a b i‖ ^ 2) := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := hg.variance_identity (Set.mem_univ a) (Set.mem_univ b)
  simp only [residual, avg, ← he, add_div, mul_div_cancel_left₀ _ hn.ne', add_sub_cancel_right]
  exact congrArg (fun r : ℝ => r / (Fintype.card ι : ℝ))
    (sum_congr rfl fun i _ => by rw [norm_sub_rev])

theorem moments (hg : IsMean Set.univ g grad) (hx : Predictable x)
    (hc : Predictable c) (hz : Predictable z)
    (hd : ∀ w, ∀ j : Fin T, d w j = estimate g grad (c w j) (x w j) (w j))
    (u : E) (t : ℕ) (ht : t < T) :
    avg (fun w => inner ℝ (grad (x w t) - d w t) (z w t - u)) = 0 ∧
    avg (fun w => ‖grad (x w t) - d w t‖ ^ 2) =
      avg (fun w => residual g grad (c w t) (x w t)) := by
  let j : Fin T := ⟨t, ht⟩
  have repl (w : Fin T → ι) (i : ι) :
      d (Function.update w j i) t = estimate g grad (c w t) (x w t) i := by
    change d (Function.update w j i) j = estimate g grad (c w j) (x w j) i
    rw [hd, Function.update_self, hx.update, hc.update]
  have fixX (w : Fin T → ι) (i : ι) : x (Function.update w j i) t = x w t := hx.update j w i
  have fixZ (w : Fin T → ι) (i : ι) : z (Function.update w j i) t = z w t := hz.update j w i
  constructor
  · rw [resample j]
    simp only [repl, fixX, fixZ]
    have eq (w : Fin T → ι) :
        avg (fun i => inner ℝ (grad (x w t) - estimate g grad (c w t) (x w t) i)
          (z w t - u)) = 0 := by
      rw [avg, ← sum_inner, sum_sub_distrib, hg.estimate_sum (Set.mem_univ _) (Set.mem_univ _),
        sum_const, card_univ, sub_self, inner_zero_left, zero_div]
    simp only [eq, avg_const]
  · rw [resample j]
    simp only [repl, fixX, residual_eq hg]

end LeanOptimization.Sampling
