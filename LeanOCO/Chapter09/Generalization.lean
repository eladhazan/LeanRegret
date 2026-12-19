module

public import LeanOCO.Chapter09.Azuma
public import Mathlib.Analysis.Convex.Jensen

/-!
# From online predictions to population risk

Hazan, *Introduction to Online Convex Optimization*, §9.2.
Each prediction can be an arbitrary function of the previous data.
We refresh a coordinate of the product law to prove conditional
centering directly, then use a single martingale for the excess loss.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset Real
open scoped Classical

variable {Z H : Type*} [Fintype Z] {T : ℕ}

private def refresh (t : Fin T) (sz : (Fin T → Z) × Z) : (Fin T → Z) × Z :=
  (Function.update sz.1 t sz.2, sz.1 t)

omit [Fintype Z] in
private theorem refresh_involutive (t : Fin T) :
    Function.Involutive (refresh (Z := Z) t) := by
  rintro ⟨s,z⟩
  simp [refresh]

private theorem refresh_mass (p : Law Z) (t : Fin T) (s : Fin T → Z) (z : Z) :
    (iid p T).mass (Function.update s t z) * p.mass (s t) =
      (iid p T).mass s * p.mass z := by
  simp only [iid]
  rw [← mul_prod_erase _ _ (mem_univ t), ← mul_prod_erase univ (fun i => p.mass (s i)) (mem_univ t)]
  rw [prod_congr (s₁ := univ.erase t) (s₂ := univ.erase t)
    (f := fun i => p.mass (Function.update s t z i)) (g := fun i => p.mass (s i))
    rfl (fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]), Function.update_self]
  ring

/-- Inserting an independent draw at any fixed index preserves the full law. -/
theorem iid_refresh (p : Law Z) (t : Fin T) (f : (Fin T → Z) → ℝ) :
    (iid p T).avg (fun s => p.avg (fun z => f (Function.update s t z))) =
    (iid p T).avg f := by
  let g := fun sz : (Fin T → Z) × Z => (iid p T).mass sz.1 * (p.mass sz.2 * f sz.1)
  have he := Equiv.sum_comp (refresh_involutive (Z := Z) t).toPerm g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  calc
    _ = ∑ s, ∑ z, g (refresh t (s,z)) := by
      unfold Law.avg
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      simp only [g, refresh, ← mul_assoc, refresh_mass]
    _ = ∑ s, ∑ z, g (s,z) := he
    _ = _ := by
      simp only [g, ← mul_sum, ← sum_mul, p.total, one_mul, Law.avg]

/-- At time t, predictions may depend only on samples before t. -/
def Predictable (x : Fin T → (Fin T → Z) → H) : Prop :=
  ∀ t s s', (∀ i < t, s i = s' i) → x t s = x t s'

/-- Expected loss under a fresh independent example. The example type
can encode both the input and the label. -/
noncomputable def risk (p : Law Z) (loss : H → Z → ℝ) (u : H) : ℝ := p.avg (loss u)

/-- One half of the population minus empirical excess loss. -/
noncomputable def discrepancy (p : Law Z) (loss : H → Z → ℝ)
    (x : Fin T → (Fin T → Z) → H) (u : H) (t : Fin T) (s : Fin T → Z) : ℝ :=
  (risk p loss (x t s) - risk p loss u - (loss (x t s) (s t) - loss u (s t))) / 2

theorem discrepancy_centered (p : Law Z) (loss : H → Z → ℝ)
    {x : Fin T → (Fin T → Z) → H} (hx : Predictable x) (u : H) :
    Centered (iid p T) (discrepancy p loss x u) := by
  intro t b hb
  rw [← iid_refresh p t]
  have hz (s : Fin T → Z) : p.avg (fun z =>
      b (Function.update s t z) * discrepancy p loss x u t (Function.update s t z)) = 0 := by
    have hu (z : Z) (i : Fin T) (hi : i < t) : Function.update s t z i = s i :=
      Function.update_of_ne hi.ne _ _
    have he (z : Z) : b (Function.update s t z) = b s := by
      refine hb _ _ (fun i hi => ?_)
      unfold discrepancy
      rw [hx i (Function.update s t z) s (fun j hj => hu z j (hj.trans hi)), hu z i hi]
    simp_rw [he, discrepancy, hx t (Function.update s t _) s (hu _), Function.update_self,
      div_eq_inv_mul]
    rw [Law.avg_mul, Law.avg_mul, Law.avg_sub, Law.avg_const, Law.avg_sub]
    simp [risk]
  simp_rw [hz, Law.avg_const]

theorem risk_mem (p : Law Z) {loss : H → Z → ℝ} (u : H)
    (h : ∀ z, loss u z ∈ Set.Icc (0 : ℝ) 1) :
    risk p loss u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(p.avg_const 0).symm.le.trans (p.avg_mono (fun z => (h z).1)),
    (p.avg_mono (fun z => (h z).2)).trans_eq (p.avg_const 1)⟩

/-- The probability of a large population excess despite a small
empirical excess is exponentially small. -/
theorem excess_tail (p : Law Z) (loss : H → Z → ℝ)
    {x : Fin T → (Fin T → Z) → H} (hx : Predictable x) (u : H)
    (hb : ∀ t s z, loss (x t s) z ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ z, loss u z ∈ Set.Icc (0 : ℝ) 1) (hT : 0 < T)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (iid p T).prob (fun s =>
      (∑ t, (loss (x t s) (s t) - loss u (s t))) + T * ε <
        ∑ t, (risk p loss (x t s) - risk p loss u)) ≤
      exp (-(T * ε^2 / 8)) := by
  have hd (t : Fin T) (s : Fin T → Z) : |discrepancy p loss x u t s| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := risk_mem p (x t s) (hb t s)
    obtain ⟨h₃,h₄⟩ := risk_mem p u hu
    obtain ⟨h₅,h₆⟩ := hb t s (s t)
    obtain ⟨h₇,h₈⟩ := hu (s t)
    unfold discrepancy
    rw [abs_le]
    constructor <;> linarith
  have h := (discrepancy_centered p loss hx u).upper hd hT
    (by positivity : 0 ≤ T * ε / 2)
  rw [show (T * ε / 2)^2 / (2 * T) = T * ε^2 / 8 by field_simp; ring] at h
  refine le_trans (Law.prob_mono _ ?_) h
  intro s hs
  unfold discrepancy
  rw [← sum_div, sum_sub_distrib]
  linarith only [hs]

section Online

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The hypothesis returned by Algorithm 29. -/
noncomputable def batch (x : Fin T → (Fin T → Z) → E) (s : Fin T → Z) : E :=
  ∑ t, (T : ℝ)⁻¹ • x t s

omit [Fintype Z] in
theorem batch_mem {K : Set E} (hK : Convex ℝ K) (hT : 0 < T)
    {x : Fin T → (Fin T → Z) → E} (hx : ∀ t s, x t s ∈ K) (s : Fin T → Z) :
    batch x s ∈ K := by
  have h : (∑ _ : Fin T, (T : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  exact hK.sum_mem (fun _ _ => by positivity) h (fun t _ => hx t s)

/-- Theorem 9.5 at an arbitrary tolerance. -/
theorem online_tail (p : Law Z) {K : Set E} (loss : E → Z → ℝ)
    {x : Fin T → (Fin T → Z) → E} (hx : Predictable x) (hm : ∀ t s, x t s ∈ K)
    (hc : ∀ z, ConvexOn ℝ K (fun a => loss a z))
    (hb : ∀ a ∈ K, ∀ z, loss a z ∈ Set.Icc (0 : ℝ) 1)
    {u : E} (hu : u ∈ K) (hT : 0 < T) {R : ℝ}
    (hr : ∀ s, (∑ t, (loss (x t s) (s t) - loss u (s t))) ≤ R)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (iid p T).prob (fun s => risk p loss u + R/T + ε < risk p loss (batch x s)) ≤
      exp (-(T * ε^2 / 8)) := by
  refine le_trans (Law.prob_mono _ ?_)
    (excess_tail p loss hx u (fun t s => hb _ (hm t s)) (hb _ hu) hT hε)
  intro s hs
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hw : (∑ _ : Fin T, (T : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ ht.ne']
  have hj (z : Z) : loss (batch x s) z ≤ (T : ℝ)⁻¹ * ∑ t, loss (x t s) z := by
    have h := (hc z).map_sum_le (p := fun t => x t s) (fun _ _ => by positivity) hw
      (fun t _ => hm t s)
    simpa only [batch, smul_eq_mul, ← mul_sum] using h
  have h := p.avg_mono hj
  rw [Law.avg_mul, Law.avg_sum p univ (fun t => loss (x t s)), ← div_eq_inv_mul] at h
  conv_rhs => rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : T * risk p loss (batch x s) ≤ ∑ t, risk p loss (x t s) := by
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp h
  have hh := mul_lt_mul_of_pos_left hs ht
  rw [mul_add, mul_add, mul_div_cancel₀ _ ht.ne'] at hh
  linarith only [he, hh, hr s]

/-- Theorem 9.5. Applying a single one-sided bound to the excess
loss permits log(1/δ) in place of log(2/δ). -/
theorem online_to_batch (p : Law Z) {K : Set E} (loss : E → Z → ℝ)
    {x : Fin T → (Fin T → Z) → E} (hx : Predictable x) (hm : ∀ t s, x t s ∈ K)
    (hc : ∀ z, ConvexOn ℝ K (fun a => loss a z))
    (hb : ∀ a ∈ K, ∀ z, loss a z ∈ Set.Icc (0 : ℝ) 1)
    {u : E} (hu : u ∈ K) (hT : 0 < T) {R : ℝ}
    (hr : ∀ s, (∑ t, (loss (x t s) (s t) - loss u (s t))) ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (iid p T).prob (fun s =>
      risk p loss u + R/T + √(8 * log (1/δ) / T) < risk p loss (batch x s)) ≤ δ := by
  refine (online_tail p loss hx hm hc hb hu hT hr (sqrt_nonneg _)).trans_eq ?_
  have hl := log_nonneg (show 1 ≤ 1/δ from (le_div_iff₀ hδ).2 (by simpa))
  rw [sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity : (T : ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), one_div, log_inv, neg_neg, exp_log hδ]

/-- Accuracy form of Theorem 9.5. Split the allowed error between
regret per round and the sampling fluctuation. -/
theorem online_confidence (p : Law Z) {K : Set E} (loss : E → Z → ℝ)
    {x : Fin T → (Fin T → Z) → E} (hx : Predictable x) (hm : ∀ t s, x t s ∈ K)
    (hc : ∀ z, ConvexOn ℝ K (fun a => loss a z))
    (hb : ∀ a ∈ K, ∀ z, loss a z ∈ Set.Icc (0 : ℝ) 1)
    {u : E} (hu : u ∈ K) (hT : 0 < T) {R : ℝ}
    (hr : ∀ s, (∑ t, (loss (x t s) (s t) - loss u (s t))) ≤ R)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr' : R/T ≤ ε/2) (hs : 32 * log (1/δ) / ε^2 ≤ T) :
    (iid p T).prob (fun s => risk p loss u + ε < risk p loss (batch x s)) ≤ δ := by
  refine le_trans (Law.prob_mono _ ?_) ((online_tail p loss hx hm hc hb hu hT hr
    (half_pos hε).le).trans ?_)
  · intro s h
    linarith only [hr', h]
  rw [← exp_log hδ, exp_le_exp]
  rw [div_le_iff₀ (by positivity), one_div, log_inv] at hs
  linarith only [hs]

end Online

end LeanOCO.Chapter09
