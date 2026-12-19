module

public import LeanOCO.Chapter09.PAC
public import LeanOCO.Chapter09.NoFreeLunch

/-!
# Learning theory exercises

Hazan, *Introduction to Online Convex Optimization*, §9.5, Exercises 1–3.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset Real
open scoped Classical

/-- Exercise 1. The domain depends only on the accuracy and sample size. -/
theorem hard_domain (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ A : (Fin m → Fin (n+1) × Bool) → Fin (n+1) → Bool,
      ∃ C : Fin (n+1) → Bool, error C C = 0 ∧ 1/2 - ε ≤
        (iid (uniform (Fin (n+1))) m).avg (fun s => error C (train A C s)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((m : ℝ) / (2 * ε))
  refine ⟨n, fun A => ?_⟩
  obtain ⟨C,hC,h⟩ := hard_concept A
  refine ⟨C,hC,le_trans ?_ h⟩
  rw [Fintype.card_fin]
  have hm : (m : ℝ) / (↑(n+1 : ℕ) : ℝ) ≤ 2 * ε := by
    rw [div_le_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  linarith

variable {X H : Type*} [Fintype X]

/-- Independently resample each label from a fair coin with probability ρ.
The resulting probability of a flip is ρ/2. -/
noncomputable def noisy (p : Law X) (C : X → Bool) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Law (X × Bool) where
  mass z := p.mass z.1 * (if z.2 = C z.1 then 1 - ρ/2 else ρ/2)
  nonneg z := mul_nonneg (p.nonneg _) (by
    obtain ⟨h₁,h₂⟩ := hρ
    split <;> linarith)
  total := by
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [← p.total]
    apply sum_congr rfl
    intro x _
    cases hc : C x <;> simp [hc] <;> ring

/-- Zero-one loss of a binary classifier. -/
noncomputable def binaryLoss (eval : H → X → Bool) (h : H) (z : X × Bool) :=
  ind (eval h z.1 ≠ z.2)

theorem noisy_risk (p : Law X) (eval : H → X → Bool) (u : H)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    risk (noisy p (eval u) ρ hρ) (binaryLoss eval) u = ρ/2 := by
  unfold risk Law.avg
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, p.mass x * (ρ/2) := by
      apply sum_congr rfl
      intro x _
      cases hc : eval u x <;> simp [noisy, binaryLoss, ind, hc]
    _ = ρ/2 := by rw [← sum_mul, p.total, one_mul]

/-- Exercise 2. ERM attains the noisy target's risk up to ε. -/
theorem label_noise [Fintype H] [Nonempty H] (p : Law X) (eval : H → X → Bool) (u : H)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hs : 8 * log (Fintype.card H / δ) / ε^2 ≤ T) :
    let q := noisy p (eval u) ρ hρ
    (iid q T).prob (fun s => ρ/2 + ε <
      risk q (binaryLoss eval) (erm (binaryLoss eval) T s)) ≤ δ := by
  let q := noisy p (eval u) ρ hρ
  have hb (h : H) (z : X × Bool) : binaryLoss eval h z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold binaryLoss ind
    split <;> simp
  refine le_trans (Law.prob_mono _ ?_) (erm_confidence q (binaryLoss eval) hb hT he hd hs)
  intro s h
  exact ⟨u, by rw [noisy_risk]; exact h⟩

/-- Exercise 3, equation (9.3). The increment of the cumulative
generalization gap has absolute value at most one on every draw. -/
theorem gap_increment (p : Law X) {loss : H → X → ℝ} (u : H)
    (h : ∀ z, loss u z ∈ Set.Icc (0 : ℝ) 1) (z : X) :
    |risk p loss u - loss u z| ≤ 1 := by
  obtain ⟨hl,hu⟩ := risk_mem p u h
  obtain ⟨hl',hu'⟩ := h z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LeanOCO.Chapter09
