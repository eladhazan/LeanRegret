module

public import LeanOptML.Harmonica
public import LeanOptML.Coherence
public import LeanOptML.Fourier

/-!
# Stability under bounded measurement noise

The deterministic implication uses a lower quadratic bound on a cone.
An elementary coherence estimate gives a standalone random-design theorem
at a quadratic cost in sparsity, for the same basis-pursuit problem used
in Proposition 11.4. This proof does not use a restricted isometry theorem.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset
open scoped Classical

variable {ι Ω : Type*} [Fintype ι] {T k : ℕ} {c : ℝ} {A : Fin T → ι → ℝ}

noncomputable def resid (A : Fin T → ι → ℝ) (y : Fin T → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ t, (predict (A t) z - y t)^2

/-- Equation (11.3). The squared constraint is equivalent for δ ≥ 0. -/
def IsBasisPursuit (A : Fin T → ι → ℝ) (y : Fin T → ℝ) (z : ι → ℝ) (δ : ℝ) : Prop :=
  resid A y z ≤ T * δ^2 ∧ ∀ b, resid A y b ≤ T * δ^2 → mass univ z ≤ mass univ b

def ConeGain (A : Fin T → ι → ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ J : Finset ι, J.card ≤ k → ∀ u, mass univ u ≤ 2 * mass J u →
    c * T * (∑ i, u i ^ 2) ≤ ∑ t, predict (A t) u ^ 2

/-- One design must work for all sparse vectors and every allowed noise. -/
def StableRecovery (A : Fin T → ι → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ J : Finset ι, ∀ (a : ι → ℝ) (y : Fin T → ℝ) (z : ι → ℝ) (δ : ℝ),
    0 ≤ δ → J.card ≤ k → (∀ i, i ∉ J → a i = 0) →
    resid A y a ≤ T * δ^2 → IsBasisPursuit A y z δ →
    Real.sqrt (∑ i, (z i - a i)^2) ≤ C * δ

/-- Both the optimum and the true vector obey the residual constraint. -/
theorem stable_of_gain (hT : 0 < T) (hc : 0 < c) (hg : ConeGain A k c) :
    StableRecovery A k (2 / Real.sqrt c) := by
  intro J a y z δ hd hJ hs hy hz
  have hcone : mass univ (z - a) ≤ 2 * mass J (z - a) := by
    linarith only [mass_cone hs z, hz.2 a hy]
  have hr : (∑ t, predict (A t) (z - a) ^ 2) ≤ 2 * resid A y z + 2 * resid A y a := by
    unfold resid
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [predict_sub]
    linarith only [sq_nonneg (predict (A t) z + predict (A t) a - 2 * y t)]
  have he := (hg J hJ (z - a) hcone).trans hr
  simp only [Pi.sub_apply] at he
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
  have ht : 0 < (T : ℝ) := by positivity
  have hbound : c * (∑ i, (z i - a i)^2) ≤ 4 * δ^2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [he, hy, hz.1]
  field_simp
  linarith only [hbound]

/-- Entrywise coherence suffices to obtain a gain of one half. -/
theorem gain_of_coherence (hk : 0 < k)
    (hdiag : ∀ i, ∑ t, A t i * A t i = (T : ℝ))
    (hcoh : ∀ i j, i ≠ j → |∑ t, A t i * A t j| ≤ (T : ℝ) / (8 * k)) :
    ConeGain A k (1/2) := by
  intro J hJ u hu
  have hs : mass univ u ^ 2 ≤ 4 * (k : ℝ) * (∑ i, u i ^ 2) := by
    have h := pow_le_pow_left₀ (mass_nonneg _ _) hu 2
    linarith only [h, mass_sq_le hJ u]
  refine le_trans ?_ (gram_lower (by positivity : 0 ≤ (T:ℝ) / (8*k)) hdiag hcoh u)
  have he := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (T : ℝ))
  field_simp
  linarith only [he]

/-- A direct sample bound for bounded orthogonal sign dictionaries. -/
theorem noisy_recovery_probability [DecidableEq ι] [Fintype Ω] [Nonempty Ω] [Nonempty ι]
    (X : Ω → ι → ℝ) (hu : ∀ a i, X a i * X a i = 1)
    (hz : ∀ i j, i ≠ j → ∑ a, X a i * X a j = 0)
    (hk : 0 < k)
    (hT : 128 * (k : ℝ)^2 * Real.log (20 * (Fintype.card ι : ℝ)^2) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin T → Ω =>
      ¬ StableRecovery (fun t => X (w t)) k (2 / Real.sqrt (1/2)))).card : ℝ) ≤
      (1/10 : ℝ) * Fintype.card (Fin T → Ω) := by
  have hb (a : Ω) (i : ι) : |X a i| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hu a i, sq_nonneg (X a i - 1), sq_nonneg (X a i + 1)]
  have ht := sample_count_pos (ι := ι) hk hT
  refine le_trans ?_ (coherence_probability X hb hz hk hT)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hh
  apply (mem_filter.mp hw).2
  apply stable_of_gain ht (by norm_num)
  refine gain_of_coherence hk ?_ hh
  intro i
  simp [hu]

/-- Specialization to independent samples on the Boolean cube, simultaneously
for all degree-d Fourier coefficient vectors with at most k nonzero terms. -/
theorem noisy_walsh_recovery {n d : ℕ} (hk : 0 < k)
    (hT : 128 * (k : ℝ)^2 * Real.log (20 * (Fintype.card (Terms n d) : ℝ)^2) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin T → Cube n =>
      ¬ StableRecovery (fun t (S : Terms n d) => walsh (w t) S.val) k
        (2 / Real.sqrt (1/2)))).card : ℝ) ≤ (1/10 : ℝ) * Fintype.card (Fin T → Cube n) := by
  exact noisy_recovery_probability (fun x (S : Terms n d) => walsh x S.val)
    (fun x S => walsh_unit x S.val)
    (fun _ _ h => walsh_orthogonal (fun e => h (Subtype.ext e))) hk hT

end LeanOptML.Chapter11
