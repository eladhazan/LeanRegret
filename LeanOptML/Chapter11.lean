module

public import LeanOptML.Fourier
public import LeanOptML.Coherence
public import LeanOptML.Harmonica

/-!
# Chapter 11. Hyperparameter optimization

The good designs work for every sparse objective, every positive tolerance
and all choices of LASSO solutions, largest coefficients and minimizers.
In particular the data may be reused at different accuracies.
-/

@[expose] public section

namespace LeanOptML.Chapter11

open Finset
open scoped Classical

variable {n d k T : ℕ}

noncomputable def features (x : Cube n) (S : Terms n d) : ℝ := walsh x S.val

/-- All outcomes of the algorithm for the same design are covered.
The labels in the fit are the values of f at the sample points. -/
def Successful (d k : ℕ) (w : Fin T → Cube n) : Prop :=
  ∀ (a : Terms n d → ℝ) (J : Finset (Terms n d)),
    (∀ i, i ∉ J → a i = 0) → J.card ≤ k →
    ∀ (ε : ℝ), 0 < ε →
    ∀ z K x,
      IsLasso (fun t => features (w t)) a z (T * ε / (16 * k)) →
      TopK z k K →
      (∀ y : Cube n, predict (features x) (truncate K z) ≤ predict (features y) (truncate K z)) →
      ∀ y : Cube n, predict (features x) a ≤ predict (features y) a + ε

/-- Theorem 11.6. At most one tenth of the uniformly sampled tables
fail. The exact degree and sparsity restrictions are built into Successful.
There is no accuracy parameter in the required number of samples. -/
theorem harmonica_probability (hk : 0 < k)
    (hT : 128 * (k : ℝ)^2 * Real.log (20 * (Fintype.card (Terms n d) : ℝ)^2) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin T → Cube n => ¬ Successful d k w)).card : ℝ) ≤
      (1/10 : ℝ) * Fintype.card (Fin T → Cube n) := by
  have hb (x : Cube n) (S : Terms n d) : |features x S| ≤ 1 := walsh_abs _ _
  have hz (S R : Terms n d) (h : S ≠ R) :
      ∑ x, features x S * features x R = 0 :=
    walsh_orthogonal (fun e => h (Subtype.ext e))
  refine le_trans ?_ (coherence_probability features hb hz hk hT)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hcoh
  apply (mem_filter.mp hw).2
  intro a J hs hJ ε he z K x hfit htop hmin y
  have hdiag (S : Terms n d) : ∑ t, features (w t) S * features (w t) S = (T : ℝ) := by
    simp [features, walsh_unit]
  exact harmonica (sample_count_pos (ι := Terms n d) hk hT) hk he hdiag hcoh hs hJ
    hfit htop hb hmin y

end LeanOptML.Chapter11
