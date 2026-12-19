module

public import LeanOptML.Epoch
public import LeanOptimization.VarianceReduction.Estimator
public import LeanOptML.Azuma
public import LeanOptML.Length
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Chapter 7. Variance reduction

We equip the tables of component indices with the uniform distribution.
Counting bad tables checks the probability statement, including the
dependence of every center on all earlier samples. Indices start at zero.
-/

@[expose] public section

namespace LeanOptML.Chapter07

open Finset LeanOCO.Chapter02 LeanOCO.Chapter03
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {f : E → ℝ} {grad P : E → E} {c u : E}
    {m T N : ℕ} {g : Fin m → E → E} {α L D p δ H ε : ℝ}

/-- The sum form of the empirical gradient identity avoids division. -/
def IsMean (K : Set E) (g : Fin m → E → E) (grad : E → E) : Prop :=
  ∀ x ∈ K, ∑ i, g i x = m • grad x

theorem centered (hg : IsMean K g grad) (hc : c ∈ K) {x : E} (hx : x ∈ K) (u : E) :
    ∑ j, noise g grad c u x j = 0 := by
  have h : LeanOptimization.VarianceReduction.IsMean K g grad := by
    intro y hy
    rw [Fintype.card_fin]
    exact hg y hy
  exact h.centered hc hx u

variable [NeZero m]

def draws (w : Fin T → Fin m) (t : ℕ) : Fin m :=
  if h : t < T then w ⟨t,h⟩ else 0

/-- Only indices strictly before t can affect the decision at t. -/
theorem adapted (g : Fin m → E → E) (grad : E → E) (c : E) (α : ℝ) (P : E → E)
    {w v : Fin T → Fin m} {t : ℕ} (ht : t ≤ T)
    (hw : ∀ j : Fin T, j.val < t → w j = v j) :
    runEpoch g grad c α P (draws w) t = runEpoch g grad c α P (draws v) t := by
  unfold runEpoch
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (by omega) (fun j hj => hw j (by omega))
    have hj : draws w t = draws v t := by
      have h : t < T := by omega
      simp only [draws, dite_eq_left h]
      exact hw ⟨t,h⟩ (Nat.lt_succ_self _)
    simp only [ogd, he, hj]

noncomputable def nextCenter (g : Fin m → E → E) (grad : E → E) (c : E)
    (α : ℝ) (P : E → E) (w : Fin T → Fin m) : E :=
  sgdAverage T (runEpoch g grad c α P (draws w))

/-- Lemma 7.3. Fix a feasible anchor with the current gap certificate.
Among all m^T new sample sequences, at most a fraction p fails. -/
theorem epoch_contraction (h : EpochModel K f g grad u α L) (hg : IsMean K g grad)
    (hD : 0 < D) (hc : c ∈ K) (hgap : f c - f u ≤ α * D^2 / 2)
    (hP : ∀ y, IsProjection (epochSet K c D) y (P y))
    (hp : 0 < p) (hp1 : p < 1)
    (ht : 2048 * (L / α)^2 * Real.log (2 * (L / α) / p) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin T → Fin m =>
      ¬ f (nextCenter g grad c α P w) - f u ≤ α * D^2 / 4)).card : ℝ) ≤
      p * Fintype.card (Fin T → Fin m) := by
  have ha := h.pos
  have hl := ha.trans_le h.le
  have hT := (length_conditions ((one_le_div ha).mpr h.le) hp hp1 ht).1
  let z := fun (t : ℕ) (w : Fin T → Fin m) =>
    noise g grad c u (runEpoch g grad c α P (draws w) t)
  have hz (t : ℕ) (w : Fin T → Fin m) :=
    runEpoch_mem hD.le hc hP g grad α (draws w) t
  refine azuma z (B := 4 * L * D^2) hT (by positivity) hp hp1 ?_ ?_ ?_ _ ?_
  · intro t hlt w v hw
    exact congrArg (fun x => noise g grad c u x) (adapted g grad c α P hlt.le hw)
  · intro t _ w
    exact centered hg hc (hz t w).1 u
  · intro t _ w j
    exact h.noise_bound hD.le hc hgap (hz t w) j
  · intro w hw
    have he : (∑ t : Fin T, z t.val w (w t)) = ∑ t ∈ range T, z t w (draws w t) := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => z t w (draws w t))]
      exact sum_congr rfl fun t _ => by simp [draws, t.isLt]
    rw [he]
    change ¬ f (sgdAverage T (runEpoch g grad c α P (draws w))) - f u ≤ α * D^2 / 4 at hw
    unfold z
    linarith only [not_le.mp hw, runEpoch_pathwise h hD.le hc hgap hT hP (draws w),
      error_budget ha h.le hp hp1 ht D]

/-- The initial radius and its successive divisions by √2. -/
noncomputable def radius (α H : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (2 * H / α)
  | k+1 => radius α H k / Real.sqrt 2

theorem radius_pos (ha : 0 < α) (hh : 0 < H) (k : ℕ) : 0 < radius α H k := by
  induction k with
  | zero => rw [radius]; positivity
  | succ k ih => rw [radius]; positivity

theorem radius_budget (ha : 0 < α) (hh : 0 < H) (k : ℕ) :
    α * radius α H k ^ 2 / 2 = H / 2^k := by
  induction k with
  | zero =>
    rw [radius, Real.sq_sqrt (by positivity)]
    field_simp
  | succ k ih =>
    rw [radius, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), pow_succ]
    calc
      _ = (α * radius α H k ^ 2 / 2) / 2 := by ring
      _ = _ := by rw [ih]; ring

/-- Algorithm 11. The projection takes the current anchor and radius.
The finite table contains one independent row per epoch. -/
noncomputable def epochGD (g : Fin m → E → E) (grad : E → E) (c : E)
    (α H : ℝ) (proj : E → ℝ → E → E) (w : Fin N → Fin T → Fin m) : ℕ → E
  | 0 => c
  | k+1 =>
    let a := epochGD g grad c α H proj w k
    if hk : k < N then nextCenter g grad a α (proj a (radius α H k)) (w ⟨k,hk⟩) else a

variable {proj : E → ℝ → E → E}

theorem anchors_adapted {w v : Fin N → Fin T → Fin m} {k : ℕ}
    (hk : k ≤ N) (hw : ∀ j : Fin N, j.val < k → w j = v j) :
    epochGD g grad c α H proj w k = epochGD g grad c α H proj v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : k < N := by omega
    have he := ih h.le fun j hj => hw j (by omega)
    simp only [epochGD, dite_eq_left h, he, hw ⟨k,h⟩ (Nat.lt_succ_self k)]

theorem anchors_mem (hK : Convex ℝ K) (hc : c ∈ K) (ha : 0 < α) (hh : 0 < H)
    (hproj : ∀ a ∈ K, ∀ D > 0, ∀ y, IsProjection (epochSet K a D) y (proj a D y))
    (hT : 0 < T) (g : Fin m → E → E) (grad : E → E)
    (w : Fin N → Fin T → Fin m) (k : ℕ) : epochGD g grad c α H proj w k ∈ K := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [epochGD]
    split
    · apply sgdAverage_mem hK hT
      intro t _
      have hd := radius_pos ha hh k
      exact (runEpoch_mem hd.le ih (hproj _ ih _ hd) g grad α _ t).1
    · exact ih

/-- Theorem 7.2. The bad fraction is bounded for the actual returned
center, not just for a typical epoch. The hypotheses on N and T allow
any rounding up of the two logarithmic iteration counts in the text. -/
theorem epochGD_rate (h : EpochModel K f g grad u α L) (hg : IsMean K g grad)
    (hc : c ∈ K) (hstart : f c - f u ≤ H) (hh : 0 < H)
    (hproj : ∀ a ∈ K, ∀ D > 0, ∀ y, IsProjection (epochSet K a D) y (proj a D y))
    (hδ : 0 < δ) (hδ1 : δ < 1) (hn : 0 < N) (hn' : H / 2^N ≤ ε)
    (ht : 2048 * (L / α)^2 * Real.log (2 * (L / α) / (δ / N)) ≤ (T : ℝ)) :
    ((univ.filter (fun w : Fin N → Fin T → Fin m =>
      ε < f (epochGD g grad c α H proj w N) - f u)).card : ℝ) ≤
      δ * Fintype.card (Fin N → Fin T → Fin m) := by
  have hn0 : 0 < (N : ℝ) := by positivity
  have hp : 0 < δ / N := by positivity
  have hp1 : δ / N < 1 := by
    rw [div_lt_iff₀ hn0, one_mul]
    exact hδ1.trans_le (by exact_mod_cast (show 1 ≤ N from hn))
  have hT := (length_conditions ((one_le_div h.pos).mpr h.le) hp hp1 ht).1
  let a := fun k (w : Fin N → Fin T → Fin m) => epochGD g grad c α H proj w k
  let good := fun k w => f (a k w) - f u ≤ α * radius α H k ^ 2 / 2
  have hi (w) : good 0 w := by
    unfold good a
    rw [radius_budget h.pos hh, pow_zero, div_one, epochGD]
    exact hstart
  have had : ∀ t < N, ∀ w v : Fin N → Fin T → Fin m,
      (∀ j : Fin N, j.val < t → w j = v j) → good t w → good t v := by
    intro t ht w v hv hw
    unfold good a at hw ⊢
    rw [← anchors_adapted ht.le hv]
    exact hw
  have hs (t : Fin N) (w : Fin N → Fin T → Fin m) (hw : good t.val w) :
      ((univ.filter (fun i : Fin T → Fin m =>
        ¬ good (t.val+1) (Function.update w t i))).card : ℝ) ≤
        δ / N * Fintype.card (Fin T → Fin m) := by
    have hd := radius_pos h.pos hh t.val
    have hac : a t.val w ∈ K := anchors_mem h.convex.1 hc h.pos hh hproj hT g grad w t.val
    have hc' := epoch_contraction h hg hd hac hw (hproj _ hac _ hd) hp hp1 ht
    refine le_trans (le_of_eq ?_) hc'
    congr 2
    apply filter_congr
    intro i _
    have prev : a t.val (Function.update w t i) = a t.val w := by
      apply anchors_adapted t.isLt.le
      intro j hj
      exact Function.update_of_ne (show j ≠ t by
        intro e
        subst j
        exact (lt_irrefl _ hj)) _ _
    have nxt : a (t.val+1) (Function.update w t i) =
        nextCenter g grad (a t.val w) α (proj (a t.val w) (radius α H t.val)) i := by
      unfold a at prev ⊢
      rw [epochGD]
      simp only [dite_eq_left t.isLt, prev, Fin.eta, Function.update_self]
    have he : α * radius α H (t.val+1) ^ 2 / 2 = α * radius α H t.val ^ 2 / 4 := by
      rw [radius, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    unfold good
    rw [nxt, he]
  have hb := epoch_union good hp.le hi had hs
  rw [mul_div_cancel₀ _ hn0.ne'] at hb
  refine le_trans ?_ hb
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hi'
  unfold good a at hi'
  rw [radius_budget h.pos hh] at hi'
  exact (not_lt.mpr (hi'.trans hn')) (mem_filter.mp hw).2

end LeanOptML.Chapter07
