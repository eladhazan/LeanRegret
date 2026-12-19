module

public import LeanOCO.Chapter05.Entropy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Signed losses in the exponential update

The constant in equation (8.1) comes from an upper bound of one on
the second derivative of the logarithm of the normalizing factor.
This yields a sharper rate than using the estimate in Chapter 5 directly.
-/

@[expose] public section

namespace LeanOCO.Chapter08

open Finset LeanOCO.Chapter05

private theorem from_derivative {f : ℝ → ℝ} (hd : ∀ t : ℝ, 0 ≤ t →
    ∃ a : ℝ, HasDerivAt f a t ∧ a ≤ 0) {s : ℝ} (hs : 0 ≤ s) : f s ≤ f 0 := by
  have hm : AntitoneOn f (Set.Icc 0 s) := antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
    (fun t ht => (hd t ht.1).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht).1).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨_, h, h'⟩ := hd t (interior_subset ht).1
      rwa [h.deriv])
  exact hm (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs

variable {ι : Type*} [Fintype ι]

/-- Hoeffding's log moment bound for an arbitrary distribution on [-1,1]. -/
theorem log_mgf_le {p a : ι → ℝ} (hp : InSimplex p) (ha : ∀ i, |a i| ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) :
    Real.log (∑ i, p i * Real.exp (s * a i)) ≤ s * (∑ i, p i * a i) + s^2 / 2 := by
  let w := fun (t : ℝ) (i : ι) => p i * Real.exp (t * a i)
  let Z := fun t => ∑ i, w t i
  let M := fun t => ∑ i, w t i * a i
  let Q := fun t => ∑ i, w t i * a i * a i
  have hw (t : ℝ) (i : ι) : 0 ≤ w t i := mul_nonneg (hp.1 _) (Real.exp_pos _).le
  have hz (t : ℝ) : 0 < Z t := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra! h
      have hh := sum_nonpos (s := univ) (fun i _ => h i)
      rw [hp.2] at hh
      exact one_pos.not_ge hh
    exact sum_pos' (fun j _ => hw t j) ⟨i, mem_univ i, mul_pos hi (Real.exp_pos _)⟩
  have dw (t : ℝ) (i : ι) : HasDerivAt (fun z => w z i) (w t i * a i) t := by
    simpa only [w, one_mul, mul_assoc] using
      (((hasDerivAt_id' t).mul_const (a i)).exp.const_mul (p i))
  have dz (t : ℝ) : HasDerivAt Z (M t) t :=
    HasDerivAt.fun_sum fun i _ => dw t i
  have dm (t : ℝ) : HasDerivAt M (Q t) t :=
    HasDerivAt.fun_sum fun i _ => (dw t i).mul_const (a i)
  have hq (t : ℝ) : Q t ≤ Z t := by
    apply sum_le_sum
    intro i _
    rw [mul_assoc, ← sq, ← sq_abs]
    refine mul_le_of_le_one_right (hw t i) ?_
    simpa using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have h0 : Z 0 = 1 := by simp [Z, w, hp.2]
  have h1 (t : ℝ) (ht : 0 ≤ t) : M t / Z t ≤ M 0 + t := by
    suffices M t / Z t - t ≤ M 0 / Z 0 - 0 by rw [h0, div_one] at this; linarith
    refine from_derivative (f := fun z => M z / Z z - z) (fun z _ => ?_) ht
    refine ⟨_, ((dm z).div (dz z) (hz z).ne').sub (hasDerivAt_id' z), ?_⟩
    rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos (hz z))]
    nlinarith only [mul_le_mul_of_nonneg_right (hq z) (hz z).le, sq_nonneg (M z)]
  have h2 := from_derivative (f := fun z => Real.log (Z z) - z * M 0 - z^2/2)
    (fun z h => by
      refine ⟨_, (((dz z).log (hz z).ne').sub ((hasDerivAt_id' z).mul_const (M 0))).sub
        (((hasDerivAt_id' z).pow 2).div_const 2), ?_⟩
      norm_num
      linarith only [h1 z h]) hs
  rw [h0, Real.log_one, show M 0 = ∑ i, p i * a i by simp [M, w]] at h2
  change Real.log (Z s) ≤ _
  linarith only [h2]

variable [Nonempty ι]

/-- One step compared with a pure row using its normalized log weight. -/
theorem log_update {x g : ι → ℝ} (hx : InSimplex x) (hpos : ∀ i, 0 < x i)
    (hg : ∀ i, |g i| ≤ 1) {η : ℝ} (hη : 0 ≤ η) (i : ι) :
    η * ((∑ k, x k * g k) - g i) ≤
      Real.log (expUpdate η x g i) - Real.log (x i) + η^2 / 2 := by
  have h := log_mgf_le hx (a := fun k => -g k) (fun k => by simpa using hg k) hη
  simp only [mul_neg, sum_neg_distrib] at h
  simp only [← neg_mul] at h
  have hu := multUpdate_pos η g hpos
  rw [expUpdate, Chapter05.normalize, Real.log_div (hu i).ne' (weight_sum_pos hu).ne',
    multUpdate, Real.log_mul (hpos i).ne' (Real.exp_pos _).ne', Real.log_exp]
  change Real.log (∑ k, multUpdate η x g k) ≤ _ at h
  linarith only [h]

/-- Equation (8.1), before optimizing the learning rate. -/
theorem eg_signed {x g : ℕ → ι → ℝ} {η : ℝ} {T : ℕ}
    (hη : 0 ≤ η) (h0 : ∀ i, x 0 i = 1 / Fintype.card ι)
    (hu : ∀ t < T, x (t+1) = expUpdate η (x t) (g t))
    (hg : ∀ t < T, ∀ i, |g t i| ≤ 1) (i : ι) :
    η * (∑ t ∈ range T, ((∑ k, x t k * g t k) - g t i)) ≤
      Real.log (Fintype.card ι) + T * η^2 / 2 := by
  have hmem (t : ℕ) (ht : t ≤ T) : InSimplex (x t) ∧ ∀ k, 0 < x t k := by
    induction t with
    | zero =>
      have h : x 0 = Chapter05.normalize (fun _ => 1) := by
        rw [normalize_const one_pos]
        exact funext h0
      rw [h]
      exact ⟨normalize_mem (fun _ => one_pos), normalize_pos (fun _ => one_pos)⟩
    | succ t ih =>
      rw [hu t ht]
      have hp := multUpdate_pos η (g t) (ih (Nat.le_of_succ_le ht)).2
      exact ⟨normalize_mem hp, normalize_pos hp⟩
  let L := fun t => Real.log (x t i)
  have h : η * (∑ t ∈ range T, ((∑ k, x t k * g t k) - g t i)) ≤
      ∑ t ∈ range T, (L (t+1) - L t + η^2 / 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    have hh := mem_range.mp ht
    obtain ⟨hm,hp⟩ := hmem t hh.le
    unfold L
    rw [hu t hh]
    exact log_update hm hp (hg t hh) hη i
  have hstart : L 0 = -Real.log (Fintype.card ι) := by unfold L; rw [h0, one_div, Real.log_inv]
  have hend : L T ≤ 0 := by
    obtain ⟨hm,hp⟩ := hmem T le_rfl
    exact Real.log_nonpos (hp i).le
      ((single_le_sum (fun k _ => hm.1 k) (mem_univ i)).trans_eq hm.2)
  rw [sum_add_distrib, sum_range_sub, hstart, sum_const, card_range, nsmul_eq_mul] at h
  linarith only [h,hend]

end LeanOCO.Chapter08
