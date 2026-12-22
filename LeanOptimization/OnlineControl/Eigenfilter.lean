module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LeanOptimization.OnlineControl.Policies

/-!
# Pointwise control of a Hilbert eigenfilter

Lemma 11.4. The proof uses the triangle under the graph of the squared
polynomial. Its base fits on at least one side of the evaluation point,
including at the endpoints of the unit interval.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.Spectral
open Finset intervalIntegral
noncomputable section
variable {T : ℕ}

private theorem peak (f : ℝ → ℝ) (hf : Continuous f) (nn : ∀ s, 0 ≤ f s)
    {x L : ℝ} (hL : 0 < L) (hx : x ∈ Set.Icc (0 : ℝ) 1) (small : 2 * f x ≤ L)
    (lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, f x - f t ≤ L * |x - t|) :
    (f x)^2 ≤ 2 * L * ∫ t in (0 : ℝ)..1, f t := by
  let u := f x / L
  have hu : 0 ≤ u := div_nonneg (nn x) hL.le
  have hu' : u ≤ 1/2 := by unfold u; rw [div_le_iff₀ hL]; linarith
  have he : L * u = f x := mul_div_cancel₀ _ hL.ne'
  have sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (p q : ℝ) (eq : ∀ t ∈ Set.Icc a b, p - q*t = f x - L * |x - t|)
      (area : 2 * L * ((b-a)*p - q * ((b^2-a^2)/2)) = (f x)^2) :
      (f x)^2 ≤ 2 * L * ∫ t in (0 : ℝ)..1, f t := by
    have lo : (∫ t in a..b, p - q*t) ≤ ∫ t in a..b, f t := by
      refine integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hf.intervalIntegrable _ _) ?_
      intro t ht
      rw [eq t ht]
      linarith only [lip t ⟨ha.trans ht.1,ht.2.trans hb⟩]
    have high : (∫ t in a..b, f t) ≤ ∫ t in (0 : ℝ)..1, f t :=
      integral_mono_interval ha hab hb (Filter.Eventually.of_forall nn) (hf.intervalIntegrable _ _)
    rw [integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const, smul_eq_mul,
      integral_const_mul, integral_id] at lo
    exact area.symm.le.trans (mul_le_mul_of_nonneg_left (lo.trans high) (by positivity))
  rcases le_total x (1/2) with h | h
  · refine sub x (x+u) hx.1 (by linarith) (by linarith) (f x + L*x) L ?_ ?_
    · intro t ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
      ring
    · rw [← he]; ring
  · refine sub (x-u) x (by linarith) (by linarith) hx.2 (f x - L*x) (-L) ?_ ?_
    · intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
    · rw [← he]; ring

def coeff (φ : Fin T → ℝ) (x : ℝ) : ℝ := ∑ i, φ i * x ^ i.val

private theorem coeff_bound (φ : Fin T → ℝ) (hn : ∑ i, φ i ^ 2 = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    coeff φ x ^ 2 ≤ T := by
  refine (sum_mul_sq_le_sq_mul_sq univ φ (fun i => x ^ i.val)).trans ?_
  rw [hn, one_mul]
  exact (sum_le_card_nsmul _ _ (1 : ℝ) (fun i _ =>
    pow_le_one₀ (pow_nonneg hx.1 _) (pow_le_one₀ hx.1 hx.2))).trans (by simp)

private theorem variation (φ : Fin T → ℝ) (hn : ∑ i, φ i ^ 2 = 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    coeff φ x ^ 2 - coeff φ y ^ 2 ≤ (2 * (T : ℝ)^2) * |x-y| := by
  have hs : (coeff φ x - coeff φ y)^2 ≤ T * (|x-y| * T)^2 := by
    unfold coeff
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (sum_mul_sq_le_sq_mul_sq univ φ (fun i => x ^ i.val - y ^ i.val)).trans ?_
    rw [hn, one_mul]
    refine (sum_le_card_nsmul _ _ ((|x-y| * T)^2) ?_).trans (by simp [nsmul_eq_mul])
    intro i _
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_pow_sub_pow_le x y i.val).trans ?_
    have hm : max |x| |y| ≤ 1 := by rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]; exact max_le hx.2 hy.2
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (abs_nonneg _))
  have hp : (coeff φ x + coeff φ y)^2 ≤ 4 * T := by
    nlinarith only [sq_nonneg (coeff φ x - coeff φ y), coeff_bound φ hn hx, coeff_bound φ hn hy]
  have b := mul_le_mul hs hp (sq_nonneg _) (by positivity)
  have d : (coeff φ x ^ 2 - coeff φ y ^ 2)^2 ≤ ((2 * (T : ℝ)^2) * |x-y|)^2 := by
    rw [sq_sub_sq, mul_pow]
    rw [mul_comm ( (coeff φ x + coeff φ y)^2 )]
    refine b.trans ?_
    apply le_of_eq
    ring
  exact le_of_sq_le_sq d (by positivity)

/-- The mean square is a Hilbert quadratic form, by entrywise integration. -/
theorem coeff_energy (φ : Fin T → ℝ) {σ : ℝ}
    (eig : ∀ i : Fin T, ∑ j : Fin T, (1 / ((i.val : ℝ) + j.val + 1)) * φ j = σ * φ i)
    (hn : ∑ i, φ i ^ 2 = 1) :
    (∫ t in (0 : ℝ)..1, coeff φ t ^ 2) = σ := by
  have h (x : ℝ) : coeff φ x ^ 2 = ∑ i, ∑ j, (φ i * φ j) * x ^ (i.val + j.val) := by
    unfold coeff
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp_rw [h]
  rw [integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  calc
    _ = ∑ i, σ * (φ i) ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
      rw [sq, ← mul_assoc, ← eig i, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow, Nat.cast_add]
      ring
    _ = _ := by rw [← mul_sum, hn, mul_one]

/-- The fourth-power form of Lemma 11.4, valid even for T = 1. -/
theorem eigenfilter_bound (hT : 0 < T) (φ : Fin T → ℝ) {σ x : ℝ}
    (eig : ∀ i : Fin T, ∑ j : Fin T, (1 / ((i.val : ℝ) + j.val + 1)) * φ j = σ * φ i)
    (hn : ∑ i, φ i ^ 2 = 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |coeff φ x|^4 ≤ 4 * (T : ℝ)^2 * σ := by
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have c : Continuous (fun s => coeff φ s ^ 2) := by unfold coeff; fun_prop
  have small : 2 * coeff φ x ^ 2 ≤ 2 * (T : ℝ)^2 := by
    nlinarith only [coeff_bound φ hn hx, h1]
  have b := peak _ c (fun _ => sq_nonneg _) (by positivity) hx small (fun _ hy => variation φ hn hx hy)
  simp only [coeff_energy φ eig hn] at b
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_abs]
  convert b using 1
  ring

end
end LeanOptimization.OnlineControl.Spectral
