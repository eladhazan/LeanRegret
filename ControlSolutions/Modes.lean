module

public import LeanControl.SpectralPrediction

/-! Exercises 11.1 and 11.2. One basis for all modes. -/
@[expose] public section

namespace ControlSolutions.Modes
open LeanOptimization.OnlineControl.Spectral Finset Real
open scoped RealInnerProductSpace
noncomputable section
variable {T h : ℕ} {ε : ℝ}
abbrev Hist (T : ℕ) := EuclideanSpace ℝ (Fin T)

def Ordered (b : OrthonormalBasis (Fin T) ℝ (Hist T)) : Prop :=
  ∀ i : Fin T, (H T).toEuclideanLin (b i) = (H T).toEuclideanLin.singularValues i.val • b i

/-- Keep all T filters if the numerical bound is larger than T. -/
def Enough (T h : ℕ) (ε : ℝ) : Prop :=
  T ≤ h ∨ 24 * (log (T / ε)) ^ 2 ≤ (h:ℝ)

def alternate (u : Hist T) : Hist T := WithLp.toLp _ (fun j => (-1 : ℝ)^j.val * u j)

private theorem flip_inner (u v : Hist T) : ⟪alternate u, v⟫ = ⟪u, alternate v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, alternate]
  apply sum_congr rfl
  intro i _
  ring

private theorem flip_pole (a : ℝ) : alternate (impulse T a) = impulse T (-a) := by
  ext j
  exact (neg_pow a j.val).symm

/-- 11.1. Choose the original bank for nonnegative poles and its alternating
copy for negative poles. Coefficients are fixed across all input histories. -/
theorem signed (hT : 1 < T) (he : 0 < ε) (he' : ε ≤ 1) (hh : Enough T h ε) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (Hist T), Ordered b ∧
      ∀ a β : ℝ, |a| ≤ 1 → |β| ≤ 1 → ∃ M : Fin T → ℝ, ∀ u : Hist T,
      (∀ j, |u j| ≤ 1) →
      |β * ⟪u, impulse T a⟫ - ∑ i : Fin T with i.val < h,
        M i * ⟪u, if a < 0 then alternate (b i) else b i⟫| ≤ ε := by
  obtain ⟨b, hb, hp⟩ := theorem_11_3 hT le_rfl he he'
  refine ⟨b, hb, ?_⟩
  intro a β ha hβ
  obtain ⟨M,hM⟩ := hp |a| ⟨abs_nonneg _,ha⟩ β hβ
  obtain ⟨N,hN⟩ := exists_nat_ge (24 * (log (1 * (T:ℝ) / ε)) ^ 2)
  obtain ⟨k,hk,eq⟩ : ∃ k : ℕ, 24 * (log (1 * (T:ℝ) / ε)) ^ 2 ≤ (k:ℝ) ∧
      (univ.filter fun i : Fin T => i.val < k) = (univ.filter fun i : Fin T => i.val < h) := by
    rcases hh with hall|hh
    · refine ⟨max N T, hN.trans (by exact_mod_cast le_max_left N T), ?_⟩
      ext i; simp only [mem_filter, mem_univ, true_and]; omega
    · exact ⟨h, by simpa using hh, rfl⟩
  refine ⟨M, fun u hu => ?_⟩
  by_cases neg : a < 0
  · have h := hM k hk (alternate u) (fun j => by
      simpa [alternate, abs_mul, abs_pow] using hu j)
    rw [abs_of_neg neg, eq, flip_inner, flip_pole, neg_neg] at h
    simpa only [ite_eq_left neg, flip_inner] using h
  · have h := hM k hk u hu
    simpa only [ite_eq_right neg, abs_of_nonneg (le_of_not_gt neg), eq] using h

/-- The scalar estimate has enough slack to spend ε/T at every lag. -/
private theorem per_lag (hT : 1 < T) (he : 0 < ε) (he' : ε ≤ 1)
    (hh : 24 * (log (T / ε)) ^ 2 ≤ (h:ℝ)) :
    16 * (T:ℝ) * log T * exp (-((h:ℝ)/(4 * log T))) ≤ ε / T := by
  let x : ℝ := T / ε
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have tp : 0 < (T:ℝ) := by linarith
  have xt : (T:ℝ) ≤ x := (le_div_iff₀ he).2 (mul_le_of_le_one_right tp.le he')
  have xp := tp.trans_le xt
  have lt : 0 < log T := log_pos (by linarith)
  have lx := log_le_log tp xt
  have step : (6:ℝ) * log x ≤ h / (4 * log T) := by
    rw [le_div_iff₀ (by positivity)]
    change 24 * (log x)^2 ≤ _ at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left lx (lt.le.trans lx)]
  have hexp := exp_le_exp.mpr step
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log xp] at hexp
  have budget : 16 * log T ≤ x^4 := by
    have l2 : 4 * log T ≤ (T:ℝ)^2 := by
      nlinarith only [log_le_sub_one_of_pos tp, sq_nonneg ((T:ℝ)-2)]
    calc
      _ ≤ 4 * (T:ℝ)^2 := by linarith
      _ ≤ x^2 * x^2 := by
        have xx : 4 ≤ x^2 := by nlinarith only [ht,xt]
        exact mul_le_mul xx (pow_le_pow_left₀ tp.le xt _) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) tp, mul_comm ε,
    ← div_le_iff₀ he]
  calc
    _ = 16 * log T * T * x := by unfold x; ring
    _ ≤ x^4 * x * x := by gcongr
    _ = x^6 := by ring
    _ ≤ _ := hexp

/-- A single ordered Hilbert basis gives a pointwise approximation of
the impulse response for every pole in the closed interval. -/
theorem impulses (hT : 1 < T) (he : 0 < ε) (he' : ε ≤ 1) (hh : Enough T h ε) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (Hist T), Ordered b ∧
      ∀ a ∈ Set.Icc (0:ℝ) 1, ∃ m : Fin T → ℝ, ∀ j : Fin T,
      |a^j.val - ∑ i : Fin T with i.val < h, m i * b i j| ≤ ε / T := by
  obtain ⟨b,hb,hp⟩ := spectral_predictor hT
  refine ⟨b,hb,fun a ha => ?_⟩
  rcases hh with all|cut
  · refine ⟨fun i => ⟪b i, impulse T a⟫, fun j => ?_⟩
    have eq := b.sum_inner_mul_inner (EuclideanSpace.single j 1) (impulse T a)
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at eq
    rw [filter_true_of_mem (fun i _ => i.isLt.trans_le all)]
    simp_rw [mul_comm _ (b _ j)]
    rw [eq]
    simp [impulse]; positivity
  · obtain ⟨m,hm⟩ := hp a ha 1
    refine ⟨m, fun j => ?_⟩
    have h0 : ∀ k, |(EuclideanSpace.single j (1:ℝ)) k| ≤ 1 := by
      intro k; simp [EuclideanSpace.single, PiLp.single_apply]; split <;> simp
    have e := hm h _ h0
    simpa [EuclideanSpace.inner_single_left, impulse] using
      e.trans (by simpa using per_lag hT he he' cut : _ ≤ ε / T)

variable {X U Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ}

private def multiplier (b : OrthonormalBasis (Fin d) ℝ X) (m : Fin d → ℝ) :
    X →ₗ[ℝ] X where
  toFun x := b.repr.symm (WithLp.toLp _ fun i => m i * b.repr x i)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    simp [mul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext i
    simp [mul_left_comm]

private theorem coordinate (b : OrthonormalBasis (Fin d) ℝ X) (m : Fin d → ℝ)
    (x : X) (i : Fin d) :
    b.repr (multiplier b m x) i = m i * b.repr x i := by
  change b.repr (b.repr.symm _) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem op_bound (b : OrthonormalBasis (Fin d) ℝ X) (v x : X)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ i, |b.repr v i| ≤ a * |b.repr x i|) :
    ‖v‖ ≤ a * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← b.repr.norm_map v, ← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, mul_sum]
  exact sum_le_sum fun i _ => by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2

/-- 11.2. For every symmetric transition with spectrum in [0,1], use h
linear maps on h filtered histories. Neither the basis nor the filter
count depends on the state dimension. Input histories include zero padding. -/
theorem symmetric [FiniteDimensional ℝ X] (hT : 1 < T) (he : 0 < ε) (he' : ε ≤ 1)
    (hh : Enough T h ε) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (Hist T), Ordered b ∧
      ∀ (A : X →ₗ[ℝ] X) (B : U →L[ℝ] X) (C : X →L[ℝ] Y),
      A.IsSymmetric → (∀ a : ℝ, Module.End.HasEigenvalue A a → a ∈ Set.Icc 0 1) →
      ‖B‖ * ‖C‖ ≤ 1 →
      ∃ M : Fin T → U →ₗ[ℝ] Y, ∀ u : Fin T → U, (∀ j, ‖u j‖ ≤ 1) →
      ‖(∑ j, C ((A^j.val) (B (u j)))) -
        ∑ i : Fin T with i.val < h, M i (∑ j, b i j • u j)‖ ≤ ε := by
  obtain ⟨b, hb, approx⟩ := impulses hT he he' hh
  refine ⟨b,hb,?_⟩
  intro A B C hA spec gain
  let d := Module.finrank ℝ X
  have hd : Module.finrank ℝ X = d := rfl
  let V := hA.eigenvectorBasis hd
  let a := hA.eigenvalues hd
  have range_a (k : Fin d) : a k ∈ Set.Icc (0:ℝ) 1 :=
    spec _ (by simpa [a] using hA.hasEigenvalue_eigenvalues hd k)
  choose m hm using fun k => approx (a k) (range_a k)
  let D (i : Fin T) := multiplier V (fun k => m k i)
  let M (i : Fin T) := C.toLinearMap.comp ((D i).comp B.toLinearMap)
  refine ⟨M, fun u hu => ?_⟩
  have ap (n : ℕ) (x : X) (k : Fin d) :
      V.repr ((A^n) x) k = a k ^ n * V.repr x k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc, ← ih]
      simpa [V, a] using hA.eigenvectorBasis_apply_self_apply hd ((A^n) x) k
  let S := univ.filter (fun i : Fin T => i.val < h)
  have per (j : Fin T) :
      ‖C ((A^j.val) (B (u j))) - ∑ i ∈ S, b i j • M i (u j)‖ ≤ ε / T := by
    let x := B (u j)
    let v := (A^j.val) x - ∑ i ∈ S, b i j • D i x
    have err (k : Fin d) : |V.repr v k| ≤ ε / T * |V.repr x k| := by
      have id : V.repr v k = (a k ^ j.val - ∑ i ∈ S, m k i * b i j) * V.repr x k := by
        simp only [v, map_sub, map_sum, map_smul, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum,
          Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ap, D, coordinate, sub_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun i _ => by ring
      rw [id, abs_mul]
      exact mul_le_mul_of_nonneg_right (hm k j) (abs_nonneg _)
    have eq : C v = C ((A^j.val) (B (u j))) - ∑ i ∈ S, b i j • M i (u j) := by
      simp only [v, map_sub, map_sum, map_smul]
      rfl
    rw [← eq]
    have hx : ‖x‖ ≤ ‖B‖ := (B.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg B) (hu j))
    calc
      _ ≤ ‖C‖ * ‖v‖ := C.le_opNorm v
      _ ≤ ‖C‖ * (ε / T * ‖B‖) := mul_le_mul_of_nonneg_left
        ((op_bound V v x (by positivity) err).trans
          (mul_le_mul_of_nonneg_left hx (by positivity))) (norm_nonneg C)
      _ = (‖B‖ * ‖C‖) * (ε / T) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) gain
  simp only [map_sum, map_smul]
  rw [sum_comm (s := S), ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => per j)).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (by positivity)]))

end
end ControlSolutions.Modes
