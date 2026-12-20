module

public import LeanOptimization.OnlineControl.Spectral
public import LeanOptimization.OnlineControl.Eigenfilter
public import LeanOptimization.OnlineControl.SquareLoss
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Approximation by scalar spectral predictors

Theorem 11.3 of Hazan and Singh, *Introduction to Online Control*.
We make the gain dependence and the numerical factor in the geometric
tail explicit. The eigenbasis is fixed once for each horizon.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Spectral

open Finset Matrix Real Module
open scoped RealInnerProductSpace
noncomputable section
variable {T : ℕ}

private abbrev Space (T : ℕ) := EuclideanSpace ℝ (Fin T)


/-- Geometric tail estimate. The factor p comes from exp(1/p) ≥ 1+1/p. -/
private theorem geometric (T h : ℕ) {p : ℝ} (hp : 0 < p) :
    (∑ i : Fin T, if h ≤ i.val then exp (-(((i.val:ℝ)+1)/p)) else 0) ≤
      p * exp (-((h:ℝ)/p)) := by
  let g (i : ℕ) := p * exp (-((max h i : ℕ) / p))
  calc
    _ ≤ ∑ i : Fin T, (g i.val - g (i.val+1)) := by
      apply sum_le_sum
      intro i _
      split_ifs with hi
      · simp only [g, max_eq_right hi, max_eq_right (Nat.le_succ_of_le hi), Nat.cast_succ]
        have hh : exp (-((i.val:ℝ)/p)) =
            exp (1/p) * exp (-(((i.val:ℝ)+1)/p)) := by
          rw [← exp_add]
          congr 1
          ring
        rw [hh]
        have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/p)) hp.le
        have hf : 1 + p ≤ p * exp (1/p) := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne'] at he
          exact he
        linarith only [mul_le_mul_of_nonneg_right hf
          (exp_pos (-(((i.val:ℝ)+1)/p))).le]
      · simp only [g, max_eq_left (by omega : i.val ≤ h), max_eq_left (by omega : i.val+1 ≤ h),
          sub_self, le_refl]
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => g i - g (i+1)), sum_range_sub']
      have h0 : 0 < g T := by unfold g; positivity
      simpa [g] using (sub_le_self (g 0) h0.le)

/-- The coefficient bound of Lemma 11.4 combined with Hilbert decay.
No asymptotic notation is needed. -/
theorem coefficient_decay (hT : 1 < T) (i : Fin T) {c : ℝ}
    (hc : c ^ 4 ≤ 4 * (T:ℝ)^2 * (H T).toEuclideanLin.singularValues i.val) :
    |c| ≤ 4 * √T * exp (-(((i.val:ℝ)+1)/(4 * log T))) := by
  have hi := hilbert_decay hT (Nat.succ_pos i.val)
  rw [Nat.succ_sub_one, Nat.cast_succ] at hi
  have he : exp (-(((i.val:ℝ)+1)/(4 * log T))) ^ 4 =
      exp (-(((i.val:ℝ)+1) / log T)) := by
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ c ^ 4), mul_pow, he, mul_pow,
    show (√(T:ℝ)) ^ 4 = (T:ℝ)^2 by rw [show 4 = 2 * 2 by rfl, pow_mul,
      sq_sqrt (by positivity)]]
  refine hc.trans ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * (T:ℝ)^2)).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg (T:ℝ))
    (exp_pos (-(((i.val:ℝ)+1) / log T))).le]


theorem coeff_fourth (hT : 1 < T) {σ α : ℝ} (y : EuclideanSpace ℝ (Fin T)) (hy : ‖y‖ = 1)
    (hy' : (H T).toEuclideanLin y = σ • y) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    |coeff y.ofLp α| ^ 4 ≤ 4 * (T:ℝ)^2 * σ := by
  apply eigenfilter_bound (by omega) _ _ _ ha
  · intro i
    exact congrArg (fun w : Space T => w i) hy'
  · have hn : ∑ i, y i ^ 2 = ‖y‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    rw [hn, hy, one_pow]

private theorem adj (T : ℕ) :
    LinearMap.adjoint (H T).toEuclideanLin = (H T).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext i j
  simp [H, add_comm]

/-- The right singular vectors of H give an orthonormal eigenbasis.
A negative eigenvalue would contradict the integral bound of Lemma 11.4. -/
theorem hilbert_eigenbasis (hT : 1 < T) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)),
      ∀ i : Fin T, (H T).toEuclideanLin (b i) =
        (H T).toEuclideanLin.singularValues i.val • b i := by
  let A := (H T).toEuclideanLin
  let S := A.isSymmetric_adjoint_comp_self
  have ht : finrank ℝ (Space T) = T := by simp [Space]
  let b := S.eigenvectorBasis ht
  refine ⟨b, ?_⟩
  intro i
  let σ := A.singularValues i.val
  have hσ : 0 ≤ σ := A.singularValues_nonneg _
  have hsq : (LinearMap.adjoint A ∘ₗ A) (b i) = σ ^ 2 • b i := by
    simp [σ, A.sq_singularValues_fin ht, b]
  rw [LinearMap.comp_apply] at hsq
  rcases hσ.eq_or_lt with h | h
  · have hnorm : ‖A (b i)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, hsq, ← h]
      simp
    change A (b i) = σ • b i
    rw [← h, zero_smul]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · have ha : LinearMap.adjoint A = A := adj T
    rw [ha] at hsq
    let y := A (b i) - σ • b i
    change A (b i) = σ • b i
    by_contra hne
    have hy : y ≠ 0 := sub_ne_zero.mpr hne
    have he : A y = (-σ) • y := by
      unfold y
      rw [map_sub, map_smul, hsq, sq, mul_smul, neg_smul, smul_sub, neg_sub]
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀
        (norm_ne_zero_iff.mpr hy)]
    have hh := coeff_fourth hT _ hu (σ := -σ)
      (by change A _ = _; rw [map_smul, he, smul_comm]) (Set.left_mem_Icc.mpr zero_le_one)
    have hneg : 4 * (T:ℝ)^2 * (-σ) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact (not_le_of_gt hneg) (le_trans (by positivity) hh)

/-- The impulse response vector with entries 1, α, ..., α^(T-1). -/
def impulse (T : ℕ) (α : ℝ) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp _ (fun i : Fin T => α ^ i.val)

private theorem impulse_inner (x : Space T) (α : ℝ) :
    ⟪x, impulse T α⟫ = coeff x.ofLp α := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, coeff, impulse]

private theorem history_norm (u : Space T) (hu : ∀ j, |u j| ≤ 1) :
    ‖u‖ ≤ √T := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin T, (1:ℝ)^2 := by
      apply sum_le_sum
      intro j _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu j) _
    _ = _ := by simp

/-- A basis independent of α and β approximates every scalar impulse response.
One choice of coefficients works for every truncation order and every padded history. -/
theorem spectral_predictor (hT : 1 < T) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)),
      (∀ i : Fin T, (H T).toEuclideanLin (b i) =
        (H T).toEuclideanLin.singularValues i.val • b i) ∧
      ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ β : ℝ, ∃ M : Fin T → ℝ, ∀ (h : ℕ)
        (u : EuclideanSpace ℝ (Fin T)), (∀ j, |u j| ≤ 1) →
      |β * ⟪u, impulse T α⟫ - ∑ i : Fin T with i.val < h, M i * ⟪u, b i⟫| ≤
        16 * |β| * T * log T * exp (-((h:ℝ)/(4 * log T))) := by
  obtain ⟨b, hb⟩ := hilbert_eigenbasis hT
  refine ⟨b, hb, ?_⟩
  intro α hα β
  let M (i : Fin T) := β * ⟪b i, impulse T α⟫
  refine ⟨M, ?_⟩
  intro h u hu
  let F (i : Fin T) := M i * ⟪u, b i⟫
  have hfull : β * ⟪u, impulse T α⟫ = ∑ i, F i := by
    rw [← b.sum_inner_mul_inner, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold F M
    ring
  have hcut : β * ⟪u, impulse T α⟫ - ∑ i : Fin T with i.val < h, F i =
      ∑ i : Fin T, if h ≤ i.val then F i else 0 := by
    rw [hfull, ← sum_filter, sub_eq_iff_eq_add, add_comm]
    exact (by simpa using (sum_filter_add_sum_filter_not univ
      (fun i : Fin T => i.val < h) F).symm)
  have hbound (i : Fin T) :
      |F i| ≤ 4 * |β| * T * exp (-(((i.val:ℝ)+1)/(4 * log T))) := by
    have hc := coeff_fourth hT _ (b.norm_eq_one i) (hb i) hα
    have hm := coefficient_decay hT i hc
    rw [abs_abs] at hm
    have hu' : |⟪u, b i⟫| ≤ √T := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.norm_eq_one, mul_one]
      exact history_norm u hu
    unfold F M
    rw [abs_mul, abs_mul, impulse_inner]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) hu'
      (abs_nonneg _) (by positivity)).trans_eq ?_
    linear_combination (4 * |β| * exp (-(((i.val:ℝ)+1)/(4 * log T)))) *
      (sq_sqrt (by positivity : 0 ≤ (T:ℝ)))
  rw [hcut]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hlog : 0 < log T := log_pos (by exact_mod_cast hT)
  calc
    _ ≤ 4 * |β| * T *
        ∑ i : Fin T, if h ≤ i.val then exp (-(((i.val:ℝ)+1)/(4 * log T))) else 0 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      split_ifs
      · exact hbound i
      · simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (geometric T h
        (by positivity : 0 < 4 * log T)) (by positivity : 0 ≤ 4 * |β| * T)).trans_eq ?_
      ring

private theorem order_bound {B ε β : ℝ} {h : ℕ} (hT : 1 < T) (hB : 1 ≤ B)
    (hβ : |β| ≤ B) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hh : 24 * (log (B * T / ε)) ^ 2 ≤ (h:ℝ)) :
    16 * |β| * T * log T * exp (-((h:ℝ)/(4 * log T))) ≤ ε := by
  let x := B * T / ε
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hlog : 0 < log T := log_pos (by exact_mod_cast hT)
  have hxt : (T:ℝ) ≤ x := by
    unfold x
    rw [le_div_iff₀ hε]
    calc
      _ ≤ (T:ℝ) := mul_le_of_le_one_right (by positivity) hε'
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hB
  have hlx := log_le_log (by positivity) hxt
  have hx : 0 < x := by linarith
  have hstep : (6:ℝ) * log x ≤ h / (4 * log T) := by
    rw [le_div_iff₀ (by positivity)]
    change 24 * (log x)^2 ≤ _ at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hlx (hlog.le.trans hlx)]
  have hexp : x^6 ≤ exp (h / (4 * log T)) := by
    have hh' := exp_le_exp.mpr hstep
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hx] at hh'
    exact hh'
  have h16 : 16 ≤ x^4 := by
    exact (show (16:ℝ) ≤ 2^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (ht.trans hxt) _)
  have hsmall : log T ≤ x := by linarith only [hxt, log_le_sub_one_of_pos (by positivity : 0 < (T:ℝ))]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm ε, ← div_le_iff₀ hε]
  calc
    _ ≤ 16 * (B * T / ε) * log T := by
      calc
        _ ≤ 16 * B * T * log T / ε := by gcongr
        _ = _ := by ring
    _ ≤ x^4 * x * x := by
      change 16 * x * log T ≤ _
      gcongr
    _ = x^6 := by ring
    _ ≤ _ := hexp

/-- Theorem 11.3 for scalar impulse responses. For gain at most one this gives
the order 24 log²(T/ε). The error is uniform in the input history. -/
theorem theorem_11_3 (hT : 1 < T) {B ε : ℝ} (hB : 1 ≤ B)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)),
      (∀ i : Fin T, (H T).toEuclideanLin (b i) =
        (H T).toEuclideanLin.singularValues i.val • b i) ∧
      ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ β : ℝ, |β| ≤ B → ∃ M : Fin T → ℝ, ∀ h : ℕ,
        24 * (log (B * T / ε)) ^ 2 ≤ (h:ℝ) →
        ∀ u : EuclideanSpace ℝ (Fin T), (∀ j, |u j| ≤ 1) →
      |β * ⟪u, impulse T α⟫ - ∑ i : Fin T with i.val < h, M i * ⟪u, b i⟫| ≤ ε := by
  obtain ⟨b, hb, hp⟩ := spectral_predictor hT
  refine ⟨b, hb, ?_⟩
  intro α hα β hβ
  obtain ⟨M, hM⟩ := hp α hα β
  refine ⟨M, ?_⟩
  intro h hh u hu
  exact (hM h u hu).trans (order_bound hT hB hβ hε hε' hh)

private theorem separates (x : Space T) (hx : x ≠ 0) :
    ∃ α ∈ Set.Ioo (0:ℝ) 1, ⟪x, impulse T α⟫ ≠ 0 := by
  by_contra! h
  let p := ∑ i : Fin T, Polynomial.C (x i) * Polynomial.X ^ i.val
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)).mono ?_
    intro t ht
    change Polynomial.eval t p = 0
    simpa [p, Polynomial.eval_finsetSum, impulse_inner, coeff] using h t ht
  apply hx
  ext i
  have hi := congrArg (fun q : Polynomial ℝ => q.coeff i.val) hz
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hi

/-- With no bound on the gain, any fixed h linear filters can fail even at the
last time step. The final zero is the required padding for a length T horizon.
The error in this step alone exceeds the entire allowed Tε budget. -/
theorem unbounded_gain {h : ℕ} (hdim : h+1 < T) (ε : ℝ) (hε : 0 < ε)
    (b : Fin h → EuclideanSpace ℝ (Fin T)) :
    ∃ (u : EuclideanSpace ℝ (Fin T)) (α β : ℝ), (∀ j, |u j| ≤ 1) ∧
      u ⟨T-1, by omega⟩ = 0 ∧ α ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ M : Fin h → ℝ,
        T * ε < |β * ⟪u, impulse T α⟫ - ∑ i, M i * ⟪u, b i⟫| := by
  let j : Fin T := ⟨T-1, by omega⟩
  let P : Space T →ₗ[ℝ] (Fin h → ℝ) := LinearMap.pi fun i => innerₗ (Space T) (b i)
  let Q : Space T →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : (P.prod Q).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_prod, Space] using hdim
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let u := ‖x‖⁻¹ • x
  have hn : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hpu : (P u, Q u) = (0, 0) := by
    change P.prod Q u = 0
    rw [show u = ‖x‖⁻¹ • x by rfl, map_smul, LinearMap.mem_ker.mp hx, smul_zero]
  have hinner (i : Fin h) : ⟪u, b i⟫ = 0 := by
    rw [real_inner_comm]
    exact congrFun (congrArg Prod.fst hpu) i
  obtain ⟨α, hα, hc⟩ := separates u hu
  refine ⟨u, α, ((T:ℝ)*ε + 1) / ⟪u, impulse T α⟫, ?_, congrArg Prod.snd hpu, hα, ?_⟩
  · intro i
    rw [← Real.norm_eq_abs, ← hn]
    exact PiLp.norm_apply_le u i
  · intro M
    simp only [hinner, mul_zero, sum_const_zero, sub_zero, div_mul_cancel₀ _ hc,
      abs_of_pos (by positivity : 0 < (T:ℝ)*ε+1)]
    linarith

/-- The padded input used in the online spectral filtering algorithm. -/
def padded (T : ℕ) (s : ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp _ (SquareLoss.history T s t)

/-- Theorem 11.3 in the summed prediction metric of Chapter 9. -/
theorem summed_approximation (hT : 1 < T) {B ε : ℝ} (hB : 1 ≤ B)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)),
      (∀ i : Fin T, (H T).toEuclideanLin (b i) =
        (H T).toEuclideanLin.singularValues i.val • b i) ∧
      ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ β : ℝ, |β| ≤ B → ∃ M : Fin T → ℝ, ∀ h : ℕ,
        24 * (log (B * T / ε)) ^ 2 ≤ (h:ℝ) →
        ∀ s : ℕ → ℝ, (∀ t < T, |s t| ≤ 1) →
      ∑ t ∈ range T, |β * ⟪padded T s t, impulse T α⟫ -
        ∑ i : Fin T with i.val < h, M i * ⟪padded T s t, b i⟫| ≤ T * ε := by
  obtain ⟨b, hb, hp⟩ := theorem_11_3 hT hB hε hε'
  refine ⟨b, hb, ?_⟩
  intro α hα β hβ
  obtain ⟨M, hM⟩ := hp α hα β hβ
  refine ⟨M, ?_⟩
  intro h hh s hs
  refine (sum_le_card_nsmul _ _ ε ?_).trans_eq (by simp [nsmul_eq_mul])
  intro t ht
  apply hM h hh
  intro i
  change |SquareLoss.history T s t i| ≤ 1
  unfold SquareLoss.history
  split
  · exact hs _ (by have := mem_range.mp ht; omega)
  · simp

/-- Failure of the unrestricted version of 11.3 in the same summed metric.
The input sequence is chosen before the predictor coefficients. -/
theorem unbounded_gain_sequence {h : ℕ} (hdim : h+1 < T) (ε : ℝ) (hε : 0 < ε)
    (b : Fin h → EuclideanSpace ℝ (Fin T)) :
    ∃ (s : ℕ → ℝ) (α β : ℝ), (∀ t < T, |s t| ≤ 1) ∧ α ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ M : Fin h → ℝ,
        T * ε < ∑ t ∈ range T, |β * ⟪padded T s t, impulse T α⟫ -
          ∑ i, M i * ⟪padded T s t, b i⟫| := by
  obtain ⟨u, α, β, hu, hz, hα, herr⟩ := unbounded_gain hdim ε hε b
  let s (t : ℕ) := u ⟨T-2-t, by omega⟩
  have he : padded T s (T-1) = u := by
    ext i
    change SquareLoss.history T s (T-1) i = u i
    unfold SquareLoss.history
    split
    · unfold s
      have hi : (⟨T-2-(T-1-1-i.val), by omega⟩ : Fin T) = i := by
        apply Fin.ext
        simp only
        omega
      rw [hi]
    · have hi : i = ⟨T-1, by omega⟩ := by ext; simp only; omega
      rw [hi, hz]
  refine ⟨s, α, β, fun _ _ => hu _, hα, ?_⟩
  intro M
  refine lt_of_lt_of_le ?_ (single_le_sum (fun t _ => abs_nonneg _)
    (mem_range.mpr (by omega : T-1 < T)))
  rw [he]
  exact herr M

end
end LeanOptimization.OnlineControl.Spectral

