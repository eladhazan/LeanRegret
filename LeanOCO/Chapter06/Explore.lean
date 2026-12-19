module

public import LeanOCO.Chapter03.OGD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Separate exploration and exploitation

Hazan, *Introduction to Online Convex Optimization*, §6.2, Algorithm 20
and Lemmas 6.1 and 6.2. The loss sequence is fixed in advance. Conditional
expectations are finite sums over the exploration flag and the arm. We use
Euclidean OGD with a fixed horizon-dependent step. This makes the proof
depend only on the second moment of the estimator, with no substitution
of the expected number of exploration rounds for a random horizon.
-/

@[expose] public section

namespace LeanOCO.Chapter06.Explore

open Finset LeanOCO.Chapter02

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {δ η : ℝ} {x : Point n}

/-- Probability vectors in the Euclidean metric used by OGD. -/
def simplex (n : ℕ) : Set (Point n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem simplex_closed : IsClosed (simplex n) := by
  have he : simplex n = (⋂ i, {x : Point n | 0 ≤ x i}) ∩ {x | (∑ i, x i) = 1} := by
    ext x
    simp [simplex]
  have hc (i : Fin n) : Continuous (fun x : Point n => x i) :=
    PiLp.continuous_apply 2 _ i
  rw [he]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (hc i))).inter
    (isClosed_eq (continuous_finsetSum _ (fun i _ => hc i)) continuous_const)

theorem simplex_convex : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hx.2, hy.2, mul_one, hab]

noncomputable def arm (j : Fin n) : Point n := EuclideanSpace.single j 1

theorem arm_mem (j : Fin n) : arm j ∈ simplex n := by
  simp [simplex, arm, PiLp.single_apply]
  intro i
  split <;> norm_num

noncomputable def uniform (n : ℕ) : Point n := WithLp.toLp 2 fun _ => 1 / (n : ℝ)

variable [NeZero n]

theorem uniform_mem : uniform n ∈ simplex n := by
  refine ⟨fun _ => show 0 ≤ 1 / (n : ℝ) by positivity, ?_⟩
  simp [uniform, NeZero.ne n]

theorem uniform_distance (j : Fin n) : ‖uniform n - arm j‖ ^ 2 ≤ 1 := by
  rw [norm_sub_sq_real, real_inner_comm, arm, EuclideanSpace.inner_single_left,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [uniform, PiLp.single_apply]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  field_simp
  linarith

/-- Conditional expectation given the distribution x before seeing the loss.
The flag is true on exploration and false on exploitation. -/
noncomputable def avg (δ : ℝ) (x : Point n) (f : Bool → Fin n → ℝ) : ℝ :=
  δ / n * ∑ i, f true i + (1 - δ) * ∑ i, x i * f false i

theorem avg_const (hx : x ∈ simplex n) (δ r : ℝ) : avg δ x (fun _ _ => r) = r := by
  simp only [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, hx.2]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  field_simp
  ring

omit [NeZero n] in
theorem avg_mono (hx : x ∈ simplex n) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {f g : Bool → Fin n → ℝ} (h : ∀ b i, f b i ≤ g b i) : avg δ x f ≤ avg δ x g := by
  unfold avg
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h true i)) (by positivity))
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (h false i) (hx.1 i))) (sub_nonneg.mpr hδ₁))

omit [NeZero n] in
theorem avg_add (δ : ℝ) (x : Point n) (f g : Bool → Fin n → ℝ) :
    avg δ x (fun b i => f b i + g b i) = avg δ x f + avg δ x g := by
  simp only [avg, mul_add, sum_add_distrib]
  ring

omit [NeZero n] in
theorem avg_mul (δ : ℝ) (x : Point n) (a : ℝ) (f : Bool → Fin n → ℝ) :
    avg δ x (fun b i => a * f b i) = a * avg δ x f := by
  simp only [avg, mul_left_comm (x _ ) a, ← mul_sum]
  ring

/-- The estimate uses only the observed scalar loss. -/
noncomputable def estimate (δ : ℝ) (ℓ : Fin n → ℝ) (b : Bool) (i : Fin n) : Point n :=
  if b then EuclideanSpace.single i ((n : ℝ) / δ * ℓ i) else 0

/-- Unbiasedness tested against an arbitrary vector known before the draw. -/
theorem unbiased (hδ : 0 < δ) (x v : Point n) (ℓ : Fin n → ℝ) :
    avg δ x (fun b i => inner ℝ (estimate δ ℓ b i) v) = ∑ i, ℓ i * v i := by
  simp only [avg, estimate, ↓reduceIte, Bool.false_eq_true, inner_zero_left, mul_zero,
    sum_const_zero, add_zero, EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial, mul_assoc, ← mul_sum]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  field_simp

/-- Lemma 6.2 conditional on the past, before either draw. -/
theorem played_le_estimated (hx : x ∈ simplex n) (hδ : 0 < δ)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
    avg δ x (fun _ i => ℓ i) ≤ avg δ x (fun b i => inner ℝ (estimate δ ℓ b i) x) + δ := by
  rw [unbiased hδ]
  have ha : (∑ i, ℓ i) ≤ (n : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => (hℓ i).2)
  have hb : 0 ≤ ∑ i, x i * ℓ i := sum_nonneg fun i _ => mul_nonneg (hx.1 i) (hℓ i).1
  have hd := mul_le_mul_of_nonneg_left ha (show 0 ≤ δ / n by positivity)
  rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)] at hd
  simp only [avg, mul_comm (ℓ _) (x _)]
  linarith only [hd, mul_nonneg hδ.le hb]

/-- Exploration happens with probability δ, so the second moment only
costs one inverse power of δ. -/
theorem second_moment (hδ : 0 < δ) (x : Point n)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
    avg δ x (fun b i => ‖estimate δ ℓ b i‖ ^ 2) ≤ (n : ℝ) ^ 2 / δ := by
  simp only [avg, estimate, ↓reduceIte, Bool.false_eq_true, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sum_const_zero, add_zero]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  calc
    _ ≤ δ / n * ∑ _ : Fin n, ((n : ℝ) / δ) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro i _
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.single_apply, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sum_ite_eq', mem_univ, ↓reduceIte]
      exact pow_le_pow_left₀ (mul_nonneg (show 0 ≤ (n : ℝ) / δ by positivity) (hℓ i).1)
        (mul_le_of_le_one_right (by positivity) (hℓ i).2) _
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- The state transition on either branch of Algorithm 20. -/
noncomputable def update (δ η : ℝ) (x : Point n) (ℓ : Fin n → ℝ)
    (b : Bool) (i : Fin n) : Point n :=
  if b then
    projection ⟨uniform n, uniform_mem⟩ simplex_closed simplex_convex
      (x - η • estimate δ ℓ b i)
  else x

theorem update_spec (hx : x ∈ simplex n) (δ η : ℝ) (ℓ : Fin n → ℝ)
    (b : Bool) (i : Fin n) :
    IsProjection (simplex n) (x - η • estimate δ ℓ b i) (update δ η x ℓ b i) := by
  cases b
  · simp only [update, estimate, Bool.false_eq_true, ↓reduceIte, smul_zero, sub_zero]
    exact ⟨hx, fun _ _ => by simp⟩
  · exact projection_spec ⟨uniform n, uniform_mem⟩ simplex_closed simplex_convex _

/-- Bellman recursion for the exact expected cumulative loss over T rounds
starting at time s. The next distribution depends on the bandit observation. -/
noncomputable def expectedLoss (δ η : ℝ) (ℓ : ℕ → Fin n → ℝ) : ℕ → ℕ → Point n → ℝ
  | 0, _, _ => 0
  | T + 1, s, x => avg δ x fun b i =>
      ℓ s i + expectedLoss δ η ℓ T (s + 1) (update δ η x (ℓ s) b i)

noncomputable def potential (η : ℝ) (x : Point n) (j : Fin n) :=
  ‖x - arm j‖ ^ 2 / (2 * η)

theorem projected_step (hx : x ∈ simplex n) (δ : ℝ) (hη : 0 < η) (ℓ : Fin n → ℝ)
    (j : Fin n) (b : Bool) (i : Fin n) :
    inner ℝ (estimate δ ℓ b i) (x - arm j) + potential η (update δ η x ℓ b i) j ≤
      potential η x j + η / 2 * ‖estimate δ ℓ b i‖ ^ 2 := by
  have hp := (update_spec hx δ η ℓ b i).norm_sub_le simplex_convex (arm_mem j)
  have h := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [show x - η • estimate δ ℓ b i - arm j = x - arm j - η • estimate δ ℓ b i by abel,
      norm_sub_sq_real (x - arm j) (η • estimate δ ℓ b i), real_inner_smul_right, real_inner_comm (estimate δ ℓ b i),
      norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h
  unfold potential
  field_simp
  linarith only [h]

omit [NeZero n] in
theorem avg_sub (δ : ℝ) (x : Point n) (f g : Bool → Fin n → ℝ) :
    avg δ x (fun b i => f b i - g b i) = avg δ x f - avg δ x g := by
  simp only [avg, mul_sub, sum_sub_distrib]
  ring

/-- Expected cost of one round plus the expected next potential. -/
theorem one_step (hx : x ∈ simplex n) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hη : 0 < η)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) :
    avg δ x (fun b i => ℓ i + potential η (update δ η x ℓ b i) j) ≤
      ℓ j + potential η x j + (δ + η / 2 * ((n : ℝ) ^ 2 / δ)) := by
  have ha := avg_mono hx hδ hδ₁ (projected_step hx δ hη ℓ j)
  have hb := played_le_estimated hx hδ hℓ
  have hc := mul_le_mul_of_nonneg_left (second_moment hδ x hℓ) (show 0 ≤ η / 2 by positivity)
  have hd : avg δ x (fun b i => inner ℝ (estimate δ ℓ b i) (arm j)) = ℓ j := by
    rw [unbiased hδ]
    simp [arm, PiLp.single_apply]
  simp only [avg_add, inner_sub_right, avg_sub, avg_const hx, avg_mul, hd] at ha
  rw [avg_add]
  linarith only [ha, hb, hc]

/-- Accounting over the entire sampling tree, started at any time and
distribution. The comparator is fixed across all trajectories. -/
theorem expected_bound (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hη : 0 < η)
    {ℓ : ℕ → Fin n → ℝ} (T s : ℕ)
    (hℓ : ∀ t < T, ∀ i, ℓ (s + t) i ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ simplex n) (j : Fin n) :
    expectedLoss δ η ℓ T s x ≤ (∑ t ∈ range T, ℓ (s + t) j) + potential η x j +
      T * (δ + η / 2 * ((n : ℝ) ^ 2 / δ)) := by
  induction T generalizing s x with
  | zero =>
    simp only [expectedLoss, range_zero, sum_empty, zero_add, Nat.cast_zero, zero_mul,
      add_zero, potential]
    positivity
  | succ T ih =>
    let C := δ + η / 2 * ((n : ℝ) ^ 2 / δ)
    have hnow : ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1 := hℓ 0 (Nat.succ_pos _)
    have hrest : ∀ t < T, ∀ i, ℓ (s + 1 + t) i ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      rw [Nat.add_assoc, Nat.add_comm 1 t]
      exact hℓ (t + 1) (Nat.succ_lt_succ ht)
    let R := (∑ t ∈ range T, ℓ (s + 1 + t) j) + T * C
    rw [expectedLoss]
    calc
      _ ≤ avg δ x (fun b i => (ℓ s i + potential η (update δ η x (ℓ s) b i) j) + R) := by
        apply avg_mono hx hδ hδ₁
        intro b i
        have h := ih (s + 1) hrest (update_spec hx δ η (ℓ s) b i).mem
        dsimp only [R, C]
        linarith only [h]
      _ ≤ (ℓ s j + potential η x j + C) + R := by
        rw [avg_add, avg_const hx]
        exact add_le_add_left (one_step hx hδ hδ₁ hη hnow j) _
      _ = _ := by
        simp only [R, C, sum_range_succ', Nat.add_zero, Nat.cast_succ, Nat.add_assoc,
          Nat.add_comm 1]
        ring

theorem expected_le_horizon (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (η : ℝ)
    {ℓ : ℕ → Fin n → ℝ} (T s : ℕ)
    (hℓ : ∀ t < T, ∀ i, ℓ (s + t) i ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ simplex n) : expectedLoss δ η ℓ T s x ≤ T := by
  induction T generalizing s x with
  | zero => simp [expectedLoss]
  | succ T ih =>
    rw [expectedLoss, ← avg_const hx δ (↑(T + 1) : ℝ)]
    apply avg_mono hx hδ hδ₁
    intro b i
    have hrest : ∀ t < T, ∀ i, ℓ (s + 1 + t) i ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      rw [Nat.add_assoc, Nat.add_comm 1 t]
      exact hℓ (t + 1) (Nat.succ_lt_succ ht)
    rw [Nat.cast_succ, add_comm (T : ℝ)]
    exact add_le_add (hℓ 0 (Nat.succ_pos _) i).2
      (ih (s + 1) hrest (update_spec hx δ η (ℓ s) b i).mem)

/-- The expected regret against an individual arm, with a uniform initial
distribution. This also covers short horizons for any valid exploration rate. -/
theorem regret_le (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hη : 0 < η)
    {ℓ : ℕ → Fin n → ℝ} {T : ℕ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin n) : expectedLoss δ η ℓ T 0 (uniform n) - (∑ t ∈ range T, ℓ t j) ≤
      min (T : ℝ) (1 / (2 * η) + T * (δ + η / 2 * ((n : ℝ) ^ 2 / δ))) := by
  have hstart : ∀ t < T, ∀ i, ℓ (0 + t) i ∈ Set.Icc (0 : ℝ) 1 := by simpa
  refine le_min ?_ ?_
  · exact (sub_le_self _ (sum_nonneg fun t ht => (hℓ t (mem_range.mp ht) j).1)).trans
      (expected_le_horizon hδ hδ₁ η T 0 hstart uniform_mem)
  · have h := expected_bound hδ hδ₁ hη T 0 hstart uniform_mem j
    have hd := div_le_div_of_nonneg_right (uniform_distance j) (show 0 ≤ 2 * η by positivity)
    simp only [Nat.zero_add, potential] at h
    linarith only [h, hd]

/-- Scale used for both parameters, equal to n^(2/3) T^(2/3). -/
noncomputable def scale (n T : ℕ) : ℝ := ((n : ℝ) * T) ^ (2 / 3 : ℝ)

/-- The clipping to one ensures a valid probability when T is small. -/
noncomputable def explorationRate (n T : ℕ) : ℝ := min 1 (scale n T / T)

theorem scale_pos {T : ℕ} (hT : 0 < T) : 0 < scale n T := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold scale
  positivity

theorem explorationRate_mem {T : ℕ} (hT : 0 < T) :
    explorationRate n T ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨lt_min zero_lt_one (div_pos (scale_pos hT) (by positivity)), min_le_left _ _⟩

omit [NeZero n] in
theorem scale_cube (n T : ℕ) : scale n T ^ 3 = (n : ℝ) ^ 2 * T ^ 2 := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  ring

private theorem tuned_cost {T : ℕ} (hT : 0 < T) (h : scale n T ≤ T) :
    1 / (2 * (1 / scale n T)) + T * (explorationRate n T +
      (1 / scale n T) / 2 * ((n : ℝ) ^ 2 / explorationRate n T)) = 2 * scale n T := by
  have hs : 0 < scale n T := scale_pos hT
  rw [explorationRate, min_eq_right ((div_le_one (by positivity)).mpr h)]
  field_simp
  linarith only [scale_cube n T]

/-- Lemma 6.1 for Algorithm 20, including the case T < n². Use the fixed
OGD step 1/(nT)^(2/3) and explore with probability min(1,(n²/T)^(1/3)).
For T = 0, neither parameter is used. -/
theorem regret_le_best {ℓ : ℕ → Fin n → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    expectedLoss (explorationRate n T) (1 / scale n T) ℓ T 0 (uniform n) -
      univ.inf' univ_nonempty (fun j => ∑ t ∈ range T, ℓ t j) ≤
        min (T : ℝ) (2 * ((n : ℝ) * T) ^ (2 / 3 : ℝ)) := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => ∑ t ∈ range T, ℓ t j)
  rw [hj]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [expectedLoss, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hs : 0 < scale n T := scale_pos hT
  have hd : explorationRate n T ∈ Set.Ioc (0 : ℝ) 1 := explorationRate_mem hT
  have hr := regret_le hd.1 hd.2 (one_div_pos.mpr hs) hℓ j
  rcases le_total (scale n T) (T : ℝ) with h | h
  · rw [tuned_cost hT h] at hr
    exact hr
  · have h' : (T : ℝ) ≤ 2 * scale n T := by linarith
    exact (hr.trans (min_le_left _ _)).trans (le_min le_rfl h')

end LeanOCO.Chapter06.Explore
