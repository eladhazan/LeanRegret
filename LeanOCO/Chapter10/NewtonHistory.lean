module

public import LeanOCO.Chapter04.NewtonBound
public import LeanOCO.Chapter10.History

/-!
# Restarting Online Newton Step in Theorems 10.5 and 10.7

A restart can have a prefix of just one round. We use the leverage
estimate of Chapter 4 on that prefix and use the global horizon only
in the last logarithmic bound.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Matrix Finset Real LeanOCO.Chapter04

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {K : Set (ι → ℝ)} {α G D : ℝ} {T m : ℕ} {f : ℕ → (ι → ℝ) → ℝ}

theorem ons_prefix {A : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ}
    (hT : 2 < T) (hm : m ≤ T) (hK : Convex ℝ K)
    (ha : 0 < α) (hG : 0 < G) (hD : 0 < D)
    (hd : ∀ a ∈ K, ∀ b ∈ K, (a - b) ⬝ᵥ (a - b) ≤ D^2)
    (run : IsONSRun K (onsGamma α G D) (onsEpsilon α G D) m x g A)
    (hg : ∀ t < m, g t ⬝ᵥ g t ≤ G^2)
    (hf : ∀ t < m, ExpConcaveOn K α (f t))
    (hsub : ∀ t < m, ∀ z ∈ K, f t (x t) + g t ⬝ᵥ (z - x t) ≤ f t z)
    {u : ι → ℝ} (hu : u ∈ K) :
    ∑ t ∈ range m, (f t (x t) - f t u) ≤
      3 * (1/α + G*D) * (Fintype.card ι : ℝ) * log T := by
  have hp := onsGamma_pos ha hG hD
  have he := onsEpsilon_pos ha hG hD
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT.le
  have hmt : (m : ℝ) ≤ T := by exact_mod_cast hm
  have hlog : 1 ≤ 2 * log (T : ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h, log_le_log (by norm_num) ht]
  have hs : (2 * onsGamma α G D * (G * D))^2 ≤ 1^2 :=
    pow_le_pow_left₀ (by positivity) (onsGamma_scale α hG hD) 2
  have harg : 1 + m * G^2 / onsEpsilon α G D ≤ T := by
    rw [onsEpsilon, div_div_eq_mul_div, div_one]
    linarith only [ht, hmt, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]
  have hl := ons_leverage_sum he run.initial run.update hg
  have hb : 1 + (∑ t ∈ range m, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t)) ≤
      3 * (Fintype.card ι : ℝ) * log T := by
    linarith only [hl, one_le_mul_of_one_le_of_one_le hn hlog,
      mul_le_mul_of_nonneg_left (log_le_log (by positivity) harg)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have hlog' : 0 ≤ log (T : ℝ) := by linarith only [hlog]
  refine (run.regret_le_leverage_of_subgradient hK ha hG hD hd hg hf hsub hu).trans ?_
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (2 * onsGamma α G D))).trans ?_
  refine (mul_le_mul_of_nonneg_right (onsGamma_inv ha hG hD) (by positivity)).trans_eq ?_
  ring

private theorem offset_sum (b : ℕ → ℝ) (r m : ℕ) :
    ∑ t ∈ Ico r (r+m), b t = ∑ j ∈ range m, b (r+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega : r ≤ r+m), ih, sum_range_succ]

/-- Both history algorithms use the same family of ONS restarts.
The local time of the copy starting at r is zero on round r. -/
theorem ons_histories {a : ℕ → ℕ → ι → ℝ}
    (hT : 2 < T) (hK : Convex ℝ K) (ha : 0 < α) (hG : 0 < G) (hD : 0 < D)
    (hd : ∀ b ∈ K, ∀ c ∈ K, (b - c) ⬝ᵥ (b - c) ≤ D^2)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (runs : ∀ r s : ℕ, 1 ≤ r → r ≤ s → s ≤ T →
      ∃ (g : ℕ → ι → ℝ) (A : ℕ → Matrix ι ι ℝ),
        IsONSRun K (onsGamma α G D) (onsEpsilon α G D) (s+1-r)
          (fun j => a (r+j) r) g A ∧
        (∀ j < s+1-r, g j ⬝ᵥ g j ≤ G^2) ∧
        ∀ j < s+1-r, ∀ z ∈ K,
          f (r+j) (a (r+j) r) + g j ⬝ᵥ (z - a (r+j) r) ≤ f (r+j) z) :
    let B := 3 * (1/α + G*D) * (Fintype.card ι : ℝ) * log T
    AdaptiveLE K f (historyPlay (fun t => Icc 1 t) α f a) T (B + log T / α) ∧
    AdaptiveLE K f (historyPlay alive α f a) T ((log T / log 2) * (B + log T / α)) := by
  let B := 3 * (1/α + G*D) * (Fintype.card ι : ℝ) * log T
  have hb : RestartBound K f a T B := by
    intro r s hr hrs hs u hu
    obtain ⟨g,A,h,hg,hsub⟩ := runs r s hr hrs hs
    have hp := ons_prefix (f := fun j => f (r+j)) hT (by omega : s+1-r ≤ T) hK ha hG hD
      hd h hg (fun j _ => hf (r+j) (by omega) (by omega)) hsub hu
    have he := offset_sum (fun t => f t (a t r) - f t u) r (s+1-r)
    rw [Nat.add_sub_of_le (by omega : r ≤ s+1)] at he
    exact he.le.trans hp
  have hm (t : ℕ) (_ : 1 ≤ t) (ht : t ≤ T) (i : ℕ) (hi : i ∈ Icc 1 t) :
      a t i ∈ K := by
    obtain ⟨g,A,h,_,_⟩ := runs i t (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 ht
    have hh := h.mem (t-i) (by omega)
    simpa only [Nat.add_sub_of_le (mem_Icc.mp hi).2] using hh
  have hl := log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by omega))
  have hB : 0 ≤ B := by unfold B; positivity
  exact ⟨flh_regret ha hf hm hb, flh2_regret_log hT ha hB hf
    (fun t h ht i hi => hm t h ht i (alive_schedule.dates t hi)) hb⟩

end LeanOCO.Chapter10
