module

public import LeanOCO.Chapter10.Mixture

/-!
# Fixed Share and Simple-FLH

Algorithms 30 and 32. The coordinate floor holds for the mixed weights p.
Posterior weights can be arbitrarily small when an expert incurs a large loss.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset Real LeanOCO.Chapter04

variable {ι E : Type*} {S : Finset ι} {α δ : ℝ} {q : ι → ℝ} {T r s t : ℕ}

noncomputable def share (S : Finset ι) (δ : ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  (1-δ) * q i + δ / S.card

theorem share_floor (hq : Weights S q) (hδ' : δ ≤ 1) {i : ι} (hi : i ∈ S) :
    δ / S.card ≤ share S δ q i :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hδ') (hq.pos i hi).le)

theorem share_weights (hq : Weights S q) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Weights S (share S δ q) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hq.nonempty
  refine ⟨fun i hi => lt_of_lt_of_le (by positivity) (share_floor hq hδ' hi), ?_⟩
  unfold share
  rw [sum_add_distrib, ← mul_sum, hq.mass, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
  ring

/-- Raw weights just before the mixing step of round t. Round 1
uses a uniform vector, unchanged by mixing. Round 0 is unused. -/
noncomputable def fixedRaw (S : Finset ι) (δ α : ℝ) (l : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1 / S.card
  | 1 => fun _ => 1 / S.card
  | t+2 => posterior S α (share S δ (fixedRaw S δ α l (t+1))) (l (t+1))

noncomputable def fixed (S : Finset ι) (δ α : ℝ) (l : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  share S δ (fixedRaw S δ α l t)

theorem fixed_init (S : Finset ι) (δ α : ℝ) (l : ℕ → ι → ℝ) (i : ι) :
    fixed S δ α l 1 i = 1 / S.card := by
  rw [fixed, share, fixedRaw]
  ring

theorem fixed_succ (S : Finset ι) (δ α : ℝ) (l : ℕ → ι → ℝ) (ht : 1 ≤ t) :
    fixedRaw S δ α l (t+1) = posterior S α (fixed S δ α l t) (l t) := by
  cases t with
  | zero => omega
  | succ t => rw [fixedRaw]; rfl

theorem fixedRaw_weights (hne : S.Nonempty) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (α : ℝ) (l : ℕ → ι → ℝ) (t : ℕ) : Weights S (fixedRaw S δ α l t) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  have hu : Weights S (fun _ => 1 / S.card) :=
    ⟨fun _ _ => by positivity, by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']⟩
  induction t with
  | zero => exact hu
  | succ t ih =>
    cases t with
    | zero => exact hu
    | succ t =>
      rw [fixedRaw]
      exact (share_weights ih hδ hδ').posterior _ _

theorem fixed_weights (hne : S.Nonempty) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (α : ℝ) (l : ℕ → ι → ℝ) (t : ℕ) : Weights S (fixed S δ α l t) :=
  share_weights (fixedRaw_weights hne hδ hδ' α l t) hδ hδ'

private theorem share_log (hq : Weights S q) (hδ : 0 < δ) (hδ' : δ < 1)
    {i : ι} (hi : i ∈ S) :
    log (1-δ) + log (q i) ≤ log (share S δ q i) := by
  rw [← log_mul (sub_pos.mpr hδ').ne' (hq.pos i hi).ne']
  exact log_le_log (mul_pos (sub_pos.mpr hδ') (hq.pos i hi)) (le_add_of_nonneg_right
    (div_nonneg hδ.le (Nat.cast_nonneg _)))

private theorem mixing_cost (hδ : 0 < δ) (hδ' : δ ≤ 1/2) : -log (1-δ) ≤ 2*δ := by
  have h : 0 < 1 - δ := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hl
  refine hl.trans ?_
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h]
  nlinarith

variable [AddCommGroup E] [Module ℝ E] {K : Set E} {f : ℕ → E → ℝ} {a : ℕ → ι → E}

/-- Algorithm 30's actual mixture of the supplied predictions. -/
noncomputable def fixedPlay (S : Finset ι) (δ α : ℝ) (f : ℕ → E → ℝ)
    (a : ℕ → ι → E) (t : ℕ) : E :=
  mix S (fixed S δ α (fun t i => f t (a t i)) t) (a t)

theorem fixedPlay_mem (hne : S.Nonempty) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : Convex ℝ K)
    (ha : ∀ i ∈ S, a t i ∈ K) : fixedPlay S δ α f a t ∈ K :=
  (fixed_weights hne hδ hδ' α (fun t i => f t (a t i)) t).mix_mem hK ha

/-- Lemma 10.4 with the two successive raw weights. -/
theorem fixed_step (hδ : 0 < δ) (hδ' : δ < 1) (ht : 1 ≤ t)
    (hf : ExpConcaveOn K α (f t)) (ha : ∀ i ∈ S, a t i ∈ K) {i : ι} (hi : i ∈ S) :
    α * (f t (fixedPlay S δ α f a t) - f t (a t i)) ≤
      log (fixedRaw S δ α (fun t i => f t (a t i)) (t+1) i) -
      log (fixedRaw S δ α (fun t i => f t (a t i)) t i) - log (1-δ) := by
  let l := fun t i => f t (a t i)
  have hq := fixedRaw_weights ⟨i,hi⟩ hδ hδ'.le α l t
  have hl := (share_weights hq hδ hδ'.le).loss_step hf ha hi
  rw [fixed_succ _ _ _ _ ht]
  unfold fixedPlay fixed
  unfold l at hl
  exact hl.trans (by have h := share_log hq hδ hδ' hi; unfold l at h; linarith only [h])

theorem fixed_interval (hα : 0 < α) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (hf : ∀ t ∈ Ico r (s+1), ExpConcaveOn K α (f t))
    (ha : ∀ t ∈ Ico r (s+1), ∀ i ∈ S, a t i ∈ K) {i : ι} (hi : i ∈ S) :
    ∑ t ∈ Ico r (s+1), (f t (fixedPlay S δ α f a t) - f t (a t i)) ≤
      (log (S.card / δ) + 2 * δ * (s+1-r : ℕ)) / α := by
  let l := fun t i => f t (a t i)
  let p := fixed S δ α l
  have hw := fixedRaw_weights ⟨i,hi⟩ hδ (by linarith : δ ≤ 1) α l
  have hp := fixed_weights ⟨i,hi⟩ hδ (by linarith : δ ≤ 1) α l
  have hstep (t : ℕ) (ht : t ∈ Ico r (s+1)) :
      α * (f t (fixedPlay S δ α f a t) - f t (a t i)) ≤
        (log (p (t+1) i) - log (p t i)) + 2*δ := by
    have h := (hp t).loss_step (hf t ht) (ha t ht) hi
    have hq := share_log (hw (t+1)) hδ (by linarith) hi
    rw [fixed_succ _ _ _ _ (hr.trans (mem_Ico.mp ht).1)] at hq
    refine h.trans ?_
    change _ ≤ (log (share S δ (fixedRaw S δ α l (t+1)) i) - log (fixed S δ α l t i)) + 2*δ
    rw [fixed_succ _ _ _ _ (hr.trans (mem_Ico.mp ht).1)]
    unfold l at hq ⊢
    linarith only [hq, mixing_cost hδ hδ']
  have hb := sum_le_sum hstep
  rw [← mul_sum, sum_add_distrib, sum_Ico_sub (fun t => log (p t i)) (by omega),
    sum_const, Nat.card_Ico, nsmul_eq_mul] at hb
  have htop : log (p (s+1) i) ≤ 0 := log_nonpos ((hp _).pos i hi).le ((hp _).le_one hi)
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hbot : -log (S.card / δ) ≤ log (p r i) := by
    rw [← log_inv, inv_div]
    exact log_le_log (by positivity) (share_floor (hw r) (by linarith) hi)
  rw [le_div_iff₀ hα, mul_comm _ α]
  linarith only [hb,htop,hbot]

/-- Theorem 10.3 at δ = 1/(2T), for every expert and every interval. -/
theorem fixed_regret (hα : 0 < α) (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ T)
    (hf : ∀ t ∈ Ico r (s+1), ExpConcaveOn K α (f t))
    (ha : ∀ t ∈ Ico r (s+1), ∀ i ∈ S, a t i ∈ K) {i : ι} (hi : i ∈ S) :
    ∑ t ∈ Ico r (s+1), (f t (fixedPlay S (1/(2*T)) α f a t) - f t (a t i)) ≤
      (log (2 * S.card * T) + 1) / α := by
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hT' : (0 : ℝ) < T := by linarith
  have hδ : 1/(2*(T:ℝ)) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine (fixed_interval hα (by positivity) hδ hr hrs hf ha hi).trans ?_
  have hlen : ((s+1-r : ℕ) : ℝ) ≤ T := by exact_mod_cast (show s+1-r ≤ T by omega)
  have hle : 2 * (1 / (2*(T:ℝ))) * (s+1-r : ℕ) ≤ 1 := by field_simp; linarith
  rw [show (S.card:ℝ) / (1/(2*T)) = 2 * S.card * T by field_simp]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl hle) hα.le

/-- Theorem 10.6. Experts not yet started use any feasible prediction. -/
theorem simple_flh_regret {a : ℕ → ℕ → E} {B : ℝ} (hα : 0 < α)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ Icc 1 T, a t i ∈ K)
    (hbase : RestartBound K f a T B) :
    AdaptiveLE K f (fixedPlay (Icc 1 T) (1/(2*T)) α f a) T
      (B + (log (2 * T * T) + 1) / α) := by
  intro r s hr hrs hs u hu
  have h := fixed_regret hα hr hrs hs (fun t ht =>
    hf t (hr.trans (mem_Ico.mp ht).1) (by have := (mem_Ico.mp ht).2; omega))
    (fun t ht => ha t (hr.trans (mem_Ico.mp ht).1) (by have := (mem_Ico.mp ht).2; omega))
    (i := r) (mem_Icc.mpr ⟨hr, hrs.trans hs⟩)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact transfer_regret h (hbase r s hr hrs hs u hu)

end LeanOCO.Chapter10
