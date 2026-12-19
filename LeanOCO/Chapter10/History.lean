module

public import LeanOCO.Chapter10.Mixture
public import LeanOCO.Chapter10.Pruning

/-!
# Follow the Leading History

Algorithms 31 and 33 use the same normalized recursion with different
working sets. We prove the interval guarantee for either recursion and
then apply the dyadic cover for Algorithm 33.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset Real LeanOCO.Chapter04

variable {S : ℕ → Finset ℕ} {t i r s T : ℕ} {p q : ℕ → ℝ} {α : ℝ}

/-- The new expert gets mass 1/t before renormalization. -/
noncomputable def augment (t : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = t+1 then 1/(t : ℝ) else q i

noncomputable def insertExpert (S : ℕ → Finset ℕ) (t : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  augment t q i / ∑ j ∈ S (t+1), augment t q j

theorem Schedule.augment_pos (hS : Schedule S) (ht : 1 ≤ t) (hq : Weights (S t) q)
    (hi : i ∈ S (t+1)) : 0 < augment t q i := by
  unfold augment
  split
  · positivity
  · next h => exact hq.pos i (hS.older t (mem_erase.mpr ⟨h,hi⟩))

theorem Schedule.total_pos (hS : Schedule S) (ht : 1 ≤ t) (hq : Weights (S t) q) :
    0 < ∑ j ∈ S (t+1), augment t q j :=
  sum_pos (fun _ hi => hS.augment_pos ht hq hi) ⟨_,hS.born _ (by omega)⟩

theorem Schedule.augment_sum (hS : Schedule S) (t : ℕ) (q : ℕ → ℝ) :
    ∑ j ∈ S (t+1), augment t q j = 1/(t:ℝ) + ∑ j ∈ (S (t+1)).erase (t+1), q j := by
  rw [← add_sum_erase _ _ (hS.born (t+1) (by omega))]
  congr 1
  · simp [augment]
  · exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

theorem Schedule.mass_bound (hS : Schedule S) (hq : Weights (S t) q) :
    ∑ j ∈ S (t+1), augment t q j ≤ 1/(t:ℝ) + 1 := by
  rw [hS.augment_sum]
  exact add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg (hS.older t)
    (fun j hj _ => (hq.pos j hj).le)).trans_eq hq.mass)

theorem Schedule.insert_weights (hS : Schedule S) (ht : 1 ≤ t) (hq : Weights (S t) q) :
    Weights (S (t+1)) (insertExpert S t q) := by
  have hz := hS.total_pos ht hq
  refine ⟨fun _ hi => div_pos (hS.augment_pos ht hq hi) hz, ?_⟩
  unfold insertExpert
  rw [← sum_div, div_self hz.ne']

theorem Schedule.insert_lower (hS : Schedule S) (ht : 1 ≤ t) (hq : Weights (S t) q)
    (hi : i ∈ S (t+1)) :
    t * augment t q i / ((t:ℝ)+1) ≤ insertExpert S t q i := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine le_trans (b := augment t q i / (1/(t:ℝ)+1)) (le_of_eq ?_)
    (div_le_div_of_nonneg_left (hS.augment_pos ht hq hi).le (hS.total_pos ht hq)
      (hS.mass_bound hq))
  field_simp
  ring

/-- Without pruning the normalization gives exactly the mixing step of
Algorithm 31, including mass 1/(t+1) for the new expert. -/
theorem insert_full (ht : 1 ≤ t) (hq : Weights (Icc 1 t) q) (i : ℕ) :
    insertExpert (fun t => Icc 1 t) t q i =
      if i = t+1 then 1 / ((t:ℝ)+1) else (1 - 1 / ((t:ℝ)+1)) * q i := by
  have he : (Icc 1 (t+1)).erase (t+1) = Icc 1 t := by
    ext j
    simp only [mem_erase, mem_Icc]
    omega
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs := full_schedule.augment_sum t q
  simp only [he,hq.mass] at hs
  rw [insertExpert, hs, augment]
  split <;> field_simp <;> ring

/-- History weights starting at time one. The initial singleton needs
no virtual draw or posterior at time zero. -/
noncomputable def history (S : ℕ → Finset ℕ) (α : ℝ) (l : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | t+2 => insertExpert S (t+1) (posterior (S (t+1)) α (history S α l (t+1)) (l (t+1)))

theorem history_succ (S : ℕ → Finset ℕ) (α : ℝ) (l : ℕ → ℕ → ℝ) (ht : 1 ≤ t) :
    history S α l (t+1) = insertExpert S t (posterior (S t) α (history S α l t) (l t)) := by
  cases t with
  | zero => omega
  | succ t => rw [history]

theorem Schedule.history_weights (hS : Schedule S) (α : ℝ) (l : ℕ → ℕ → ℝ)
    (ht : 1 ≤ t) : Weights (S t) (history S α l t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have he : S 1 = {1} := by
      ext i
      rw [mem_singleton]
      constructor
      · intro hi
        have := mem_Icc.mp (hS.dates 1 hi)
        omega
      · rintro rfl
        exact hS.born _ le_rfl
    rw [he,history]
    exact ⟨fun _ _ => one_pos, by simp⟩
  | succ t ht ih =>
    rw [history_succ _ _ _ ht]
    exact hS.insert_weights ht (ih.posterior _ _)

theorem Schedule.birth_floor (hS : Schedule S) (α : ℝ) (l : ℕ → ℕ → ℝ) (ht : 1 ≤ t) :
    1 / (t:ℝ) ≤ history S α l t t := by
  by_cases he : t = 1
  · subst t
    simp [history]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hk : 1 ≤ k := by omega
  rw [history_succ _ _ _ hk]
  refine le_trans (le_of_eq ?_) (hS.insert_lower hk ((hS.history_weights α l hk).posterior α (l k))
    (hS.born _ ht))
  rw [augment, ite_eq_left rfl, Nat.cast_succ, mul_one_div, div_self (by positivity : (k : ℝ) ≠ 0)]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set E} {f : ℕ → E → ℝ} {a : ℕ → ℕ → E} {B : ℝ}

/-- Both history algorithms use the predictions of the active restarts. -/
noncomputable def historyPlay (S : ℕ → Finset ℕ) (α : ℝ)
    (f : ℕ → E → ℝ) (a : ℕ → ℕ → E) (t : ℕ) : E :=
  mix (S t) (history S α (fun t i => f t (a t i)) t) (a t)

theorem Schedule.historyPlay_mem (hS : Schedule S) (ht : 1 ≤ t) (hK : Convex ℝ K)
    (ha : ∀ i ∈ S t, a t i ∈ K) : historyPlay S α f a t ∈ K :=
  (hS.history_weights α (fun t i => f t (a t i)) ht).mix_mem hK ha

/-- Proposition 10.8 in telescoping form for a continuing expert.
The potential at time t is log p_t + log t. -/
theorem Schedule.continuing (hS : Schedule S) (ht : 1 ≤ t) (hi : i ∈ S t)
    (hnext : i ∈ S (t+1)) (hf : ExpConcaveOn K α (f t)) (ha : ∀ i ∈ S t, a t i ∈ K) :
    α * (f t (historyPlay S α f a t) - f t (a t i)) ≤
      (log (history S α (fun t i => f t (a t i)) (t+1) i) + log (↑(t+1 : ℕ))) -
      (log (history S α (fun t i => f t (a t i)) t i) + log t) := by
  let l := fun t i => f t (a t i)
  let p := history S α l t
  let q := posterior (S t) α p (l t)
  have hp := hS.history_weights α l ht
  have hq : Weights (S t) q := hp.posterior α (l t)
  have hl := hS.insert_lower ht hq hnext
  have hne : i ≠ t+1 := by have := (mem_Icc.mp (hS.dates _ hi)).2; omega
  rw [augment, ite_eq_right hne] at hl
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hj := log_le_log (div_pos (mul_pos ht' (hq.pos i hi)) (by positivity)) hl
  rw [log_div (mul_pos ht' (hq.pos i hi)).ne' (by positivity),
    log_mul ht'.ne' (hq.pos i hi).ne'] at hj
  rw [history_succ _ _ _ ht, Nat.cast_succ]
  refine (hp.loss_step hf ha hi).trans ?_
  change log (q i) - log (p i) ≤ (log (insertExpert S t q i) + log ((t:ℝ)+1)) -
    (log (p i) + log t)
  linarith only [hj]

/-- Proposition 10.8 for an expert just entering the pool. -/
theorem Schedule.new_expert (hS : Schedule S) (ht : 1 ≤ t)
    (hf : ExpConcaveOn K α (f t)) (ha : ∀ i ∈ S t, a t i ∈ K) :
    α * (f t (historyPlay S α f a t) - f t (a t t)) ≤
      log (posterior (S t) α (history S α (fun t i => f t (a t i)) t)
        (fun i => f t (a t i)) t) + log t := by
  let l := fun t i => f t (a t i)
  have hb := log_le_log (by positivity) (hS.birth_floor α l ht)
  rw [one_div, log_inv] at hb
  refine ((hS.history_weights α l ht).loss_step hf ha (hS.born _ ht)).trans ?_
  unfold l at hb ⊢
  linarith only [hb]

/-- Regret against a single history over any interval where that
expert survives from its birth to the last play. -/
theorem Schedule.interval (hS : Schedule S) (hα : 0 < α)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hi : r ∈ S s)
    (hf : ∀ t, r ≤ t → t ≤ s → ExpConcaveOn K α (f t))
    (ha : ∀ t, r ≤ t → t ≤ s → ∀ i ∈ S t, a t i ∈ K) :
    ∑ t ∈ Ico r (s+1), (f t (historyPlay S α f a t) - f t (a t r)) ≤ log s / α := by
  let l := fun t i => f t (a t i)
  let p := history S α l
  let P := fun t : ℕ => log (p t r) + log t
  let gap := fun t => f t (historyPlay S α f a t) - f t (a t r)
  have hc (t : ℕ) (ht : t ∈ Ico r s) : α * gap t ≤ P (t+1) - P t := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht
    exact hS.continuing (hr.trans hl) (hS.persist hi hl hu.le)
      (hS.persist hi (by omega) hu) (hf t hl hu.le) (ha t hl hu.le)
  have ht := sum_le_sum hc
  rw [← mul_sum, sum_Ico_sub P hrs] at ht
  have hp := hS.history_weights α l (hr.trans hrs)
  let q := posterior (S s) α (p s) (l s)
  have hq : Weights (S s) q := hp.posterior α (l s)
  have htop : log (q r) ≤ 0 := log_nonpos (hq.pos r hi).le (hq.le_one hi)
  have hlast : α * gap s ≤ log (q r) - log (p s r) :=
    hp.loss_step (hf _ hrs le_rfl) (ha _ hrs le_rfl) hi
  have hb : log (1/(r:ℝ)) ≤ log (p r r) :=
    log_le_log (by positivity) (hS.birth_floor α l hr)
  rw [one_div,log_inv] at hb
  change (∑ t ∈ Ico r (s+1), gap t) ≤ _
  rw [le_div_iff₀ hα, mul_comm, sum_Ico_succ_top hrs]
  unfold P at ht
  linarith only [ht,htop,hlast,hb]

/-- Lemma 10.9. Only one prefix guarantee for the surviving restart
is required. -/
theorem Schedule.restart_interval (hS : Schedule S) (hα : 0 < α)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ T) (hi : r ∈ S s)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ S t, a t i ∈ K)
    (hbase : RestartBound K f a T B) {u : E} (hu : u ∈ K) :
    ∑ t ∈ Ico r (s+1), (f t (historyPlay S α f a t) - f t u) ≤ B + log s / α :=
  transfer_regret
    (hS.interval hα hr hrs hi (fun t h k => hf t (hr.trans h) (k.trans hs))
      (fun t h k => ha t (hr.trans h) (k.trans hs)))
    (hbase r s hr hrs hs u hu)

/-- Theorem 10.5, retaining the exact logarithmic cost of FLH. -/
theorem flh_regret (hα : 0 < α)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ Icc 1 t, a t i ∈ K)
    (hbase : RestartBound K f a T B) :
    AdaptiveLE K f (historyPlay (fun t => Icc 1 t) α f a) T (B + log T / α) := by
  intro r s hr hrs hs u hu
  have hs' : 0 < s := hr.trans hrs
  exact (full_schedule.restart_interval hα hr hrs hs (mem_Icc.mpr ⟨hr,hrs⟩)
    hf ha hbase hu).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (by exact_mod_cast hs)) hα.le))

/-- Lemma 10.10 at any positive dyadic level q. -/
theorem flh2_level {q : ℕ} (hq : 1 ≤ q) (hlen : s+1-r < 2^(q+1)) (hα : 0 < α) (hB : 0 ≤ B)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ T)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ alive t, a t i ∈ K)
    (hbase : RestartBound K f a T B) {u : E} (hu : u ∈ K) :
    ∑ t ∈ Ico r (s+1), (f t (historyPlay alive α f a t) - f t u) ≤
      q * (B + log s / α) := by
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hr.trans hrs
  have hpos := log_nonneg hs'
  refine cover_level (by positivity) hr hrs hq hlen ?_
  intro i j hri hij hjs hi
  have hj : 0 < j := (hr.trans hri).trans hij
  refine (alive_schedule.restart_interval hα (hr.trans hri) hij (hjs.trans hs) hi
    hf ha hbase hu).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (log_le_log (by positivity) (by exact_mod_cast hjs)) hα.le)

/-- The interval-only version including singletons. -/
theorem flh2_interval (hα : 0 < α) (hB : 0 ≤ B)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ T)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ alive t, a t i ∈ K)
    (hbase : RestartBound K f a T B) {u : E} (hu : u ∈ K) :
    ∑ t ∈ Ico r (s+1), (f t (historyPlay alive α f a t) - f t u) ≤
      ((Nat.log 2 (s+1-r) : ℝ) + 1) * (B + log s / α) := by
  have hlen : s+1-r < 2^(Nat.log 2 (s+1-r)+1+1) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s+1-r)
    rw [pow_succ]
    omega
  simpa only [Nat.cast_succ] using
    flh2_level (Nat.succ_pos _) hlen hα hB hr hrs hs hf ha hbase hu

/-- Theorem 10.7. The first conjunct counts simultaneous base learners.
The second is a regret guarantee uniform over all nonempty intervals. -/
theorem flh2_regret (hα : 0 < α) (hB : 0 ≤ B)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ alive t, a t i ∈ K)
    (hbase : RestartBound K f a T B) :
    (∀ t ≤ T, (alive t).card ≤ 6 * (Nat.log 2 T + 1)) ∧
    AdaptiveLE K f (historyPlay alive α f a) T
      (((Nat.log 2 T : ℝ) + 1) * (B + log T / α)) := by
  constructor
  · intro t ht
    exact (alive_card t).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.log_mono_right ht) _))
  intro r s hr hrs hs u hu
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hr.trans hrs
  have hpos := log_nonneg hs'
  have hlen := Nat.log_mono_right (b := 2) (show s+1-r ≤ T by omega)
  refine (flh2_interval hα hB hr hrs hs hf ha hbase hu).trans ?_
  exact mul_le_mul (add_le_add (by exact_mod_cast hlen) le_rfl)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (log_le_log (by linarith)
      (by exact_mod_cast hs)) hα.le)) (by positivity) (by positivity)

/-- Theorem 10.7, with the single logarithmic factor of the revised
statement. The dyadic count is at most log T / log 2. The weight
potential uses the natural logarithm. -/
theorem flh2_regret_log (hT : 2 < T) (hα : 0 < α) (hB : 0 ≤ B)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ExpConcaveOn K α (f t))
    (ha : ∀ t, 1 ≤ t → t ≤ T → ∀ i ∈ alive t, a t i ∈ K)
    (hbase : RestartBound K f a T B) :
    AdaptiveLE K f (historyPlay alive α f a) T
      ((log T / log 2) * (B + log T / α)) := by
  have hpos : 0 < T := by omega
  have hq : 1 ≤ Nat.log 2 T :=
    Nat.le_log_of_pow_le (by decide) (by simpa using hT.le)
  have hlog : (Nat.log 2 T : ℝ) ≤ log T / log 2 := by
    have he : (2 : ℝ)^(Nat.log 2 T) ≤ T := by
      exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
    rw [le_div_iff₀ (log_pos (by norm_num)), ← log_pow]
    exact log_le_log (by positivity) he
  intro r s hr hrs hs u hu
  have hlen : s+1-r < 2^(Nat.log 2 T + 1) :=
    lt_of_le_of_lt (by omega : s+1-r ≤ T) (Nat.lt_pow_succ_log_self (by decide) T)
  refine (flh2_level hq hlen hα hB hr hrs hs hf ha hbase hu).trans ?_
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hr.trans hrs
  have hls := log_nonneg hs'
  exact mul_le_mul hlog
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (log_le_log (by linarith) (by exact_mod_cast hs)) hα.le))
    (by positivity) ((Nat.cast_nonneg _).trans hlog)

end LeanOCO.Chapter10
