module

public import LeanOCO.Chapter02.PolyakRates

/-!
# Rates for any sequence satisfying the distance inequality

Lemma 2.5 only uses the prescribed decrease in squared distance. The
subgradient bound is needed for two of the four conclusions. The proof
of the strong case splits at ⌊T/2⌋, with no parity assumption.
-/

@[expose] public section

namespace LeanOptML.Chapter02

open LeanOCO.Chapter02 Finset

variable {α β G γ : ℝ} {T : ℕ}

/-- The induction for aₜ, with the denominator cleared. -/
private theorem scaled_decay {r : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hn : ∀ t, 0 ≤ r t) (ht : 0 < T)
    (hs : ∀ t < T, r t ^ 2 ≤ C * (r t - r (t+1)))
    (k : ℕ) (hk : k ≤ T) : ((k : ℝ) + 1) * r k ≤ C := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    rcases (hn 0).eq_or_lt with e | e
    · exact e.symm.le.trans hc.le
    apply le_of_mul_le_mul_right _ e
    linarith only [hs 0 ht, mul_nonneg hc.le (hn 1)]
  | succ t ih =>
    rw [Nat.cast_succ]
    have h := hs t hk
    have hm : r (t+1) ≤ r t := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [h, sq_nonneg (r t)]
    rcases (hn t).eq_or_lt with he | he
    · rw [le_antisymm (hm.trans_eq he.symm) (hn (t+1)), mul_zero]
      exact hc.le
    apply le_of_mul_le_mul_left _ he
    linarith only [h, mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (hn (t+1)),
      mul_le_mul_of_nonneg_left hm (hn t)]

/-- Strong case of Lemma 2.5. Here D t is the squared distance, h t the
objective gap, and m any nonnegative lower bound on the observed gaps. -/
theorem strong_of_distance_decrease {D h : ℕ → ℝ} {m : ℝ}
    (ht : 0 < T) (ha : 0 < α) (hγ : 0 < γ) (hG : 0 < G)
    (hd : ∀ t, 0 ≤ D t) (hm : 0 ≤ m) (hmin : ∀ t < T, m ≤ h t)
    (hlower : ∀ t < T, α / 2 * D t ≤ h t)
    (hstep : ∀ t < T, γ * h t ^ 2 ≤ G ^ 2 * (D t - D (t+1))) :
    m ≤ 4 * G ^ 2 / (γ * α * T) := by
  let r (t : ℕ) := γ * α ^ 2 * D t
  have hn : ∀ t, 0 ≤ r t := fun t => mul_nonneg (show 0 ≤ γ * α ^ 2 by positivity) (hd t)
  have hr : ∀ t < T, r t ^ 2 ≤ 4 * G ^ 2 * (r t - r (t+1)) := by
    intro t hlt
    have hsq := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ α / 2 by positivity) (hd t)) (hlower t hlt) 2
    have hb := (mul_le_mul_of_nonneg_left hsq hγ.le).trans (hstep t hlt)
    unfold r
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ γ * α ^ 2 by positivity)]
  let k := T / 2
  have hk : k ≤ T := by unfold k; omega
  have hdec := scaled_decay (C := 4 * G ^ 2) (by positivity) hn ht hr k hk
  have hsum : ∑ _ ∈ range (T - k), γ * m ^ 2 ≤
      ∑ j ∈ range (T - k), G ^ 2 * (D (k+j) - D (k+(j+1))) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hjt : k+j < T := by omega
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm (hmin _ hjt) 2) hγ.le).trans (hstep _ hjt)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    sum_range_sub' (fun j => D (k+j)), add_zero] at hsum
  have hs := hsum.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hd _)) (sq_nonneg _))
  have h1 : (T : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
    exact_mod_cast (show T ≤ 2 * (k + 1) by unfold k; omega)
  have h2 : (T : ℝ) ≤ 2 * ((T-k : ℕ) : ℝ) := by
    exact_mod_cast (show T ≤ 2 * (T-k) by unfold k; omega)
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg T) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  unfold r at hdec
  linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ γ ^ 2 * α ^ 2 * m ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ ((k : ℝ) + 1) * γ * α ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hdec (sq_nonneg G)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {u : E} {x : ℕ → E}

/-- Lemma 2.5. The recurrence need only hold while the current gap is
positive. In particular no expression involving 0/0 is required. -/
theorem sequence_rates (hc : LowerModel f g 0) (ho : ∀ z, f u ≤ f z)
    (ht : 0 < T) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hp : ∀ t < T, f u < f (x t) →
      ‖x (t+1) - u‖ ^ 2 ≤ ‖x t - u‖ ^ 2 -
        γ * (f (x t) - f u) ^ 2 / ‖g (x t)‖ ^ 2) :
    let m := f (bestIterate f x T) - f u
    (∀ G : ℝ, 0 < G → (∀ t < T, ‖g (x t)‖ ≤ G) →
      m ≤ G * ‖x 0 - u‖ / Real.sqrt (γ * T)) ∧
    (∀ β : ℝ, UpperModel f g β → 0 < β → m ≤ 2 * β * ‖x 0 - u‖ ^ 2 / (γ * T)) ∧
    (∀ α G : ℝ, LowerModel f g α → 0 < α → 0 < G → (∀ t < T, ‖g (x t)‖ ≤ G) →
      m ≤ 4 * G ^ 2 / (γ * α * T)) ∧
    (∀ α β : ℝ, LowerModel f g α → UpperModel f g β → 0 < α → α ≤ β →
      m ≤ β * ‖x 0 - u‖ ^ 2 * (1 - γ * α / (4 * β)) ^ T) := by
  intro m
  have hm : 0 ≤ m := sub_nonneg.mpr (ho _)
  have hmin (t : ℕ) (h : t < T) : m ≤ f (x t) - f u :=
    sub_le_sub (bestIterate_le f x h.le) le_rfl
  have hfactor (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : 0 ≤ 1 - γ * a / (4 * b) := by
    have hb := ha.trans_le hab
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hγ1 ha.le, hab, hb]
  rcases hm.eq_or_lt with he | hpos
  · rw [← he]
    refine ⟨fun G hg _ => by positivity, fun b _ hb => by positivity,
      fun a G _ ha hg _ => by positivity, ?_⟩
    intro a b _ _ ha hab
    have hb := ha.trans_le hab
    exact mul_nonneg (by positivity) (pow_nonneg (hfactor a b ha hab) _)
  let D (t : ℕ) := ‖x t - u‖ ^ 2
  have hD (t : ℕ) : 0 ≤ D t := sq_nonneg _
  have hstep (t : ℕ) (h : t < T) :
      γ * (f (x t) - f u) ^ 2 ≤ ‖g (x t)‖ ^ 2 * (D t - D (t+1)) := by
    have hf := sub_pos.mp (hpos.trans_le (hmin t h))
    have hg : g (x t) ≠ 0 := by
      intro hz
      have hh := hc (x t) u
      rw [hz] at hh
      exact hf.not_ge (by simpa using hh)
    have hnorm := norm_pos_iff.mpr hg
    rw [mul_comm (‖g (x t)‖ ^ 2), ← div_le_iff₀ (by positivity)]
    exact le_sub_comm.mp (hp t h hf)
  have hd (t : ℕ) (h : t < T) : 0 ≤ D t - D (t+1) := by
    have hgap := hpos.trans_le (hmin t h)
    by_contra! hneg
    have hz := (hstep t h).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le)
    exact (not_lt_of_ge hz) (by positivity)
  have hbound (B : ℝ) (hg : ∀ t < T, ‖g (x t)‖ ≤ B) (t : ℕ) (h : t < T) :
      γ * (f (x t) - f u) ^ 2 ≤ B ^ 2 * (D t - D (t+1)) :=
    (hstep t h).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hg t h) 2) (hd t h))
  have hsmooth (b : ℝ) (hs : UpperModel f g b) (hb : 0 < b) (t : ℕ) (h : t < T) :
      γ * (f (x t) - f u) ≤ 2 * b * (D t - D (t+1)) := by
    apply le_of_mul_le_mul_left _ (hpos.trans_le (hmin t h))
    have hg := hs.gradient_le hb ho (x t)
    rw [div_le_iff₀ (by positivity)] at hg
    linarith only [hstep t h, mul_le_mul_of_nonneg_right hg (hd t h)]
  have sum_bound (c B : ℝ) (hb : 0 ≤ B)
      (hs : ∀ t < T, c ≤ B * (D t - D (t+1))) : (T : ℝ) * c ≤ B * D 0 := by
    have aux : ∑ _ ∈ range T, c ≤ ∑ t ∈ range T, B * (D t - D (t+1)) :=
      sum_le_sum fun t h => hs t (mem_range.mp h)
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub' D] at aux
    exact aux.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hD _)) hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hb hg
    have hq := sum_bound (γ * m ^ 2) (B ^ 2) (sq_nonneg _) fun t h =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (hmin t h) 2) hγ.le).trans (hbound B hg t h)
    rw [le_div_iff₀ (by positivity)]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    unfold D at hq
    linarith only [hq]
  · intro b hs hb
    have hq := sum_bound (γ * m) (2 * b) (by positivity) fun t h =>
      (mul_le_mul_of_nonneg_left (hmin t h) hγ.le).trans (hsmooth b hs hb t h)
    rw [le_div_iff₀ (by positivity)]
    unfold D at hq
    linarith only [hq]
  · intro a B hl ha hb hg
    exact strong_of_distance_decrease (h := fun t => f (x t) - f u) ht ha hγ hb hD hm hmin
      (fun t _ => hl.distance_le ho (x t)) (hbound B hg)
  · intro a b hl hs ha hab
    have hb := ha.trans_le hab
    have hn := hfactor a b ha hab
    have hdist : ∀ t ≤ T, D t ≤ D 0 * (1 - γ * a / (4 * b)) ^ t := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro h
        rw [pow_succ _ t, ← mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le h)) hn)
        have hq := (mul_le_mul_of_nonneg_left (hl.distance_le ho (x t)) hγ.le).trans
          (hsmooth b hs hb t h)
        unfold D at hq ⊢
        field_simp
        linarith only [hq]
    have hlast := (sub_le_sub (bestIterate_le f x (le_refl T)) (le_refl (f u))).trans
      (hs.gap_le_distance hb ho (x T))
    rw [mul_assoc]
    exact hlast.trans (mul_le_mul (by linarith : b / 2 ≤ b) (hdist _ le_rfl) (hD T) hb.le)

/-- Theorem 2.4, with the printed constant 4. Apply the general
sequence result to Algorithm 1 with γ = 1. Once the algorithm reaches a
minimizer the zero steps just pad the trajectory. The stronger constant
3 for this particular trajectory is available in `polyak_rates`. -/
theorem polyak_book_rates (hc : LowerModel f g 0) (ho : ∀ z, f u ≤ f z)
    (x₀ : E) (ht : 0 < T) :
    let p := polyak f g (f u) x₀
    let m := f (bestIterate f p T) - f u
    (∀ G : ℝ, 0 < G → (∀ t < T, ‖g (p t)‖ ≤ G) →
      m ≤ G * ‖x₀ - u‖ / Real.sqrt T) ∧
    (∀ β : ℝ, UpperModel f g β → 0 < β → m ≤ 2 * β * ‖x₀ - u‖ ^ 2 / T) ∧
    (∀ α G : ℝ, LowerModel f g α → 0 < α → 0 < G → (∀ t < T, ‖g (p t)‖ ≤ G) →
      m ≤ 4 * G ^ 2 / (α * T)) ∧
    (∀ α β : ℝ, LowerModel f g α → UpperModel f g β → 0 < α → α ≤ β →
      m ≤ β * ‖x₀ - u‖ ^ 2 * (1 - α / (4 * β)) ^ T) := by
  have h := sequence_rates (x := polyak f g (f u) x₀) (γ := 1) hc ho ht
    zero_lt_one le_rfl (fun t _ _ => by
      rw [one_mul, polyak]
      exact hc.polyak_progress ho _)
  simpa only [one_mul, polyak] using h

end LeanOptML.Chapter02
