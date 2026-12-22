module

public import LeanOCO.Chapter05.DiagonalOpt

/-!
# Sharpness of the diagonal AdaGrad comparison constant

Fix a positive step η and a unit interval. The ratio of regret against
zero to the optimal fixed diagonal benchmark can approach η + 1/(2η).

Begin at one. A first loss of slope −1 initializes the scale to one and
projects back to one. For a large integer n, put a = 1/(η n) and
b = √(1+a²). On each subsequent round use a slope of magnitude a times
the current scale. This multiplies the scale by b and moves the iterate by
1/(n b). There are n³ pairs with alternating signs, beginning positive,
and then n consecutive positive steps. The first phase returns to one
after every pair and produces the η contribution. The last phase supplies
the 1/(2η) contribution, with a negligible relative increase of scale.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset

namespace DiagonalSharp

/-- Scalar unit interval in the coordinate notation of Algorithm 19. -/
def domain : Set (Unit → ℝ) := {w | w () ∈ Set.Icc (0 : ℝ) 1}

/-- A trajectory with a specified final point, scale and cumulative loss. -/
private def Path (η : ℝ) (T : ℕ) (z S R : ℝ) : Prop :=
  ∃ x g, IsDiagRun domain η T x g ∧ x 0 = 1 ∧
    (∀ t < T, 0 < diagScale g (t+1) ()) ∧
    x T () = z ∧ diagScale g T () = S ∧ ∑ t ∈ range T, g t () * x t () = R

variable {η a b S z R : ℝ} {T : ℕ}

private theorem first (hη : 0 < η) : Path η 1 1 1 (-1) := by
  let x : ℕ → Unit → ℝ := fun _ _ => 1
  let g : ℕ → Unit → ℝ := fun _ _ => -1
  have he : diagScale g 1 () = 1 := by norm_num [diagScale.eq_1, g]
  refine ⟨x, g, IsDiagRun.mk (fun _ _ => by simp [domain, x]) ?_, rfl,
    fun t ht => by rw [show t = 0 by omega, he]; norm_num, rfl, he, by simp [x, g]⟩
  intro t ht u hu
  have hu1 : u () ≤ 1 := hu.2
  rw [show t = 0 by omega]
  simp only [diagDistSq.eq_1, Fintype.sum_unique, diagStep.eq_1, zero_add, he, x, g, one_mul, div_one]
  rw [← neg_sq (1 - (1 - η * -1)), ← neg_sq (u () - (1 - η * -1))]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- Append a step whose unprojected point is feasible. -/
private theorem extend (p : Path η T z S R) (v : ℝ) {z' S' : ℝ}
    (hS : 0 < S') (hsq : S' ^ 2 = S ^ 2 + v ^ 2)
    (hz : z' = z - η * v / S') (hb : z' ∈ Set.Icc (0 : ℝ) 1) :
    Path η (T + 1) z' S' (R + v * z) := by
  obtain ⟨x, g, run, hx, hp, hend, hscale, hsum⟩ := p
  let X : ℕ → Unit → ℝ := fun t => if t ≤ T then x t else fun _ => z'
  let G : ℕ → Unit → ℝ := fun t => if t < T then g t else fun _ => v
  have hX (t : ℕ) (ht : t ≤ T) : X t = x t := ite_eq_left ht
  have hG (t : ℕ) (ht : t < T) : G t = g t := ite_eq_left ht
  have hS0 (t : ℕ) (ht : t ≤ T) : diagScale G t = diagScale g t := by
    funext i
    rw [diagScale.eq_1, diagScale.eq_1]
    congr 1
    exact sum_congr rfl fun s hs => by rw [hG s (lt_of_lt_of_le (mem_range.mp hs) ht)]
  have hs : diagScale G (T+1) () = S' := by
    apply (sq_eq_sq₀ (diagScale_nonneg _ _ _) hS.le).mp
    rw [diagScale_succ_sq, hS0 _ le_rfl, hscale, hsq]
    simp [G]
  refine ⟨X, G, IsDiagRun.mk ?_ ?_, by rw [hX 0 (Nat.zero_le T), hx], ?_, by simp [X], hs, ?_⟩
  · intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl | ht'
    · simpa [X, domain] using hb
    · rw [hX _ (Nat.le_of_lt_succ ht')]
      exact run.mem _ (Nat.le_of_lt_succ ht')
  · intro t ht u hu
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht'
    · have he : X (t+1) () = diagStep η G t (X t) () := by
        rw [diagStep.eq_1, hs, hX _ le_rfl, hend]
        simpa [X, G] using hz
      simpa [diagDistSq.eq_1, he] using
        mul_nonneg (diagScale_nonneg G (t+1) ()) (sq_nonneg (u () - diagStep η G t (X t) ()))
    · have hstep : diagStep η G t (x t) = diagStep η g t (x t) := by
        funext i
        rw [diagStep.eq_1, diagStep.eq_1, hS0 _ ht', hG _ ht']
      rw [hS0 _ ht', hX _ ht', hX _ ht'.le, hstep]
      exact run.project _ ht' u hu
  · intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht'
    · exact hs.symm ▸ hS
    · rw [hS0 _ ht']
      exact hp t ht'
  · rw [sum_range_succ, ← hsum, hX _ le_rfl, hend]
    congr 1
    · exact sum_congr rfl fun t ht => by rw [hG _ (mem_range.mp ht), hX _ (mem_range.mp ht).le]
    · simp [G]

variable {n : ℕ}

/-- The chosen scale multiplier and slope fraction. -/
private structure Params (n : ℕ) (η a b : ℝ) : Prop where
  hn : 0 < n
  hη : 0 < η
  ha : 0 < a
  hb : 1 ≤ b
  hsq : b ^ 2 = 1 + a ^ 2
  hstep : n * (η * a) = 1

private theorem Params.bpos (q : Params n η a b) : 0 < b :=
  lt_of_lt_of_le zero_lt_one q.hb

private theorem Params.feasible (q : Params n η a b) {m : ℕ} (hm : m ≤ n) :
    1 - m * (η * a / b) ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := q.bpos
  have ha := mul_pos q.hη q.ha
  have h : m * (η * a / b) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hb).mpr
    have hc : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right hc ha.le).trans (q.hstep.trans_le q.hb)
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (by positivity)⟩

private theorem pair (q : Params n η a b) (p : Path η T 1 S R) (hs : 0 < S) :
    ∃ R', Path η (T + 2) 1 (b ^ 2 * S) R' ∧
      R + (η - a) * (b ^ 2 * S - S) ≤ R' := by
  have hb := q.bpos
  have hfirst : 1 - η * a / b ∈ Set.Icc (0 : ℝ) 1 := by simpa using q.feasible q.hn
  have p1 := extend p (a*S) (S' := b*S)
    (by positivity) (by rw [mul_pow, q.hsq]; ring)
    (by field_simp) hfirst
  have p2 := extend p1 (-(a*(b*S))) (S' := b^2*S)
    (by positivity)
    (by rw [show b^2*S = b*(b*S) by ring, mul_pow, q.hsq]; ring)
    (z' := 1) (by field_simp; ring) (by norm_num)
  refine ⟨_, p2, ?_⟩
  have hb1 : b - 1 ≤ a ^ 2 := by nlinarith only [q.hb, q.hsq, sq_nonneg (b - 1)]
  have hid : -(a*(b*S)) * (1 - η*a/b) = -a*b*S + η*a^2*S := by field_simp; ring
  rw [hid, q.hsq]
  linarith only [mul_le_mul_of_nonneg_right hb1 (mul_pos q.ha hs).le]

private theorem pairs (q : Params n η a b) (m : ℕ) :
    ∃ R, Path η (1+2*m) 1 ((b^2)^m) R ∧
      (η - a) * ((b^2)^m - 1) - 1 ≤ R := by
  induction m with
  | zero => exact ⟨-1, by simpa using first q.hη, by simp⟩
  | succ m ih =>
    obtain ⟨R, p, hl⟩ := ih
    have hb := q.bpos
    obtain ⟨R', p', hl'⟩ := pair q p (by positivity)
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ']
    exact ⟨R', p', by linarith only [hl, hl']⟩

private theorem tail (q : Params n η a b) (p : Path η T 1 S R) (hs : 0 < S)
    (m : ℕ) (hm : m ≤ n) :
    ∃ R', Path η (T+m) (1 - m * (η*a/b)) (b^m*S) R' ∧
      R + a*S*(m - (m:ℝ)^2 * (η*a) / 2) ≤ R' := by
  induction m with
  | zero => exact ⟨R, by simpa using p, by simp⟩
  | succ m ih =>
    obtain ⟨L, p', hl⟩ := ih (Nat.le_of_succ_le hm)
    have hb := q.bpos
    have pm := extend p' (a*(b^m*S)) (S' := b^(m+1)*S)
      (by positivity)
      (by rw [pow_succ' b m, mul_assoc b, mul_pow, q.hsq]; ring)
      (by rw [Nat.cast_succ, pow_succ']; field_simp; ring) (q.feasible hm)
    refine ⟨_, pm, ?_⟩
    have hstep : 1 - (m:ℝ) * (η*a) ≤ 1 - (m:ℝ) * (η*a/b) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (div_le_self (mul_pos q.hη q.ha).le q.hb) (by positivity)) _
    have ht : a*S*(1 - (m:ℝ) * (η*a)) ≤ a*(b^m*S)*(1 - (m:ℝ) * (η*a/b)) := by
      refine (mul_le_mul_of_nonneg_left hstep (mul_pos q.ha hs).le).trans ?_
      apply mul_le_mul_of_nonneg_right _ (q.feasible (Nat.le_of_succ_le hm)).1
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le (one_le_pow₀ q.hb)) q.ha.le
    rw [Nat.cast_succ]
    linarith only [hl, ht, mul_nonneg (mul_pos q.ha hs).le (mul_pos q.hη q.ha).le]

private theorem Params.first_bound (q : Params n η a b) :
    (n : ℝ) / η^2 ≤ (b^2)^(n^3) := by
  have he : ((n^3 : ℕ) : ℝ) * a^2 = (n : ℝ) / η^2 := by
    rw [Nat.cast_pow, eq_div_iff (pow_ne_zero _ q.hη.ne')]
    calc
      _ = n * (n * (η*a))^2 := by ring
      _ = _ := by rw [q.hstep]; ring
  rw [q.hsq]
  have h := one_add_mul_le_pow (a := a^2) (by linarith [sq_nonneg a]) (n^3)
  linarith only [h, he]

private theorem Params.last_bound (q : Params n η a b) (hsmall : n * a^2 < 1) :
    (1 - n * a^2) * b^n ≤ 1 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast q.hn
  have h2 : a^2 ≤ 1 :=
    (le_mul_of_one_le_left (sq_nonneg _) h1).trans hsmall.le
  have h3 : 1 - a^2 ≤ b⁻¹ := by
    rw [← one_div, le_div_iff₀ q.bpos]
    nlinarith only [q.hb, q.hsq, sq_nonneg (b - 1), mul_le_mul_of_nonneg_left q.hb (sq_nonneg a)]
  have h4 := one_add_mul_le_pow (a := -(a^2)) (by linarith only [h2]) n
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h4
  have h5 := h4.trans (pow_le_pow_left₀ (sub_nonneg.mpr h2) h3 n)
  rw [inv_pow] at h5
  exact (le_inv_mul_iff₀' (pow_pos q.bpos n)).mp (by simpa using h5)

private theorem Params.tail_amount (q : Params n η a b) (S : ℝ) :
    a*S*(n - (n:ℝ)^2 * (η*a) / 2) = S/(2*η) := by
  rw [eq_div_iff (by have := q.hη; positivity : 2*η ≠ 0)]
  calc
    _ = S * (2*(n*(η*a)) - (n*(η*a))^2) := by ring
    _ = S := by rw [q.hstep]; ring


private theorem pick_size (hη : 0 < η) {c : ℝ} (hc : c < η + 1 / (2 * η)) :
    ∃ (n : ℕ) (a b : ℝ), Params n η a b ∧ n * a^2 < 1 ∧
      c + a + (η + 1/(2*η)) * (n * a^2) + (1+η)*η^2/n < η + 1/(2*η) := by
  let A := η + 1/(2*η)
  have hc' : c < A := hc
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (1/η^2) ((1/η + A/η^2 + (1+η)*η^2) / (A-c)))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn₁
  let a := 1/(η*n)
  let b := Real.sqrt (1+a^2)
  have ha : 0 < a := by unfold a; positivity
  have hb : 1 ≤ b := by
    unfold b
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [sq_nonneg a]
  have hδ : n * a^2 = (1/η^2)/n := by unfold a; field_simp
  have hp : Params n η a b :=
    ⟨by exact_mod_cast hn', hη, ha, hb, Real.sq_sqrt (by positivity), by unfold a; field_simp⟩
  refine ⟨n, a, b, hp, ?_, ?_⟩
  · rw [hδ, div_lt_iff₀ hn', one_mul]
    exact hn₁
  · change c + a + A * (n * a^2) + (1+η)*η^2/n < A
    have hh := (div_lt_iff₀ (sub_pos.mpr hc')).mp hn₂
    have he : a + A * (n * a^2) + (1+η)*η^2/n =
        (1/η + A/η^2 + (1+η)*η^2) / n := by
      rw [hδ]
      unfold a
      field_simp
    have hl : a + A * (n * a^2) + (1+η)*η^2/n < A-c := by
      rw [he, div_lt_iff₀ hn', mul_comm (A-c)]
      exact hh
    linarith only [hl]

private theorem gap (q : Params n η a b) {c : ℝ} (hc : 0 ≤ c) (hsmall : n * a^2 < 1)
    (hgap : c + a + (η + 1/(2*η)) * (n * a^2) + (1+η)*η^2/n < η + 1/(2*η))
    (hS : (n : ℝ) / η^2 ≤ S) (hR : (η - a) * (S-1) - 1 + S/(2*η) ≤ R) :
    c * (b^n * S) < R := by
  let A := η + 1/(2*η)
  let δ := (n : ℝ) * a^2
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hη := q.hη
  have ha := q.ha
  have hn : (0 : ℝ) < n := by exact_mod_cast q.hn
  have hs : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hδ' : 0 < 1-δ := sub_pos.mpr hsmall
  have hpay : 1+η ≤ (1+η)*η^2/n * S := by
    have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ (1+η)*η^2/n by positivity)
    exact le_trans (le_of_eq (by field_simp)) h
  have hf : (A - a) * S - (1+η) ≤ R := by
    unfold A
    rw [show S / (2 * η) = 1 / (2 * η) * S by ring] at hR
    linarith only [hR, ha]
  have hstep : c*S < (A - a - A*δ) * S - (1+η) := by
    change c + a + A * δ + (1+η)*η^2/n < A at hgap
    linarith only [mul_lt_mul_of_pos_right hgap hs, hpay]
  apply lt_of_mul_lt_mul_left _ hδ'.le
  calc
    (1-δ) * (c * (b^n*S)) = c*S*((1-δ)*b^n) := by ring
    _ ≤ c*S := mul_le_of_le_one_right (mul_nonneg hc hs.le) (q.last_bound hsmall)
    _ < (A - a - A*δ) * S - (1+η) := hstep
    _ ≤ (1-δ) * ((A - a) * S - (1+η)) := by
      linarith only [mul_nonneg hδ (show 0 ≤ a * S + 1 + η by positivity)]
    _ ≤ (1-δ) * R := mul_le_mul_of_nonneg_left hf hδ'.le

end DiagonalSharp

/-- Any constant smaller than η + 1/(2η) fails for some finite horizon.
Here the diameter equals one, the stepsize is η, the linear loss is
`z ↦ g t () * z ()`, and the comparator is zero. -/
theorem diag_constant_sharp {η c : ℝ} (hη : 0 < η) (hc : c < η + 1 / (2 * η)) :
    ∃ T x g, IsDiagRun DiagonalSharp.domain η T x g ∧ x 0 = 1 ∧
      (∀ t < T, 0 < diagScale g (t+1) ()) ∧
      c * Real.sqrt (diagFixedMinimum g T) < ∑ t ∈ range T, g t () * x t () := by
  have hc' : max c 0 < η + 1 / (2 * η) := max_lt hc (by positivity)
  obtain ⟨n, a, b, q, hsmall, hgap⟩ := DiagonalSharp.pick_size hη hc'
  obtain ⟨R, p, hl⟩ := DiagonalSharp.pairs q (n^3)
  have hb := q.bpos
  obtain ⟨L, p', hl'⟩ := DiagonalSharp.tail q p (by positivity) n le_rfl
  rw [q.tail_amount] at hl'
  have hg := DiagonalSharp.gap q (le_max_right c 0) hsmall hgap q.first_bound
    ((add_le_add hl le_rfl).trans hl')
  obtain ⟨x, g, run, hx, hp, _, hs, hr⟩ := p'
  refine ⟨_, x, g, run, hx, hp, ?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left c 0) (Real.sqrt_nonneg _)) ?_
  rw [sqrt_diagFixedMinimum, diagTrace.eq_1, Fintype.sum_unique, hs, hr]
  exact hg

/-- At the learning rate in the printed statement of Theorem 5.12
the coefficient 3/2 cannot be decreased. -/
theorem diag_diameter_sharp {c : ℝ} (hc : c < 3/2) :
    ∃ T x g, IsDiagRun DiagonalSharp.domain 1 T x g ∧ x 0 = 1 ∧
      (∀ t < T, 0 < diagScale g (t+1) ()) ∧
      c * Real.sqrt (diagFixedMinimum g T) < ∑ t ∈ range T, g t () * x t () :=
  diag_constant_sharp zero_lt_one (by linarith only [hc])

/-- At the learning rate used in the proof of Theorem 5.12
the coefficient √2 cannot be decreased either. -/
theorem diag_tuned_sharp {c : ℝ} (hc : c < Real.sqrt 2) :
    ∃ T x g, IsDiagRun DiagonalSharp.domain (1 / Real.sqrt 2) T x g ∧ x 0 = 1 ∧
      (∀ t < T, 0 < diagScale g (t+1) ()) ∧
      c * Real.sqrt (diagFixedMinimum g T) < ∑ t ∈ range T, g t () * x t () := by
  apply diag_constant_sharp (by positivity)
  refine hc.trans_eq ?_
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- A uniform comparison coefficient at the normalized learning rate ρ.
Here the algorithm actually uses η = ρD, where D is a coordinate diameter
bound. The quantifiers range over arbitrary finite coordinate sets. -/
def IsDiagCoefficient (ρ c : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {T : ℕ} {D : ℝ}
    {x g : ℕ → ι → ℝ} {u : ι → ℝ} {f : ℕ → (ι → ℝ) → ℝ},
    IsDiagRun K (ρ * D) T x g → Convex ℝ K → 0 < D →
    (∀ a ∈ K, ∀ b ∈ K, ∀ i, |a i - b i| ≤ D) → u ∈ K →
    (∀ t < T, f t (x t) + ∑ i, g t i * (u i - x t i) ≤ f t u) →
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ c * D * Real.sqrt (diagFixedMinimum g T)

/-- Exact best uniform constant for every normalized step size.
The upper bound holds in every dimension and the lower bound uses one. -/
theorem diag_best_coefficient {ρ : ℝ} (hρ : 0 < ρ) :
    IsLeast {c | IsDiagCoefficient ρ c} (ρ + 1 / (2 * ρ)) := by
  constructor
  · intro ι _ K T D x g u f run hK hD hd hu hsub
    rw [sqrt_diagFixedMinimum]
    refine (run.regret_le hK (by positivity) hd hu hsub).trans_eq ?_
    congr 1
    field_simp
  · intro c hc
    change IsDiagCoefficient ρ c at hc
    by_contra! h
    obtain ⟨T, x, g, run, _, _, hgap⟩ := diag_constant_sharp hρ h
    have hK : Convex ℝ DiagonalSharp.domain :=
      fun _ hx _ hy _ _ ha hb hab => convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    have hd : ∀ a ∈ DiagonalSharp.domain, ∀ b ∈ DiagonalSharp.domain, ∀ i, |a i - b i| ≤ 1 := by
      intro a ha b hb i
      cases i
      change a () ∈ Set.Icc (0 : ℝ) 1 at ha
      change b () ∈ Set.Icc (0 : ℝ) 1 at hb
      exact abs_le.mpr ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩
    have hrun : IsDiagRun DiagonalSharp.domain (ρ*1) T x g := by simpa using run
    have hsub : ∀ t < T, g t () * x t () + ∑ i, g t i * (0 - x t i) ≤ g t () * 0 :=
      fun t _ => by simp
    have hup := hc (f := fun t z => g t () * z ()) (u := 0)
      hrun hK zero_lt_one hd (by simp [DiagonalSharp.domain]) hsub
    exact hgap.not_ge (by simpa using hup)

/-- Optimizing over positive normalized rates gives exactly √2. -/
theorem diag_optimal_coefficient :
    IsLeast {c | ∃ ρ > 0, IsDiagCoefficient ρ c} (Real.sqrt 2) := by
  constructor
  · have hρ : 0 < 1 / Real.sqrt 2 := by positivity
    refine ⟨_, hρ, ?_⟩
    have he : 1 / Real.sqrt 2 + 1 / (2 * (1 / Real.sqrt 2)) = Real.sqrt 2 := by
      field_simp
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h : IsDiagCoefficient (1 / Real.sqrt 2) (1 / Real.sqrt 2 + 1 / (2 * (1 / Real.sqrt 2))) :=
      (diag_best_coefficient hρ).1
    rwa [he] at h
  · rintro c ⟨ρ, hρ, hc⟩
    refine le_trans ?_ ((diag_best_coefficient hρ).2 hc)
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (2*ρ - Real.sqrt 2)]

end LeanOCO.Chapter05
