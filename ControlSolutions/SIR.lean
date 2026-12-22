module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! Exercise 2.3. The initial state space is the entire population simplex. -/

@[expose] public section

namespace ControlSolutions.SIR

open Filter Topology

noncomputable section

abbrev State := ℝ × ℝ × ℝ

def simplex (x : State) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.1 + x.2.1 + x.2.2 = 1

def removed : State := (0, 0, 1)

def step (a b g : ℝ) (x : State) (u : ℝ) : State :=
  let (s, i, r) := x
  (s - b*s*i - a*u, i + b*s*i - g*i, r + g*i + a*u)

def allowed (a : ℝ) (x : State) (u : ℝ) : Prop :=
  0 ≤ u ∧ a*u ≤ x.1

/-- A single feedback policy works from every initial population. -/
def stabilizable (a b g : ℝ) (z : State) : Prop :=
  ∃ π : ℕ → State → ℝ, ∀ x₀, simplex x₀ → ∃ x : ℕ → State,
    x 0 = x₀ ∧ (∀ t, simplex (x t) ∧ allowed a (x t) (π t (x t)) ∧
      x (t+1) = step a b g (x t) (π t (x t))) ∧ Tendsto x atTop (𝓝 z)

/-- Arbitrary open-loop controls are allowed up to the hitting time. -/
def controllable (a b g : ℝ) : Prop :=
  ∀ x₀ z, simplex x₀ → simplex z → ∃ (T : ℕ) (x : ℕ → State) (u : ℕ → ℝ),
    x 0 = x₀ ∧ x T = z ∧ ∀ t < T, simplex (x t) ∧ allowed a (x t) (u t) ∧
      x (t+1) = step a b g (x t) (u t)

variable {a b g : ℝ}

private theorem stuck {T : ℕ} {x : ℕ → State} {u : ℕ → ℝ}
    (ha : 0 < a) (init : x 0 = removed)
    (h : ∀ t < T, allowed a (x t) (u t) ∧ x (t+1) = step a b g (x t) (u t)) :
    x T = removed := by
  suffices ∀ t ≤ T, x t = removed from this T le_rfl
  intro t
  induction t with
  | zero => exact fun _ => init
  | succ t ih =>
    intro ht
    obtain ⟨⟨hu,hau⟩,hs⟩ := h t ht
    have xt := ih (Nat.le_of_succ_le ht)
    rw [xt] at hau hs
    have hzero : a * u t = 0 := le_antisymm hau (mul_nonneg ha.le hu)
    rw [hs]
    simp [step, removed, hzero]

theorem not_controllable (ha : 0 < a) : ¬ controllable a b g := by
  intro h
  obtain ⟨T,x,u,hx,hz,hr⟩ := h removed (1,0,0) (by simp [simplex,removed]) (by simp [simplex])
  have hfix := stuck (u := u) (b := b) (g := g) ha hx (fun t ht => (hr t ht).2)
  rw [hz] at hfix
  simp [removed] at hfix

/-- Feasibility at time one already restricts both rates. -/
private theorem rates (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x, simplex x → ∃ u, allowed a x u ∧ simplex (step a b g x u)) :
    b ≤ 1 ∧ g ≤ 1 := by
  constructor
  · by_contra! hbig
    obtain ⟨i,hi,hi'⟩ := exists_between (show 1 / b < 1 from
      (div_lt_iff₀ hb).2 (by simpa))
    have hip : 0 < i := lt_trans (div_pos zero_lt_one hb) hi
    obtain ⟨u,hu,hnext⟩ := h (1-i,i,0) ⟨by linarith, hip.le, le_rfl, by ring⟩
    have hine : 1 < i*b := (div_lt_iff₀ hb).1 hi
    have hs := hnext.1
    change 0 ≤ 1-i-b*(1-i)*i-a*u at hs
    nlinarith [mul_pos (sub_pos.mpr hi') (sub_pos.mpr hine), mul_nonneg ha.le hu.1]
  · obtain ⟨u,_,hnext⟩ := h (0,1,0) (by simp [simplex])
    simpa [step] using hnext.2.1

def vaccinate (a b : ℝ) (x : State) := (x.1 - b*x.1*x.2.1) / a

private theorem succeeds (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (b1 : b ≤ 1) (g1 : g ≤ 1) : stabilizable a b g removed := by
  refine ⟨fun _ => vaccinate a b, ?_⟩
  rintro ⟨s, i, r⟩ ⟨hs,hi,hr,hsum⟩
  change 0 ≤ s at hs
  change 0 ≤ i at hi
  change 0 ≤ r at hr
  change s + i + r = 1 at hsum
  let j := i + b*s*i - g*i
  have hbi : b*i ≤ 1 := by linarith [mul_le_mul_of_nonneg_right b1 hi]
  have hsi : b*s*i ≤ s := by nlinarith [mul_le_mul_of_nonneg_left hbi hs]
  have hj : 0 ≤ j := by
    unfold j
    nlinarith [mul_nonneg (mul_nonneg hb.le hs) hi, mul_le_mul_of_nonneg_right g1 hi]
  have hj1 : j ≤ 1 := by
    unfold j
    linarith [mul_nonneg hg.le hi]
  let y := fun n : ℕ => (1-g)^n * j
  have hy (n : ℕ) : 0 ≤ y n ∧ y n ≤ 1 :=
    ⟨mul_nonneg (pow_nonneg (sub_nonneg.mpr g1) _) hj,
     (mul_le_of_le_one_left hj (pow_le_one₀ (sub_nonneg.mpr g1) (by linarith))).trans hj1⟩
  let x : ℕ → State
    | 0 => (s,i,r)
    | n+1 => (0,y n,1-y n)
  refine ⟨x, rfl, ?_, ?_⟩
  · rintro (_ | n)
    · refine ⟨⟨hs, hi, hr, hsum⟩, ?_, ?_⟩
      · change 0 ≤ (s-b*s*i)/a ∧ a*((s-b*s*i)/a) ≤ s
        rw [mul_div_cancel₀ _ ha.ne']
        exact ⟨div_nonneg (sub_nonneg.mpr hsi) ha.le,
          sub_le_self _ (mul_nonneg (mul_nonneg hb.le hs) hi)⟩
      · simp [x, y, j, step, vaccinate, mul_div_cancel₀ _ ha.ne']
        linarith
    · refine ⟨⟨le_rfl, (hy n).1, sub_nonneg.mpr (hy n).2, ?_⟩, ?_, ?_⟩
      · change 0 + y n + (1-y n) = 1
        ring
      · simp [x, allowed, vaccinate]
      · simp [x, step, vaccinate, y, pow_succ]
        constructor <;> ring
  · have hy0 : Tendsto y atTop (𝓝 0) := by
      simpa [y] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr g1) (sub_lt_self 1 hg)).mul_const j)
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hr1 : Tendsto (fun n => 1-y n) atTop (𝓝 1) := by simpa using hy0.const_sub 1
    exact tendsto_const_nhds.prodMk_nhds (hy0.prodMk_nhds hr1)

/-- Exact conditions and the unique common target on the full simplex. -/
theorem stabilizable_iff (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (z : State) :
    stabilizable a b g z ↔ b ≤ 1 ∧ g ≤ 1 ∧ z = removed := by
  constructor
  · rintro ⟨π,h⟩
    have hbg : b ≤ 1 ∧ g ≤ 1 := by
      apply rates ha hb
      intro x₀ hx₀
      obtain ⟨x,rfl,hx,_⟩ := h x₀ hx₀
      exact ⟨_, (hx 0).2.1, (hx 0).2.2 ▸ (hx 1).1⟩
    obtain ⟨x,hx,hr,hz⟩ := h removed (by simp [simplex,removed])
    have hfix : x = fun _ => removed := by
      funext T
      exact stuck (u := fun t => π t (x t)) (b := b) (g := g) ha hx (fun t _ => (hr t).2)
    rw [hfix] at hz
    exact ⟨hbg.1, hbg.2, tendsto_nhds_unique hz tendsto_const_nhds⟩
  · rintro ⟨b1,g1,rfl⟩
    exact succeeds ha hb hg b1 g1

end
end ControlSolutions.SIR
