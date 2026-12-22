module

public import ControlSolutions.Hinges

/-! Exercise 6.2(a). A complete list of optimal scalar affine formulas. -/
@[expose] public section
noncomputable section
namespace ControlSolutions.Hinges

open Finset

variable {T : ℕ} {c : Fin T → ℝ}

private theorem gap (hc : StrictMono c) (j : Fin (T+1)) :
    ∃ a b : ℝ, a < b ∧ ∀ i, (i.val < j.val → c i ≤ a) ∧ (j.val ≤ i.val → b ≤ c i) := by
  by_cases h : j.val < T
  · let r : Fin T := ⟨j.val,h⟩
    by_cases z : j.val = 0
    · exact ⟨c r - 1, c r, sub_lt_self _ zero_lt_one, fun i =>
        ⟨fun hi => by omega, fun hi => hc.monotone (show r ≤ i from hi)⟩⟩
    · let l : Fin T := ⟨j.val-1,by omega⟩
      exact ⟨c l, c r, hc (show l < r by change j.val - 1 < j.val; omega), fun i =>
        ⟨fun hi => hc.monotone (show i.val ≤ j.val-1 by omega),
         fun hi => hc.monotone (show r ≤ i from hi)⟩⟩
  · by_cases z : T = 0
    · subst T
      exact ⟨0,1,zero_lt_one,fun i => Fin.elim0 i⟩
    · let l : Fin T := ⟨T-1,by omega⟩
      exact ⟨c l,c l + 1,lt_add_one _,fun i =>
        ⟨fun _ => hc.monotone (show i.val ≤ T-1 by omega),fun hi => by omega⟩⟩

private theorem prefixSum (j : Fin (T+1)) :
    (∑ i : Fin T, if i.val < j.val then (1 : ℝ) else 0) = j.val := by
  rw [sum_boole]
  by_cases h : j.val < T
  · have eq : univ.filter (fun i : Fin T => i.val < j.val) = Iio (⟨j.val,h⟩ : Fin T) := by
      ext i
      simp [Fin.lt_def]
    rw [eq, Fin.card_Iio]
  · have eq : univ.filter (fun i : Fin T => i.val < j.val) = univ := by
      ext i
      simp [show i.val < j.val by omega]
    rw [eq,card_fin,show j.val = T by omega]

/-- Each of the T+1 constants is optimal throughout some open interval. -/
theorem plateau (hc : StrictMono c) (j : Fin (T+1)) :
    ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Ioo a b, ∀ v : ℝ,
    cost (fun _ => (1 : ℝ)) c x j.val + ‖(j.val : ℝ)-v‖^2/2 ≤
    cost (fun _ => (1 : ℝ)) c x v := by
  obtain ⟨a,b,hab,h⟩ := gap hc j
  refine ⟨a+j.val,b+j.val,add_lt_add_left hab _,fun x hx v => ?_⟩
  apply optimal (p := fun i => if i.val < j.val then 1 else 0)
  constructor
  · simpa [synth] using (prefixSum j).symm
  · intro i
    rw [Real.inner_apply, one_mul]
    by_cases hi : i.val < j.val
    · have pos : 0 ≤ x - j.val - c i := by linarith [hx.1, (h i).1 hi]
      simp [hi,fits,max_eq_right pos]
    · have neg : x - j.val - c i ≤ 0 := by linarith [hx.2, (h i).2 (le_of_not_gt hi)]
      simp [hi,fits,max_eq_left neg]

def law (c : Fin T → ℝ) : Fin T ⊕ Fin (T+1) → ℝ → ℝ
  | .inl i => fun x => x - c i
  | .inr j => fun _ => j.val

theorem scalar_count (hc : StrictMono c) :
    Function.Injective (law c) ∧ Fintype.card (Fin T ⊕ Fin (T+1)) = 2*T+1 := by
  refine ⟨?_,by simp; omega⟩
  rintro (i|j) (k|l) h
  · exact congrArg Sum.inl (distinct_ramps c hc.injective h)
  · have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [law] at h₀ h₁
    exfalso; linarith
  · have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [law] at h₀ h₁
    exfalso; linarith
  · exact congrArg Sum.inr (Fin.ext (by exact_mod_cast (show (j.val : ℝ) = l.val from congrFun h 0)))

/-- Every input is covered, including all knots and the two tails. -/
theorem scalar_cover (c : Fin T → ℝ) (x : ℝ) :
    ∃ k, ∀ v, cost (fun _ => (1 : ℝ)) c x (law c k x) ≤ cost (fun _ => (1 : ℝ)) c x v := by
  obtain ⟨u,p,h⟩ := exists_cert (fun _ => (1 : ℝ)) c x
  suffices ∃ k, law c k x = u by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun v => by rw [hk]; exact (le_add_of_nonneg_right (by positivity)).trans (optimal h v)⟩
  by_cases tie : ∃ i, x - u = c i
  · obtain ⟨i,hi⟩ := tie
    exact ⟨.inl i,by simp only [law]; linarith⟩
  push Not at tie
  let s := univ.filter (fun i => c i < x-u)
  have hs : s.card ≤ T := by simpa using card_le_univ s
  refine ⟨.inr ⟨s.card, Nat.lt_succ_of_le hs⟩,?_⟩
  change (s.card : ℝ) = u
  rw [h.1]
  unfold s
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  have eq := (h.2 i).2.2
  rw [Real.inner_apply,one_mul] at eq
  simp only [smul_eq_mul,mul_one]
  rcases lt_or_gt_of_ne (tie i) with hi|hi
  · rw [ite_eq_right (not_lt.mpr hi.le)]
    rw [max_eq_left (sub_nonpos.mpr hi.le)] at eq
    exact ((mul_eq_zero.mp eq.symm).resolve_right (sub_ne_zero.mpr hi.ne)).symm
  · rw [ite_eq_left hi]
    rw [max_eq_right (sub_nonneg.mpr hi.le)] at eq
    exact mul_right_cancel₀ (sub_ne_zero.mpr hi.ne') ((one_mul _).trans eq)

end ControlSolutions.Hinges
