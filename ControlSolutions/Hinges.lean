module

public import LeanControl.DiagonalDecay
public import Mathlib.Analysis.Convex.Function

/-! Exercise 6.2. A hinge penalty produces a control law with a convex
affine cover indexed by three states per constraint. No full rank assumption. -/

@[expose] public section
noncomputable section
namespace ControlSolutions.Hinges
open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] (a : ι → E) (c : ι → ℝ)

def cost (x u : E) := ‖u‖^2/2 + ∑ i, max 0 (⟪a i,x-u⟫ - c i)

def synth (p : ι → ℝ) : E := ∑ i, p i • a i

def dual (x : E) (p : ι → ℝ) :=
  (∑ i, p i * (⟪a i,x⟫ - c i)) - ‖synth a p‖^2/2

def fits (p r : ℝ) := 0 ≤ p ∧ p ≤ 1 ∧ max 0 r = p * r

def cert (x u : E) (p : ι → ℝ) :=
  u = synth a p ∧ ∀ i, fits (p i) (⟪a i,x-u⟫ - c i)

variable {a c} {x u : E} {p : ι → ℝ}

theorem optimal (h : cert a c x u p) (v : E) :
    cost a c x u + ‖u-v‖^2 / 2 ≤ cost a c x v := by
  have hs : (∑ i, max 0 (⟪a i,x-u⟫ - c i)) + ⟪u,u-v⟫ ≤
      ∑ i, max 0 (⟪a i,x-v⟫ - c i) := by
    have eq : ⟪u,u-v⟫ = ∑ i, p i * ⟪a i,u-v⟫ := by
      rw [congrArg (fun z => ⟪z,u-v⟫) h.1]
      simp only [synth, sum_inner, real_inner_smul_left]
    rw [eq, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    obtain ⟨h₀,h₁,h₂⟩ := h.2 i
    rw [h₂, ← mul_add, show ⟪a i,x-u⟫ - c i + ⟪a i,u-v⟫ = ⟪a i,x-v⟫ - c i by
      simp only [inner_sub_right]; ring]
    rcases le_total 0 (⟪a i,x-v⟫ - c i) with hh|hh
    · exact (mul_le_of_le_one_left hh h₁).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos h₀ hh).trans (le_max_left _ _)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hs
  unfold cost
  rw [norm_sub_sq_real]
  linarith

private theorem slope {p r b : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ p+t → p+t ≤ 1 → t*r ≤ t^2*b) : fits p r := by
  refine ⟨h₀,h₁,?_⟩
  rcases lt_trichotomy r 0 with hr|hr|hr
  · rw [max_eq_left hr.le]
    by_cases hp : p = 0
    · simp [hp]
    let t := min p (-r / (b+1))
    have ht : 0 < t := lt_min (lt_of_le_of_ne h₀ (Ne.symm hp)) (div_pos (neg_pos.mpr hr) (by positivity))
    have hm : t ≤ p := min_le_left _ _
    have hm' : t*(b+1) ≤ -r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [h (-t) (by linarith) (by linarith), mul_le_mul_of_nonneg_left hm' ht.le]
  · simp [hr]
  · rw [max_eq_right hr.le]
    by_cases hp : p = 1
    · simp [hp]
    let t := min (1-p) (r / (b+1))
    have ht : 0 < t := lt_min (sub_pos.mpr (lt_of_le_of_ne h₁ hp)) (by positivity)
    have hm : t ≤ 1-p := min_le_left _ _
    have hm' : t*(b+1) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [h t (by linarith) (by linarith), mul_le_mul_of_nonneg_left hm' ht.le]

theorem exists_cert (a : ι → E) (c : ι → ℝ) (x : E) :
    ∃ u p, cert a c x u p := by
  classical
  have hc : Continuous (dual a c x) := by
    unfold dual synth
    fun_prop
  have ne : (Set.Icc (0 : ι → ℝ) 1).Nonempty :=
    ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMaxOn ne hc.continuousOn
  refine ⟨synth a p,p,rfl,fun i => slope (hp.1 i) (hp.2 i)
    (show 0 ≤ ‖a i‖^2/2 by positivity) ?_⟩
  intro t h₀ h₁
  have hi : p + Pi.single i t ∈ Set.Icc (0 : ι → ℝ) 1 := by
    constructor <;> intro j
    · by_cases hij : j = i
      · simpa [hij] using h₀
      · simpa [Pi.single_apply, hij] using hp.1 j
    · by_cases hij : j = i
      · simpa [hij] using h₁
      · simpa [Pi.single_apply, hij] using hp.2 j
  have hd : dual a c x (p + Pi.single i t) ≤ dual a c x p := hm hi
  have eq : synth a (p + Pi.single i t) = synth a p + t • a i := by
    simp [synth,add_smul,sum_add_distrib, Pi.single_apply, ite_smul]
  unfold dual at hd
  rw [eq,norm_add_sq_real, real_inner_smul_right,real_inner_comm (a i),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hd
  simp only [Pi.add_apply,add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at hd
  rw [inner_sub_right]
  linarith


/-- Inactive, tied and active constraints. Using weak inequalities lets
adjacent regions share their common face. -/
def tag (k : Fin 3) (p r : ℝ) : Prop :=
  if k = 0 then p = 0 ∧ r ≤ 0 else
  if k = 1 then 0 ≤ p ∧ p ≤ 1 ∧ r = 0 else p = 1 ∧ 0 ≤ r

theorem has_tag {p r : ℝ} (h : fits p r) : ∃ k, tag k p r := by
  obtain ⟨h₀,h₁,he⟩ := h
  rcases lt_trichotomy r 0 with hr|hr|hr
  · rw [max_eq_left hr.le] at he
    exact ⟨0,(mul_eq_zero.mp he.symm).resolve_right hr.ne,hr.le⟩
  · exact ⟨1,h₀,h₁,hr⟩
  · rw [max_eq_right hr.le] at he
    exact ⟨2,mul_right_cancel₀ hr.ne' (he.symm.trans (one_mul r).symm),hr.le⟩

theorem tag_fits {k : Fin 3} {p r : ℝ} (h : tag k p r) : fits p r := by
  unfold tag at h
  split_ifs at h
  · simp [fits,h.1,max_eq_left h.2]
  · simp [fits,h.1,h.2.1,h.2.2]
  · simp [fits,h.1,max_eq_right h.2]

theorem tag_mix {k : Fin 3} {p q r s b d : ℝ}
    (h : tag k p r) (j : tag k q s) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d = 1) :
    tag k (b*p+d*q) (b*r+d*s) := by
  unfold tag at *
  split_ifs at * with h₀ h₁
  · exact ⟨by rw [h.1,j.1];ring, add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb h.2)
      (mul_nonpos_of_nonneg_of_nonpos hd j.2)⟩
  · exact ⟨add_nonneg (mul_nonneg hb h.1) (mul_nonneg hd j.1),
      by nlinarith [mul_le_mul_of_nonneg_left h.2.1 hb, mul_le_mul_of_nonneg_left j.2.1 hd],
      by rw [h.2.2,j.2.2];ring⟩
  · exact ⟨by rw [h.1,j.1];linarith, add_nonneg (mul_nonneg hb h.2) (mul_nonneg hd j.2)⟩

/-- Each pattern defines a piece of the graph of the optimal policy. -/
def piece (a : ι → E) (c : ι → ℝ) (k : ι → Fin 3) : Set (E × E) :=
  {z | ∃ p, z.2 = synth a p ∧ ∀ i, tag (k i) (p i) (⟪a i,z.1-z.2⟫ - c i)}

theorem convex_graph (k : ι → Fin 3) : Convex ℝ (piece a c k) := by
  rintro z ⟨p,hp,h⟩ w ⟨q,hq,j⟩ b d hb hd hs
  refine ⟨b • p + d • q,?_,?_⟩
  · change b • z.2 + d • w.2 = _
    simp only [hp,hq,synth,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_smul,mul_smul,sum_add_distrib,smul_sum]
  · intro i
    change tag (k i) (b*p i+d*q i) (⟪a i,(b • z.1 + d • w.1)-(b • z.2 + d • w.2)⟫ - c i)
    convert tag_mix (h i) (j i) hb hd hs using 1
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    linear_combination c i * hs

theorem piece_cert {k : ι → Fin 3} (h : (x,u) ∈ piece a c k) : ∃ p, cert a c x u p := by
  obtain ⟨p,hp,hi⟩ := h
  exact ⟨p,hp,fun i => tag_fits (hi i)⟩

theorem cover (a : ι → E) (c : ι → ℝ) (x : E) :
    ∃ k u, (x,u) ∈ piece a c k := by
  obtain ⟨u,p,hu,h⟩ := exists_cert a c x
  choose k hk using fun i => has_tag (h i)
  exact ⟨k,u,p,hu,hk⟩

theorem count [DecidableEq ι] :
    Fintype.card (ι → Fin 3) = 3 ^ Fintype.card ι := by simp

theorem unique {k : ι → Fin 3} (h : (x,u) ∈ piece a c k) {v : E}
    (hv : cost a c x v ≤ cost a c x u) : u = v := by
  obtain ⟨p,hp⟩ := piece_cert h
  have hn : ‖u-v‖ = 0 := by nlinarith [optimal hp v]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)


/-- The graph on each piece has the affine interpolation property. -/
theorem affine_on {k : ι → Fin 3} {y v : E}
    (h : (x,u) ∈ piece a c k) (j : (y,v) ∈ piece a c k)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d = 1) (w : E) :
    cost a c (b • x + d • y) (b • u + d • v) ≤ cost a c (b • x + d • y) w := by
  obtain ⟨p,hp⟩ := piece_cert (show (b • x + d • y, b • u + d • v) ∈ piece a c k
    from convex_graph k h j hb hd hs)
  exact (le_add_of_nonneg_right (by positivity)).trans (optimal hp w)

variable (c : ι → ℝ)

def below (i : ι) : ℝ := ∑ j, if c j < c i then (1:ℝ) else 0

/-- For each threshold, an open interval of length one on which the
unique minimizer is x - c i. Distinct thresholds give distinct intercepts. -/
theorem ramp (i : ι) (x : ℝ)
    (hx : x ∈ Set.Ioo (c i + below c i) (c i + below c i + 1)) (v : ℝ) :
    cost (fun _ => (1 : ℝ)) c x (x-c i) + ‖(x-c i)-v‖^2/2 ≤
    cost (fun _ => (1 : ℝ)) c x v := by
  classical
  let r := x - c i - below c i
  have hr : 0 ≤ r ∧ r ≤ 1 := by unfold r; constructor <;> linarith [hx.1,hx.2]
  let p : ι → ℝ := fun j => (if c j < c i then 1 else 0) + (Pi.single i r : ι → ℝ) j
  apply optimal (p := p)
  constructor
  · simp only [synth,smul_eq_mul,mul_one,p,sum_add_distrib,Pi.single_apply,
      sum_ite_eq',mem_univ,ite_true]
    change x-c i = below c i + r
    unfold r
    ring
  · intro j
    rw [Real.inner_apply, one_mul, sub_sub_cancel]
    by_cases hj : j = i
    · subst j
      simp [p, fits, hr.1, hr.2]
    · simp only [p,Pi.single_eq_of_ne hj,add_zero]
      by_cases hc : c j < c i
      · simp [hc, fits, max_eq_right (sub_nonneg.mpr hc.le)]
      · simp [hc, fits, max_eq_left (sub_nonpos.mpr (le_of_not_gt hc))]

omit [Fintype ι] in
theorem distinct_ramps (hc : Function.Injective c) :
    Function.Injective (fun i => fun x : ℝ => x - c i) := by
  intro i j h
  apply hc
  simpa using congrFun h 0

end ControlSolutions.Hinges

