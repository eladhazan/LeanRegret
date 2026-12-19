module

public import LeanOCO.Chapter12.WeakMean
public import LeanOCO.Chapter12.Refresh
public import LeanOCO.Chapter12.Boost

/-!
# Algorithm 37 with independent copies

Section 12.2.2. Each copy draws a whole random tape, with arbitrary
probability law ν. The contexts, losses and comparator are fixed. We
assume integrability of the losses whose expectations are used.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open Finset MeasureTheory LeanOCO.Chapter02 LeanOCO.Chapter07
open scoped NNReal

variable {S : Type*} {N T : ℕ}
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : ℕ → S → Learner A E} {K : Set E} {c : E}
variable {γ D L R β : ℝ} {H : Set (A → E)} {h : A → E}
variable {F : ℕ → E → ℝ} {g : ℕ → E → E}

/-- The cascade only reads the first N copies. -/
def copies (W : ℕ → S → Learner A E) (ω : Fin N → S) (j : ℕ) : Learner A E :=
  if hj : j < N then W j (ω ⟨j,hj⟩) else fun _ _ _ => 0

/-- Replacing tape i leaves the entire feedback stream at that stage fixed. -/
theorem unchanged (W : ℕ → S → Learner A E) (a : ℕ → A) (c : E) (γ B : ℝ)
    (g : ℕ → E → E) (ω : Fin N → S) (i : Fin N) (s : S) {j : ℕ} (hj : j ≤ i.val) :
    cascade (copies W (Function.update ω i s)) a c γ B g j =
      cascade (copies W ω) a c γ B g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < i.val := hj
    have hjN := hj'.trans i.isLt
    have hne : (⟨j,hjN⟩ : Fin N) ≠ i := fun e => hj'.ne (congrArg Fin.val e)
    have hW : copies W (Function.update ω i s) j = copies W ω j := by
      simp only [copies, dite_eq_left hjN, Function.update_of_ne hne]
    simp only [cascade, hW, ih hj'.le]

variable [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

/-- Integrate the gap recurrence over one fresh copy. The gradient is
computed at the state immediately before this copy. -/
private theorem local_step (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (a : ℕ → A) (hh : h ∈ convexHull ℝ H)
    (i : Fin N) (ω : Fin N → S) :
    let x := fun (z : Fin N → S) => cascade (copies W z) a c γ (L*D) g
    let gap := fun j z => ∑ t ∈ range T, (F t (x z j t) - F t (h (a t)))
    Integrable (fun s => gap (i.val+1) (Function.update ω i s)) ν →
    (∫ s, gap (i.val+1) (Function.update ω i s) ∂ν) ≤
      (1 - fwWeight i.val) * gap i.val ω + fwWeight i.val * (L * D * R / γ) +
        T * (β / 2 * (D / γ)^2 * fwWeight i.val ^ 2) := by
  intro x gap hint
  let v t := g t (x ω i.val t)
  let w s := response (W i.val s) a (normalize (L*D) v)
  let lin s := ∑ t ∈ range T, inner ℝ (v t) (amplify c γ (w s t) - h (a t))
  let C := (T : ℝ) * (β / 2 * (D / γ)^2 * fwWeight i.val ^ 2)
  let b := (1 - fwWeight i.val) * gap i.val ω
  have hu (s : S) : gap (i.val+1) (Function.update ω i s) ≤ b + fwWeight i.val * lin s + C := by
    let z := Function.update ω i s
    have hfeas : ∀ j < N, ∀ a' g', ∀ t < T, response (copies W z j) a' g' t ∈ K := by
      intro j hj
      rw [copies, dite_eq_left hj]
      exact (hw j hj).feasible _
    have hs := cascade_gap hfeas hK hc hγ hd hb hm a h i.isLt
    have hcopy : copies W z i.val = W i.val s := by
      rw [copies, dite_eq_left i.isLt]
      exact congrArg (W i.val) (Function.update_self i s ω)
    have hx : cascade (copies W z) a c γ (L*D) g i.val = x ω i.val :=
      unchanged W a c γ _ g ω i s le_rfl
    dsimp only at hs
    rw [hx, hcopy] at hs
    exact hs
  have hlin : Integrable lin ν ∧ (∫ s, lin s ∂ν) ≤ L * D * R / γ :=
    (hw i.val i.isLt).scaled hγ hB hd a v (fun t ht => hm.bound t ht _) hh
  have hi := hlin.1.const_mul (fwWeight i.val)
  have hr : Integrable (fun s => b + fwWeight i.val * lin s) ν :=
    (integrable_const b).add hi
  have hr' : Integrable (fun s => b + fwWeight i.val * lin s + C) ν :=
    hr.add (integrable_const C)
  have hu' := integral_mono hint hr' hu
  rw [integral_add hr (integrable_const C), integral_add (integrable_const b) hi,
    integral_const_mul (fwWeight i.val) lin] at hu'
  simp only [integral_const, probReal_univ, one_smul] at hu'
  exact hu'.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hlin.2 (fwWeight_pos i.val).le)) le_rfl)

/-- Lemma 12.6 in expectation for independent copies. -/
theorem smooth_regret_mean (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) :
    let P := Measure.pi (fun _ : Fin N => ν)
    let gap := fun i (ω : Fin N → S) => ∑ t ∈ range T,
      (F t (cascade (copies W ω) a c γ (L*D) g i t) - F t (h (a t)))
    (∀ i ≤ N, Integrable (gap i) P) →
    (∫ ω, gap N ω ∂P) ≤ 2 * β * D^2 * T / (γ^2 * N) + L * D * R / γ := by
  intro P gap hint
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  refine gap_rate (T := T) (γ := γ) (D := D) hb hN
    (fun i => ∫ ω, gap i ω ∂P) (L*D*R/γ) ?_
  intro i hi
  let C := (T : ℝ) * (β / 2 * (D / γ)^2 * fwWeight i ^ 2)
  let b := fwWeight i * (L*D*R/γ)
  obtain ⟨hsec, hiter, he⟩ := refresh (ν := ν) (f := gap (i+1)) (⟨i,hi⟩ : Fin N)
    (hint (i+1) hi)
  have h₁ := (hint i hi.le).const_mul (1 - fwWeight i)
  have h₂ : Integrable (fun ω => (1 - fwWeight i) * gap i ω + b) P :=
    h₁.add (integrable_const b)
  have h₃ : Integrable (fun ω => (1 - fwWeight i) * gap i ω + b + C) P :=
    h₂.add (integrable_const C)
  refine he.le.trans ((integral_mono_ae hiter h₃ ?_).trans_eq ?_)
  · filter_upwards [hsec] with ω hω
    exact local_step hw hK hc hγ hB hd hb hm a hh ⟨i,hi⟩ ω hω
  · rw [integral_add h₂ (integrable_const C), integral_add h₁ (integrable_const b),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul, b, C]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {G : ℝ≥0} {f : ℕ → E → ℝ}
local notation "d" => (Module.finrank ℝ E : ℝ)

/-- Theorem 12.5 in expectation, with the same radius and constants. -/
theorem boost_book_mean (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ u ∈ H, ∀ x, u x ∈ K) :
    let δ := D * Real.sqrt d / (γ * Real.sqrt N)
    let proj := projection ⟨c,hc⟩ hcl hK
    let P := Measure.pi (fun _ : Fin N => ν)
    let F' := fun t => extension μ proj G δ (f t)
    let x := fun (ω : Fin N → S) => cascade (copies W ω) a c γ (2 * G * D) (feedback μ proj G δ f)
    let actual := fun ω => ∑ t ∈ range T, (f t (proj (x ω N t)) - f t (h (a t)))
    (∀ i ≤ N, Integrable (fun ω => ∑ t ∈ range T, (F' t (x ω i t) - F' t (h (a t)))) P) →
    Integrable actual P →
    (∫ ω, ∑ t ∈ range T, (f t (boost μ proj (copies W ω) a c γ D δ G f N t) -
      f t (h (a t))) ∂P) ≤
      6 * Real.sqrt d * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  intro δ proj P F' x actual hint ha
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hproj : ∀ x, IsProjection K x (proj x) := projection_spec ⟨c,hc⟩ hcl hK
  have hdim : 0 < d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hδ : 0 < δ := by unfold δ; positivity
  let gap ω := ∑ t ∈ range T, (F' t (x ω N t) - F' t (h (a t)))
  have hcomp (ω : Fin N → S) : actual ω ≤ gap ω + T * (2 * G * δ) := by
    have e : (T : ℝ) * (2 * G * δ) = ∑ _t ∈ range T, 2 * (G : ℝ) * δ := by
      rw [sum_const, card_range, nsmul_eq_mul]
    dsimp only [actual, gap]
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    have he := (abs_le.mp (extension_error_book μ hproj hδ (hl t ht')
      (hull_mem hK hH hh (a t)))).2
    dsimp only [F']
    linarith only [he, projection_le_extension μ hproj hK hδ (hf t ht') (hl t ht') (x ω N t)]
  have hs := smooth_regret_mean hw hK hc hγ (by positivity : 0 < 2 * (G : ℝ) * D)
    hd (by positivity) (extension_models μ hproj hK hδ hf hl) a hN hh hint
  have hg : Integrable gap P := hint N le_rfl
  have hg' : Integrable (fun ω => gap ω + (T : ℝ) * (2 * G * δ)) P :=
    hg.add (integrable_const _)
  have hb := integral_mono ha hg' hcomp
  rw [integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  refine hb.trans ?_
  exact (add_le_add hs (le_refl ((T : ℝ) * (2 * (G : ℝ) * δ)))).trans_eq
    (book_radius_cost hdim hD hγ hN G R T)

end LeanOCO.Chapter12.ProductLaw
