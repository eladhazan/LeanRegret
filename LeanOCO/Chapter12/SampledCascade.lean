module

public import LeanOCO.Chapter12.ScoreMeas

/-!
# Algorithm 37 with one stochastic first-order query per copy and round

Each copy has a tape of independent perturbations and its own learner seed.
The smooth upper and lower models still use the exact proxy gradient. The
learner receives only a normalized, bounded, unbiased estimate.
-/

@[expose] public section

namespace LeanOCO.Chapter12.ProductLaw

open Finset MeasureTheory LeanOCO.Chapter07

variable {A E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N T : ℕ} {W : ℕ → S → Learner A E} {K : Set E} {c : E}
variable {γ D L R β : ℝ} {H : Set (A → E)} {h : A → E}
variable {F : ℕ → E → ℝ} {g : ℕ → E → E} {Q : ℕ → E → E → E}

abbrev StageTape (T : ℕ) (E S : Type*) := (Fin T → E) × S

/-- At stage i, Q t x z is queried at the previous stage's point x,
with perturbation z. The response on round t only sees feedback before t. -/
noncomputable def sampledCascade (W : ℕ → S → Learner A E) (a : ℕ → A)
    (c : E) (γ B : ℝ) (Q : ℕ → E → E → E) (ω : Fin N → StageTape T E S) :
    ℕ → ℕ → E
  | 0 => fun _ => c
  | i + 1 =>
    let x := sampledCascade W a c γ B Q ω i
    if hi : i < N then
      let z := ω ⟨i,hi⟩
      let v := noisyStream (fun t => Q t (x t)) z.1
      fun t => x t + fwWeight i • (amplify c γ (response (W i z.2) a (normalize B v) t) - x t)
    else x

/-- All points queried by copy i are independent of its own tape. -/
theorem sampled_unchanged (W : ℕ → S → Learner A E) (a : ℕ → A) (c : E) (γ B : ℝ)
    (Q : ℕ → E → E → E) (ω : Fin N → StageTape T E S) (i : Fin N) (s : StageTape T E S)
    {j : ℕ} (hj : j ≤ i.val) :
    sampledCascade W a c γ B Q (Function.update ω i s) j =
      sampledCascade W a c γ B Q ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < i.val := hj
    have hjN := hj'.trans i.isLt
    have hne : (⟨j,hjN⟩ : Fin N) ≠ i := fun e => hj'.ne (congrArg Fin.val e)
    simp only [sampledCascade, dite_eq_left hjN, Function.update_of_ne hne, ih hj'.le]

variable [MeasurableSpace S] {ν : Measure S}

private theorem sampled_mem (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (a : ℕ → A) (B : ℝ) (Q : ℕ → E → E → E)
    (ω : Fin N → StageTape T E S) {t : ℕ} (ht : t < T) {i : ℕ} (hi : i ≤ N) :
    ∃ z ∈ K, sampledCascade W a c γ B Q ω i t = amplify c γ z := by
  induction i with
  | zero => exact ⟨c, hc, by simp [sampledCascade, amplify]⟩
  | succ i ih =>
    obtain ⟨z,hz,he⟩ := ih (Nat.le_of_succ_le hi)
    have hi' : i < N := hi
    let x := sampledCascade W a c γ B Q ω i
    let s := ω ⟨i,hi'⟩
    let v := noisyStream (fun j => Q j (x j)) s.1
    let w := response (W i s.2) a (normalize B v) t
    have hm : w ∈ K := (hw i hi').feasible s.2 _ _ _ ht
    refine ⟨_, hK hz hm (sub_nonneg.mpr (fwWeight_le_one i)) (fwWeight_pos i).le
      (by ring), ?_⟩
    simp only [sampledCascade, dite_eq_left hi']
    change sampledCascade W a c γ B Q ω i t +
      fwWeight i • (amplify c γ w - sampledCascade W a c γ B Q ω i t) = _
    rw [he]
    unfold amplify
    module

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ρ : Measure E} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]

/-- Distribution of one copy's noise stream and independent learner seed. -/
noncomputable def stageLaw (T : ℕ) (ρ : Measure E) (ν : Measure S) :
    Measure (StageTape T E S) :=
  (Measure.pi (fun _ : Fin T => ρ)).prod ν

instance stageLaw_prob : IsProbabilityMeasure (stageLaw T ρ ν) := by
  unfold stageLaw
  infer_instance

/-- The expected gap at a stage, integrating only over the fresh tape.
The exact gradient enters the smoothness step. The weak guarantee applies
to the sampled scores by conditioning on the perturbations. -/
private theorem sampled_step (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hmw : ∀ i < N, LearnerMeasurable (W i) T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (hq : ∀ t < T, ∀ x z, ‖Q t x z‖ ≤ L)
    (hmq : ∀ t < T, ∀ x, Measurable (Q t x))
    (hu : ∀ t < T, ∀ x u, (∫ z, inner ℝ (Q t x z) u ∂ρ) = inner ℝ (g t x) u)
    (a : ℕ → A) (hh : h ∈ convexHull ℝ H) (i : Fin N) (ω : Fin N → StageTape T E S) :
    let x := fun (z : Fin N → StageTape T E S) => sampledCascade W a c γ (L*D) Q z
    let gap := fun j (z : Fin N → StageTape T E S) =>
      ∑ t ∈ range T, (F t (x z j t) - F t (h (a t)))
    Integrable (fun s => gap (i.val+1) (Function.update ω i s)) (stageLaw T ρ ν) →
    (∫ s, gap (i.val+1) (Function.update ω i s) ∂stageLaw T ρ ν) ≤
      (1 - fwWeight i.val) * gap i.val ω + fwWeight i.val * (L * D * R / γ) +
        T * (β / 2 * (D / γ)^2 * fwWeight i.val ^ 2) := by
  intro x gap hint
  let y := x ω i.val
  let v t := Q t (y t)
  let w (s : StageTape T E S) :=
    response (W i.val s.2) a (normalize (L*D) (noisyStream v s.1))
  let lin (s : StageTape T E S) := ∑ t ∈ range T,
    inner ℝ (g t (y t)) (amplify c γ (w s t) - h (a t))
  let C := (T : ℝ) * (β / 2 * (D / γ)^2 * fwWeight i.val ^ 2)
  let b := (1 - fwWeight i.val) * gap i.val ω
  have hlin : Integrable lin (stageLaw T ρ ν) ∧
      (∫ s, lin s ∂stageLaw T ρ ν) ≤ L * D * R / γ := by
    have hmv : ∀ t < T, Measurable (v t) := fun t ht => hmq t ht _
    refine sampled_scaled (ρ := ρ) (hw i.val i.isLt) hγ hB hd a v (fun t => g t (y t))
      (fun t ht => hq t ht _) (fun t ht => hu t ht _) hh ?_ ?_
    · intro t ht
      exact score_integrable (ρ := ρ) (hw i.val i.isLt) (hmw i.val i.isLt) hγ hc hd a
        (L*D) v hmv ht (h (a t)) (fun _ => g t (y t)) measurable_const (fun _ => hm.bound t ht _)
    · intro t ht
      refine score_integrable (ρ := ρ) (hw i.val i.isLt) (hmw i.val i.isLt) hγ hc hd a
        (L*D) v hmv ht (h (a t)) (fun ξ => noisyStream v ξ t) ?_ (L := L) ?_
      · simp only [noisyStream, dite_eq_left ht]
        exact (hmv t ht).comp (measurable_pi_apply (X := fun _ : Fin T => E) ⟨t,ht⟩)
      · intro ξ
        rw [noisyStream, dite_eq_left ht]
        exact hq t ht _ _
  have hstep (s : StageTape T E S) :
      gap (i.val+1) (Function.update ω i s) ≤ b + fwWeight i.val * lin s + C := by
    have hdist (t : ℕ) (ht : t < T) : ‖amplify c γ (w s t) - y t‖ ≤ D / γ := by
      obtain ⟨z,hz,he⟩ := sampled_mem hw hK hc a (L*D) Q ω ht i.isLt.le
      change y t = _ at he
      have hw' : w s t ∈ K := (hw i.val i.isLt).feasible s.2 _ _ _ ht
      rw [he, amplify, amplify, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hd _ hw' _ hz) (by positivity)
    let c' := β / 2 * (D / γ)^2 * fwWeight i.val ^ 2
    refine le_trans (b := ∑ t ∈ range T,
      ((1 - fwWeight i.val) * (F t (y t) - F t (h (a t))) +
        fwWeight i.val * inner ℝ (g t (y t)) (amplify c γ (w s t) - h (a t)) + c')) ?_ ?_
    · refine sum_le_sum (fun t ht => ?_)
      have ht' := mem_range.mp ht
      have he : x (Function.update ω i s) (i.val+1) t =
          y t + fwWeight i.val • (amplify c γ (w s t) - y t) := by
        unfold x
        simp only [sampledCascade, dite_eq_left i.isLt, sampled_unchanged W a c γ (L*D) Q ω i s le_rfl, Function.update_self]
        rfl
      rw [he]
      exact round_bound hm hb ht' (hdist t ht') (fwWeight_pos i.val).le
    · apply le_of_eq
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hi := hlin.1.const_mul (fwWeight i.val)
  have hr : Integrable (fun s => b + fwWeight i.val * lin s) (stageLaw T ρ ν) :=
    (integrable_const b).add hi
  have hr' : Integrable (fun s => b + fwWeight i.val * lin s + C) (stageLaw T ρ ν) :=
    hr.add (integrable_const C)
  have hu' := integral_mono hint hr' hstep
  rw [integral_add hr (integrable_const C), integral_add (integrable_const b) hi,
    integral_const_mul (fwWeight i.val) lin] at hu'
  simp only [integral_const, probReal_univ, one_smul] at hu'
  exact hu'.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hlin.2 (fwWeight_pos i.val).le)) le_rfl)

/-- Lemma 12.6 for bounded stochastic gradients. Independent perturbations
and learner seeds give the very same recurrence for expected proxy gaps. -/
theorem sampled_smooth (hw : ∀ i < N, IsWeakInMean (W i) ν K c H γ R T)
    (hmw : ∀ i < N, LearnerMeasurable (W i) T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (hq : ∀ t < T, ∀ x z, ‖Q t x z‖ ≤ L)
    (hmq : ∀ t < T, ∀ x, Measurable (Q t x))
    (hu : ∀ t < T, ∀ x u, (∫ z, inner ℝ (Q t x z) u ∂ρ) = inner ℝ (g t x) u)
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) :
    let P := Measure.pi (fun _ : Fin N => stageLaw T ρ ν)
    let gap := fun i (ω : Fin N → StageTape T E S) => ∑ t ∈ range T,
      (F t (sampledCascade W a c γ (L*D) Q ω i t) - F t (h (a t)))
    (∀ i ≤ N, Integrable (gap i) P) →
    (∫ ω, gap N ω ∂P) ≤ 2 * β * D^2 * T / (γ^2 * N) + L * D * R / γ := by
  intro P gap hint
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  refine gap_rate (T := T) (γ := γ) (D := D) hb hN
    (fun i => ∫ ω, gap i ω ∂P) (L*D*R/γ) ?_
  intro i hi
  let C := (T : ℝ) * (β / 2 * (D / γ)^2 * fwWeight i ^ 2)
  let b := fwWeight i * (L*D*R/γ)
  obtain ⟨hsec, hiter, he⟩ := refresh (ν := stageLaw T ρ ν) (f := gap (i+1)) (⟨i,hi⟩ : Fin N)
    (hint (i+1) hi)
  have h₁ := (hint i hi.le).const_mul (1 - fwWeight i)
  have h₂ : Integrable (fun ω => (1 - fwWeight i) * gap i ω + b) P :=
    h₁.add (integrable_const b)
  have h₃ : Integrable (fun ω => (1 - fwWeight i) * gap i ω + b + C) P :=
    h₂.add (integrable_const C)
  refine he.le.trans ((integral_mono_ae hiter h₃ ?_).trans_eq ?_)
  · filter_upwards [hsec] with ω hω
    exact sampled_step hw hmw hK hc hγ hB hd hb hm hq hmq hu a hh ⟨i,hi⟩ ω hω
  · rw [integral_add h₂ (integrable_const C), integral_add h₁ (integrable_const b),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul, b, C]

end LeanOCO.Chapter12.ProductLaw
