module

public import OptMLSolutions.Gradient

@[expose] public section

/-! # Exercise 4.3(c). Domains with unattained diameter

Take a diameter in the compact closure and restrict the resulting losses
back to K. A learner must play in K, while the comparator is an infimum.
-/

set_option autoImplicit false
noncomputable section
namespace OptMLSolutions.Diameter

open MeasureTheory LeanOCO.Chapter03 OptMLSolutions.Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {G : ℝ}

omit [InnerProductSpace ℝ E] in
/-- An optimum in the closure gives the exact infimum over the original set. -/
theorem closure_infimum (hne : K.Nonempty) {f : E → ℝ} (hf : Continuous f)
    {z : E} (hz : z ∈ closure K) (hmin : IsMinOn f (closure K) z) :
    sInf (f '' K) = f z := by
  have low : ∀ y ∈ f '' K, f z ≤ y := by
    rintro _ ⟨x,hx,rfl⟩
    exact hmin (subset_closure hx)
  refine le_antisymm ?_ (le_csInf (hne.image f) low)
  have h : K ⊆ {x | sInf (f '' K) ≤ f x} :=
    fun x hx => csInf_le ⟨f z, low⟩ ⟨x,hx,rfl⟩
  exact closure_minimal h (isClosed_le continuous_const hf) hz

/-- Total loss on the sign history, in the same reversed-list convention
as the interval game. Every decision lies in K. -/
def historyLoss (G D : ℝ) (b v : E) (A : List Bool → ↥K) : List Bool → ℝ
  | [] => 0
  | q :: s => signCost G q (axis D b v (A s)) + historyLoss G D b v A s

/-- The axis can be chosen before the learner and horizon. For every
randomized learner with integrable cumulative losses a fixed sign sequence
forces the same expected lower bound, without any closedness hypothesis. -/
theorem closure_regret [ProperSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hne : K.Nonempty) (hbd : Bornology.IsBounded K) (hD : 0 < Metric.diam K)
    (hG : 0 ≤ G) :
    ∃ b v : E, ‖v‖ = 1 ∧ ∀ (A : Ω → List Bool → ↥K) (T : ℕ),
      (∀ s : List Bool, s.length = T →
        Integrable (fun ω => historyLoss G (Metric.diam K) b v (A ω) s) P) →
      ∃ s : List Bool, s.length = T ∧
        Metric.diam K * G / 2 * (Real.sqrt T / Real.sqrt 3) ≤
        ∫ ω, historyLoss G (Metric.diam K) b v (A ω) s -
          sInf ((fun x => fixedLoss G s (axis (Metric.diam K) b v x)) '' K) ∂P := by
  have hc := hbd.isCompact_closure
  have hn : (closure K).Nonempty := hne.mono subset_closure
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hmax⟩ := (hc.prod hc).exists_isMaxOn
    (hn.prod hn) (continuous_fst.dist continuous_snd).continuousOn
  have hd (x : E) (hx : x ∈ closure K) (y : E) (hy : y ∈ closure K) :
      ‖x - y‖ ≤ Metric.diam K := by
    rw [← dist_eq_norm, ← Metric.diam_closure K]
    exact Metric.dist_le_diam_of_mem hc.isBounded hx hy
  have heq : ‖a - b‖ = Metric.diam K := by
    apply le_antisymm (hd a ha b hb)
    rw [← dist_eq_norm]
    exact Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
      hmax (show (x,y) ∈ closure K ×ˢ closure K from
        ⟨subset_closure hx,subset_closure hy⟩)
  obtain ⟨v,hv,hab⟩ := diameter_direction heq hD
  refine ⟨b,v,hv,?_⟩
  intro A T hi
  let A' : Ω → List Bool → ↥(closure K) :=
    fun ω s => ⟨(A ω s).val, subset_closure (A ω s).property⟩
  have eq (ω : Ω) (s : List Bool) :
      playerLoss G (onAxis ha hb hd hv hab (A' ω)) s =
        historyLoss G (Metric.diam K) b v (A ω) s := by
    induction s with
    | nil => rfl
    | cons q s ih =>
      rw [playerLoss, historyLoss, ih]
      rfl
  have hi' (s : List Bool) (hs : s.length = T) :
      Integrable (fun ω => intervalRegret G (onAxis ha hb hd hv hab (A' ω)) s) P := by
    simp only [intervalRegret, eq]
    exact (hi s hs).sub (integrable_const _)
  obtain ⟨s,hs,z,hz,hm,hr⟩ := diameter_regret ha hb hd hv hab hG A' T hi'
  refine ⟨s,hs,?_⟩
  have hcont : Continuous (fun x => fixedLoss G s (axis (Metric.diam K) b v x)) := by
    unfold fixedLoss axis
    exact continuous_const.mul
      ((continuous_const.inner (continuous_id.sub continuous_const)).sub continuous_const)
  rw [closure_infimum hne hcont hz hm]
  simpa only [eq] using hr

end OptMLSolutions.Diameter
