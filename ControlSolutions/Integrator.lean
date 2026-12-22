module

public import LeanControl.Stabilization
public import Mathlib.Analysis.Matrix.Spectrum

/-! Exercise 2.4. Reachability and real pole placement for the double integrator. -/

@[expose] public section

namespace ControlSolutions.Integrator

open Filter Topology Matrix LeanOptimization.OnlineControl.Stabilization
open scoped Matrix.Norms.Operator
noncomputable section

def step (d : ℝ) (s : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (s.1 + d * s.2, s.2 + u)

/-- The first input sets the final position and the second sets the final speed. -/
theorem reach {d : ℝ} (hd : 0 < d) (x v y w : ℝ) :
    let a := (y - x) / d - 2 * v
    step d (step d (x, v) a) (w - v - a) = (y, w) := by
  dsimp [step]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

def feedback (d c k₁ k₂ : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  step d s (-(k₁ * (s.1 - c) + k₂ * s.2))

theorem deadbeat {d : ℝ} (hd : 0 < d) (c : ℝ) (s : ℝ × ℝ) :
    feedback d c (1/d) 2 (feedback d c (1/d) 2 s) = (c, 0) := by
  apply Prod.ext <;> dsimp [feedback, step] <;> field_simp <;> ring

def closed (d k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, d; -k₁, 1-k₂]

def disc (d k₁ k₂ : ℝ) := k₂^2 - 4*d*k₁

def poles (d k₁ k₂ : ℝ) := spectrum ℂ ((closed d k₁ k₂).map Complex.ofRealHom)

theorem pole_iff (d k₁ k₂ : ℝ) (z : ℂ) :
    z ∈ poles d k₁ k₂ ↔ (2*z - 2 + k₂)^2 = ↑(disc d k₁ k₂) := by
  unfold poles
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one]
  simp [closed, disc]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

def realStable (d k₁ k₂ : ℝ) : Prop :=
  ∀ z ∈ poles d k₁ k₂, ∃ r : ℝ, z = ↑r ∧ -1 < r ∧ r < 1

theorem roots {d k₁ k₂ : ℝ} (hD : 0 ≤ disc d k₁ k₂) (z : ℂ) :
    z ∈ poles d k₁ k₂ ↔
      z = ↑((2 - k₂ + Real.sqrt (disc d k₁ k₂))/2) ∨
      z = ↑((2 - k₂ - Real.sqrt (disc d k₁ k₂))/2) := by
  have hs : (↑(Real.sqrt (disc d k₁ k₂)) : ℂ)^2 = ↑(disc d k₁ k₂) := by
    exact_mod_cast Real.sq_sqrt hD
  rw [pole_iff, ← hs, sq_eq_sq_iff_eq_or_eq_neg]
  push_cast
  constructor
  · rintro (h|h)
    · left; linear_combination h / 2
    · right; linear_combination h / 2
  · rintro (h|h)
    · left; linear_combination 2 * h
    · right; linear_combination 2 * h

/-- Necessary and sufficient gain conditions, including repeated poles. -/
theorem criterion (d k₁ k₂ : ℝ) :
    realStable d k₁ k₂ ↔
      0 ≤ disc d k₁ k₂ ∧ Real.sqrt (disc d k₁ k₂) < k₂ ∧
        k₂ + Real.sqrt (disc d k₁ k₂) < 4 := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := spectrum.nonempty ((closed d k₁ k₂).map Complex.ofRealHom)
    obtain ⟨r,rfl,_⟩ := h z hz
    have he : (2*r - 2 + k₂)^2 = disc d k₁ k₂ := by
      exact_mod_cast (pole_iff d k₁ k₂ _).mp hz
    have hn : 0 ≤ disc d k₁ k₂ := he ▸ sq_nonneg _
    obtain ⟨a,ha,_,hu⟩ := h _ ((roots hn _).mpr (.inl rfl))
    obtain ⟨b,hb,hl,_⟩ := h _ ((roots hn _).mpr (.inr rfl))
    exact ⟨hn, by linarith [Complex.ofReal_injective ha],
      by linarith [Complex.ofReal_injective hb]⟩
  · rintro ⟨hn,hu,hl⟩ z hz
    have hs := Real.sqrt_nonneg (disc d k₁ k₂)
    rcases (roots hn z).mp hz with h|h <;> exact ⟨_, h, by linarith, by linarith⟩

theorem deadbeat_poles {d : ℝ} (hd : 0 < d) :
    ∀ z ∈ poles d (1/d) 2, z = 0 := by
  intro z hz
  have h : disc d (1/d) 2 = 0 := by unfold disc; field_simp; ring
  rw [pole_iff, h] at hz
  simpa using hz

def err (c : ℝ) (s : ℝ × ℝ) : Fin 2 → ℝ := ![s.1 - c, s.2]

theorem update (d c k₁ k₂ : ℝ) (s : ℝ × ℝ) :
    err c (feedback d c k₁ k₂ s) = (closed d k₁ k₂) *ᵥ err c s := by
  ext i
  fin_cases i <;> simp [err, closed, feedback, step, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

/-- Power stability of the error dynamics gives convergence from every initial state. -/
theorem converge {d c k₁ k₂ : ℝ} (h : realStable d k₁ k₂) (s : ℕ → ℝ × ℝ)
    (dyn : ∀ t, s (t+1) = feedback d c k₁ k₂ (s t)) :
    Tendsto s atTop (𝓝 (c, 0)) := by
  let M := closed d k₁ k₂
  have hρ : rhoMatrix M < 1 := by
    obtain ⟨z,hz,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius (M.map Complex.ofRealHom)
    obtain ⟨r,rfl,hl,hu⟩ := h z hz
    rw [rhoMatrix, ← he, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one]
    change ‖(r : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨hl,hu⟩
  have ht := (rhoMatrix_lt_one_iff M).mp hρ
  have he (n : ℕ) : err c (s n) = (M ^ n) *ᵥ err c (s 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [dyn, update, ih, Matrix.mulVec_mulVec, pow_succ']
  have hcont : Continuous (fun N : Matrix (Fin 2) (Fin 2) ℝ => N *ᵥ err c (s 0)) :=
    continuous_id.matrix_mulVec continuous_const
  have lim : Tendsto (fun n => err c (s n)) atTop (𝓝 0) := by
    rw [funext he]
    simpa only [Function.comp_def, Matrix.zero_mulVec] using (hcont.tendsto _).comp ht
  have inv : Continuous (fun v : Fin 2 → ℝ => (v 0 + c, v 1)) := by fun_prop
  simpa [Function.comp_def, err] using (inv.tendsto _).comp lim

end
end ControlSolutions.Integrator
