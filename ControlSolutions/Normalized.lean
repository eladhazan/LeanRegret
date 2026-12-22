module

public import LeanControl.DiagonalDecay
public import ControlSolutions.Origin

/-! Exercise 2.2. The eigenbasis is supplied explicitly, allowing conjugate pairs. -/
@[expose] public section
noncomputable section

namespace ControlSolutions.Normalized
open Filter Topology ControlSolutions.Origin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] {A : E →L[ℝ] E} {e : E}

theorem fixed_iff : step A e = e ↔ A e = ‖e‖ • e := by
  by_cases h : e = 0
  · simp [h, step]
  exact inv_smul_eq_iff₀ (norm_ne_zero_iff.mpr h)

theorem global_impossible (he : e ≠ 0) :
    ¬ ∀ x : E, Tendsto (fun n : ℕ => (step A)^[n] x) atTop (𝓝 e) := by
  intro h
  have hz : Function.IsFixedPt (step A) 0 := by simp [Function.IsFixedPt, step]
  exact he (tendsto_nhds_unique (h 0)
    (tendsto_const_nhds.congr (fun n => (hz.iterate n).symm)))

structure Frame (A : E →L[ℝ] E) (e : E) (ι : Type*) [Fintype ι] where
  fixed : A e = ‖e‖ • e
  p : E →L[ℝ] ℝ
  c : ι → E →L[ℝ] ℂ
  L : (ι → ℂ) →L[ℝ] E
  ratio : ι → ℂ
  pe : p e = 1
  ce : ∀ i, c i e = 0
  active : ∀ i, ∃ v, c i v ≠ 0
  left : ∀ x, p (A x) = ‖e‖ * p x
  diag : ∀ i x, c i (A x) = (‖e‖ : ℂ) * ratio i * c i x
  basis : ∀ x, x = p x • e + L (fun i => c i x)

namespace Frame
variable (D : Frame A e ι)
def coord (x : E) (i : ι) : ℂ := D.c i x / (D.p x : ℂ)

include D in
theorem nonzero : e ≠ 0 := by
  intro h
  have := D.pe
  simp [h] at this

theorem nearby : ∀ᶠ x in 𝓝 e, 0 < D.p x :=
  (D.p.continuous.tendsto e).eventually (lt_mem_nhds (by simp [D.pe]))

theorem coord_zero : Tendsto D.coord (𝓝 e) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := ((D.c i).continuous.tendsto e).div
    (Complex.continuous_ofReal.tendsto _ |>.comp (D.p.continuous.tendsto e))
    (by simp [D.pe])
  simpa [D.ce, Function.comp_def, coord] using! h

theorem pos {x : E} (hx : 0 < D.p x) : 0 < D.p (step A x) := by
  have he := norm_pos_iff.mpr D.nonzero
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by intro h; simp [h] at hx)
  rw [step, map_smul, D.left, smul_eq_mul]
  positivity

theorem orbit {x : E} (hx : 0 < D.p x) (n : ℕ) :
    0 < D.p ((step A)^[n] x) ∧
    ∀ i, D.coord ((step A)^[n] x) i = D.ratio i ^ n * D.coord x i := by
  induction n with
  | zero => exact ⟨hx, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨D.pos ih.1, fun i => ?_⟩
    rw [pow_succ', mul_assoc, ← ih.2 i]
    generalize hy : (step A)^[n] x = y
    have hp := ih.1
    rw [hy] at hp
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro h; simp [h] at hp)
    have he := norm_ne_zero_iff.mpr D.nonzero
    have h1 : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    have h2 : (‖e‖ : ℂ) ≠ 0 := by exact_mod_cast he
    have h3 : (D.p y : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [coord, step, map_smul, D.diag, D.left, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp

def readout (z : ι → ℂ) := step A (e + D.L z)

theorem recover {x : E} (hx : 0 < D.p x) : D.readout (D.coord x) = step A x := by
  have h : e + D.L (D.coord x) = (D.p x)⁻¹ • x := by
    have hz : D.coord x = (D.p x)⁻¹ • (fun i => D.c i x) := by
      ext i : 1
      simp [coord, Complex.real_smul, div_eq_mul_inv, mul_comm]
    rw [hz, map_smul]
    conv => rhs; arg 2; rw [D.basis x]
    rw [smul_add, inv_smul_smul₀ hx.ne']
  rw [readout, h, step, step, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx),
    map_smul, smul_smul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]

theorem readout_limit : Tendsto D.readout (𝓝 0) (𝓝 e) := by
  have h : Tendsto (fun z => e + D.L z) (𝓝 0) (𝓝 e) := by
    simpa using (D.L.continuous.tendsto 0).const_add e
  have hh : Tendsto D.readout (𝓝 0) (𝓝 (step A e)) :=
    (h.norm.inv₀ (norm_ne_zero_iff.mpr D.nonzero)).smul ((A.continuous.tendsto e).comp h)
  rwa [fixed_iff.mpr D.fixed] at hh


theorem excite (i : ι) {P : E → Prop} (h : ∀ᶠ x in 𝓝 e, P x) :
    ∃ x, P x ∧ 0 < D.p x ∧ 0 < ‖D.coord x i‖ := by
  obtain ⟨v,hv⟩ := D.active i
  have ht : Tendsto (fun t : ℝ => e + t • v) (𝓝[>] 0) (𝓝 e) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.smul (tendsto_const_nhds (x := v))).const_add e
  obtain ⟨t,⟨hh,hp⟩,ht'⟩ := ((ht.eventually (h.and D.nearby)).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨_,hh,hp,norm_pos_iff.mpr (div_ne_zero ?_ ?_)⟩
  · rw [map_add, D.ce, zero_add, map_smul]
    exact smul_ne_zero ht'.ne' hv
  · exact_mod_cast hp.ne'


theorem stable_iff : Stable (step A) e ↔ ∀ i, ‖D.ratio i‖ ≤ 1 := by
  constructor
  · intro hs i
    by_contra! hi
    obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp D.coord_zero 1 zero_lt_one)
    obtain ⟨x,hx,hp,hc⟩ := D.excite i (hs δ hδ)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / ‖D.coord x i‖) hi
    have h := small (hx n)
    rw [dist_zero_right] at h
    have hh := (norm_le_pi_norm _ i).trans_lt h
    rw [(D.orbit hp n).2, norm_mul, norm_pow] at hh
    exact hh.not_ge ((div_lt_iff₀ hc).mp hn).le
  · intro h ε hε
    obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp D.readout_limit ε hε)
    filter_upwards [D.nearby, Metric.tendsto_nhds.mp D.coord_zero δ hδ,
      Metric.ball_mem_nhds e hε] with x hp hx he
    rintro (_ | n)
    · exact he
    rw [Function.iterate_succ_apply', ← D.recover (D.orbit hp n).1]
    apply small
    rw [dist_zero_right, pi_norm_lt_iff hδ] at hx ⊢
    intro i
    rw [(D.orbit hp n).2, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (h i))) (hx i)

theorem attractive_iff : Attractive (step A) e ↔ ∀ i, ‖D.ratio i‖ < 1 := by
  constructor
  · intro ha i
    by_contra! hi
    obtain ⟨x,hx,hp,hc⟩ := D.excite i ha
    have h := tendsto_pi_nhds.mp (D.coord_zero.comp hx) i
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h _ hc).exists
    change dist (D.coord ((step A)^[n] x) i) 0 < _ at hn
    rw [dist_zero_right, (D.orbit hp n).2, norm_mul, norm_pow] at hn
    exact hn.not_ge (le_mul_of_one_le_left hc.le (one_le_pow₀ hi))
  · intro h
    filter_upwards [D.nearby] with x hp
    have hz : Tendsto (fun n => D.coord ((step A)^[n] x)) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simp only [fun n => (D.orbit hp n).2 i, Pi.zero_apply]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h i)).mul_const (D.coord x i)
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact (D.readout_limit.comp hz).congr fun n =>
      (D.recover (D.orbit hp n).1).trans (Function.iterate_succ_apply' _ n x).symm

end Frame
end ControlSolutions.Normalized

