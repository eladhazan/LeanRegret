module

public import LeanControl.DiagonalDecay

/-! Exercise 2.2. Stability and attraction of the origin for the normalized linear map. -/

@[expose] public section

namespace ControlSolutions.Origin
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def step (A : E →L[ℝ] E) (x : E) := ‖x‖⁻¹ • A x

def Stable (f : E → E) (e : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 e, ∀ n : ℕ, dist (f^[n] x) e < ε

def Attractive (f : E → E) (e : E) : Prop :=
  ∀ᶠ x in 𝓝 e, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 e)

variable {A : E →L[ℝ] E}

theorem fixed (A : E →L[ℝ] E) : step A 0 = 0 := by simp [step]

theorem global_zero :
    Stable (step (0 : E →L[ℝ] E)) 0 ∧ Attractive (step (0 : E →L[ℝ] E)) 0 ∧
    ∀ x : E, Tendsto (fun n : ℕ => (step (0 : E →L[ℝ] E))^[n] x) atTop (𝓝 0) := by
  have hit (n : ℕ) (x : E) : (step (0 : E →L[ℝ] E))^[n+1] x = 0 := by
    rw [Function.iterate_succ_apply']
    simp [step]
  have lim (x : E) : Tendsto (fun n : ℕ => (step (0 : E →L[ℝ] E))^[n] x) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [hit]
    exact tendsto_const_nhds
  refine ⟨?_, Eventually.of_forall lim, lim⟩
  intro ε he
  refine Metric.eventually_nhds_iff.mpr ⟨ε, he, ?_⟩
  rintro x hx (_|n)
  · exact hx
  · simpa only [hit, dist_self] using he

private theorem small {P : E → Prop} (h : ∀ᶠ x in 𝓝 (0 : E), P x) (v : E) :
    ∃ t : ℝ, 0 < t ∧ P (t • v) := by
  have lim : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : E)) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (pos.and (lim.eventually h)).exists

/-- The first iterate is constant on positive rays. -/
theorem positive_scale (A : E →L[ℝ] E) (v : E) {t : ℝ} (ht : 0 < t) :
    step A (t • v) = step A v := by
  rw [step, step, norm_smul, Real.norm_of_nonneg ht.le, map_smul, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

theorem unstable (hA : A ≠ 0) : ¬ Stable (step A) 0 := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hA
  change A v ≠ 0 at hv
  have vn : v ≠ 0 := fun h => hv (h ▸ map_zero A)
  have hn : step A v ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr vn)) hv
  intro h
  obtain ⟨t, ht, hs⟩ := small (h _ (dist_pos.mpr hn)) v
  have hh := hs 1
  rw [Function.iterate_one, positive_scale A v ht] at hh
  exact lt_irrefl _ hh

/-- A nonzero left eigencoordinate cannot converge to zero along an orbit converging
to zero. Once the orbit lies inside the eigenvalue modulus it can only grow. -/
theorem no_decay {φ : E →L[ℝ] ℂ} {μ : ℂ} (hm : μ ≠ 0)
    (eig : ∀ x, φ (A x) = μ * φ x) {x : E} (hx : φ x ≠ 0) :
    ¬ Tendsto (fun n : ℕ => (step A)^[n] x) atTop (𝓝 0) := by
  let y := fun n : ℕ => (step A)^[n] x
  have recn (n : ℕ) : φ (y (n+1)) = ‖y n‖⁻¹ • (μ * φ (y n)) := by
    unfold y
    rw [Function.iterate_succ_apply', step, map_smul, eig]
  have nz (n : ℕ) : φ (y n) ≠ 0 := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      have hy : y n ≠ 0 := fun h => ih (h ▸ map_zero φ)
      rw [recn]
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy)) (mul_ne_zero hm ih)
  intro h
  change Tendsto y atTop (𝓝 0) at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.norm.eventually_lt_const
    (show ‖(0:E)‖ < ‖μ‖ by simpa using norm_pos_iff.mpr hm))
  have low (n : ℕ) (hn : N ≤ n) : ‖φ (y N)‖ ≤ ‖φ (y n)‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hy : y n ≠ 0 := fun h => nz n (h ▸ map_zero φ)
      rw [recn, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, ← mul_assoc]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_inv_mul₀ (norm_pos_iff.mpr hy)).2 (hN n hn).le))
  have lim : Tendsto (fun n => ‖φ (y n)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((φ.continuous.tendsto 0).comp h).norm
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop N).and
    (lim.eventually_lt_const (norm_pos_iff.mpr (nz N)))).exists
  exact (low n hn).not_gt lt

theorem not_attractive {φ : E →L[ℝ] ℂ} {μ : ℂ} (hp : φ ≠ 0) (hm : μ ≠ 0)
    (eig : ∀ x, φ (A x) = μ * φ x) : ¬ Attractive (step A) 0 := by
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hp
  change φ v ≠ 0 at hv
  intro h
  obtain ⟨t,ht,hs⟩ := small h v
  exact no_decay hm eig (x := t • v) (by rw [map_smul]; exact smul_ne_zero ht.ne' hv) hs

end ControlSolutions.Origin
