module

public import LeanOptimization.OnlineControl.Quadratic

/-!
# Passing to the limit in the Riccati recursion

Monotone, pointwise bounded quadratic values give a limiting bilinear form
by polarization. To pass through the minimum, test the limiting gain in
the finite normal equations. The residual tends to zero in the dual
quadratic norm since the control space is finite-dimensional.
-/

@[expose] public section

namespace LeanOptimization.OnlineControl.Quadratic

open Filter Topology

noncomputable section

variable {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- Polarization recovers the off-diagonal limits from the quadratic values. -/
theorem form_limit {P : ℕ → Form X} (ps : ∀ n, PSD (P n))
    (mono : ∀ x, Monotone fun n => P n x x)
    (bound : ∀ x, BddAbove (Set.range fun n => P n x x)) :
    ∃ S : Form X, PSD S ∧ ∀ x y, Tendsto (fun n => P n x y) atTop (𝓝 (S x y)) := by
  let q (x : X) := ⨆ n, P n x x
  have diag (x : X) : Tendsto (fun n => P n x x) atTop (𝓝 (q x)) :=
    tendsto_atTop_ciSup (mono x) (bound x)
  let s (x y : X) := (q (x+y) - q x - q y) / 2
  have lim (x y : X) : Tendsto (fun n => P n x y) atTop (𝓝 (s x y)) := by
    refine ((((diag (x+y)).sub (diag x)).sub (diag y)).div_const 2).congr fun n => ?_
    simp only [map_add, LinearMap.add_apply]
    linarith only [(ps n).1 x y]
  have sym (x y : X) : s x y = s y x :=
    tendsto_nhds_unique (lim x y) ((lim y x).congr fun n => (ps n).1 y x)
  have add (x y z : X) : s (x+y) z = s x z + s y z := by
    refine tendsto_nhds_unique (lim _ _) (((lim x z).add (lim y z)).congr fun n => ?_)
    simp only [map_add, LinearMap.add_apply]
  have scale (c : ℝ) (x y : X) : s (c • x) y = c • s x y := by
    refine tendsto_nhds_unique (lim _ _) (((lim x y).const_mul c).congr fun n => ?_)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  let S : Form X := LinearMap.mk₂ ℝ s add scale
    (fun x y z => by rw [sym, add, sym y, sym z])
    (fun c x y => by rw [sym, scale, sym y])
  exact ⟨S, ⟨sym, fun x => ge_of_tendsto' (lim x x) fun n => (ps n).2 x⟩, lim⟩

variable {R : Form U}

/-- Pointwise vanishing of a linear functional implies vanishing dual energy.
Expand in a finite basis, using the R-representatives of its coordinates. -/
private theorem dual_energy [FiniteDimensional ℝ U] (hr : PD R) (z : ℕ → U)
    (hz : ∀ v, Tendsto (fun n => R (z n) v) atTop (𝓝 0)) :
    Tendsto (fun n => R (z n) (z n)) atTop (𝓝 0) := by
  let b := Module.finBasis ℝ U
  choose w hw using fun i => hr.bijective.2 (b.coord i)
  have eq (n : ℕ) : R (z n) (z n) = ∑ i, R (z n) (w i) * R (z n) (b i) := by
    calc
      _ = R (z n) (∑ i, b.repr (z n) i • b i) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hr.1 (z n) (w i), hw, Module.Basis.coord_apply, map_smul, smul_eq_mul]
  have h := tendsto_finsetSum Finset.univ (fun i _ => (hz (w i)).mul (hz (b i)))
  simp only [zero_mul, Finset.sum_const_zero] at h
  exact h.congr fun n => (eq n).symm

/-- Test an error vector against a vanishing residual. -/
private theorem pairing_limit (hr : PD R) (z d : ℕ → U)
    (hz : Tendsto (fun n => R (z n) (z n)) atTop (𝓝 0))
    (hd : Tendsto (fun n => R (d n) (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => R (z n) (d n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (R (z n) (z n) + R (d n) (d n)) / 2) atTop (𝓝 0) := by
    simpa using (hz.add hd).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using h.neg) h ?_ ?_
  · intro n
    dsimp
    have a := hr.psd.2 (z n + d n)
    simp only [map_add, LinearMap.add_apply] at a
    linarith only [a, hr.1 (z n) (d n)]
  · intro n
    dsimp
    have a := hr.psd.2 (z n - d n)
    simp only [map_sub, LinearMap.sub_apply] at a
    linarith only [a, hr.1 (z n) (d n)]

/-- The limiting quadratic value satisfies the stationary Riccati equation.
No convergence of minimizers is assumed. -/
theorem riccati_limit [FiniteDimensional ℝ U]
    {A : X →ₗ[ℝ] X} {B : U →ₗ[ℝ] X} {Q S : Form X} {R : Form U}
    {P : ℕ → Form X} {G : ℕ → X →ₗ[ℝ] U}
    (hs : PSD S) (hr : PD R) (seq : ∀ n, PSD (P n) ∧
      Stationary A B (P n) R (G n) ∧ P (n+1) = step A B Q (P n) R (G n))
    (mom : ∀ x y, Tendsto (fun n => P n x y) atTop (𝓝 (S x y))) :
    ∃ K, Stationary A B S R K ∧ S = step A B Q S R K := by
  obtain ⟨K, hk⟩ := gain_exists A B hs hr
  let Y (x : X) := A x + B (K x)
  let d (x : X) (n : ℕ) := G n x - K x
  -- Represent the residual of the finite normal equation at K by R z.
  choose z hz using fun (x : X) (n : ℕ) =>
    hr.bijective.2 (((S - P n) (Y x)).comp B)
  have res (x : X) (n : ℕ) (v : U) :
      R (z x n) v = S (Y x) (B v) - P n (Y x) (B v) := by
    rw [hz]
    rfl
  have zlim (x : X) : Tendsto (fun n => R (z x n) (z x n)) atTop (𝓝 0) := by
    apply dual_energy hr
    intro v
    simp only [res]
    simpa using (mom (Y x) (B v)).const_sub (S (Y x) (B v))
  -- The control curvature dominates the energy of the gain error.
  have dlim (x : X) : Tendsto (fun n => R (d x n) (d x n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (zlim x)
      (fun n => hr.psd.2 (d x n)) fun n => ?_
    have normal (v : U) :
        R (d x n) v + P n (B (d x n)) (B v) = R (z x n) v := by
      rw [res]
      have h₁ := hk x v
      have h₂ := (seq n).2.1 x v
      simp only [d, Y, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
      linarith only [h₁, h₂]
    have h := hr.psd.2 (z x n - d x n)
    simp only [map_sub, LinearMap.sub_apply] at h
    linarith only [h, hr.1 (d x n) (z x n), normal (d x n), (seq n).1.2 (B (d x n))]
  refine ⟨K, hk, LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
  -- Only one argument depends on G n after applying the normal equation.
  have id (n : ℕ) : P (n+1) x y =
      Q x y + R (K x) (K y) + P n (Y x) (Y y) - R (z y n) (d x n) := by
    rw [(seq n).2.2, res]
    change Q x y + R (G n x) (G n y) + P n (A x + B (G n x)) (A y + B (G n y)) = _
    have swap (v : U) :
        R (G n x) v + P n (A x + B (G n x)) (A y + B v) =
          P n (A x + B (G n x)) (A y) := by
      rw [map_add (P n _)]
      linarith only [(seq n).2.1 x v]
    rw [add_assoc, swap, ← swap (K y), (seq n).1.1 _ (Y y)]
    have h := hk y (d x n)
    change R (K y) (d x n) + S (Y y) (B (d x n)) = 0 at h
    rw [hr.1 (K y) (d x n)] at h
    rw [show P n (Y x) (Y y) = P n (Y y) (Y x) from (seq n).1.1 _ _]
    simp only [d, Y, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
    linarith only [h]
  have h := ((mom (Y x) (Y y)).const_add (Q x y + R (K x) (K y))).sub
    (pairing_limit hr (z y) (d x) (zlim y) (dlim x))
  rw [sub_zero] at h
  exact tendsto_nhds_unique ((mom x y).comp (tendsto_add_atTop_nat 1))
    (h.congr fun n => (id n).symm)

end
end LeanOptimization.OnlineControl.Quadratic
