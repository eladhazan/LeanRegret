module

public import LeanOptimization.OnlineControl.GridRank
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# One-step successors omitted after two steps

The distances from the fixed point to f(X) fill an interval [0,R].
The second image only reaches radius qR. Rounding each step changes
the two relevant radii by at most twice the mesh size.
-/

@[expose] public section
namespace LeanOptimization.OnlineControl.GridImages

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] {q : ℝ}

/-- The range of radii in the first image is a nontrivial interval. -/
theorem radius (f : X → X) (hq : 0 ≤ q) (hlt : q < 1)
    (hf : ∀ x y, dist (f x) (f y) ≤ q * dist x y)
    (hne : ∃ a b, f a ≠ f b) :
    ∃ (p : X) (R : ℝ), f p = p ∧ 0 < R ∧ (∀ x, dist (f x) p ≤ R) ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ R → ∃ x, dist (f x) p = z := by
  have lip : LipschitzWith ⟨q, hq⟩ f := LipschitzWith.of_dist_le_mul hf
  have cont : Continuous f := lip.continuous
  have displacement : Continuous (fun x => dist (f x) x) := cont.dist continuous_id
  obtain ⟨p, _, low⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty displacement.continuousOn
  have fixed : f p = p := by
    have cmp : dist (f p) p ≤ dist (f (f p)) (f p) := low (Set.mem_univ (f p))
    by_contra ne
    have strict := mul_lt_mul_of_pos_right hlt (dist_pos.mpr ne)
    linarith only [cmp, hf (f p) p, strict]
  have radial : Continuous (fun x => dist (f x) p) := cont.dist continuous_const
  obtain ⟨u, _, high⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty radial.continuousOn
  have cap (x : X) : dist (f x) p ≤ dist (f u) p := high (Set.mem_univ x)
  have pos : 0 < dist (f u) p := by
    obtain ⟨a,b,ne⟩ := hne
    by_cases ha : f a = p
    · exact (dist_pos.mpr (show f b ≠ p from fun hb => ne (ha.trans hb.symm))).trans_le (cap b)
    · exact (dist_pos.mpr ha).trans_le (cap a)
  refine ⟨p, dist (f u) p, fixed, pos, cap, ?_⟩
  intro z h₀ h₁
  exact intermediate_value_univ p u radial (show z ∈ Set.Icc (dist (f p) p) (dist (f u) p)
    from ⟨by simpa only [fixed, dist_self] using h₀, h₁⟩)

/-- Any sufficiently fine grid has at least k distinct points reached
after one transition but unreachable after two. The threshold is uniform
over grid size, positions and all choices of rounding within tolerance. -/
theorem many_images (f : X → X) (hq : 0 ≤ q) (hlt : q < 1)
    (hf : ∀ x y, dist (f x) (f y) ≤ q * dist x y)
    (hne : ∃ a b, f a ≠ f b) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ι : Type*} {ε : ℝ}, 0 ≤ ε → ε < ε₀ →
      ∀ (s : ι → X) (π : X → ι), (∀ x, dist x (s (π x)) ≤ ε) →
      let g := fun j => π (f (s j))
      ∃ w : Fin k → ι, Function.Injective w ∧
        (∀ i, ∃ j, g j = w i) ∧ (∀ i j, g (g j) ≠ w i) := by
  obtain ⟨p, R, fixed, pos, cap, cover⟩ := radius f hq hlt hf hne
  let gap := (R - q * R) / ((k : ℝ) + 1)
  have denom : 0 < (k : ℝ) + 1 := by positivity
  have hg : 0 < gap := div_pos (by linarith only [mul_lt_mul_of_pos_right hlt pos]) denom
  have total : ((k : ℝ) + 1) * gap = R - q * R := mul_div_cancel₀ _ denom.ne'
  let z : Fin k → ℝ := fun i => q * R + ((i.val : ℝ) + 1) * gap
  have pick (i : Fin k) : ∃ x, dist (f x) p = z i := by
    apply cover
    · unfold z
      positivity
    · have hi : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.isLt.le
      have h := mul_le_mul_of_nonneg_right (add_le_add_left hi 1) hg.le
      unfold z
      linarith only [total, h]
  choose x hx using pick
  refine ⟨gap / 5, by positivity, ?_⟩
  intro ι ε he small s π net
  let g : ι → ι := fun j => π (f (s j))
  let w : Fin k → ι := fun i => g (π (x i))
  have qe : q * ε ≤ ε := by linarith only [mul_le_mul_of_nonneg_right hlt.le he]
  have near (i : Fin k) : dist (f (x i)) (s (w i)) ≤ 2 * ε := by
    have h := (hf (x i) (s (π (x i)))).trans
      ((mul_le_mul_of_nonneg_left (net (x i)) hq).trans qe)
    refine (dist_triangle _ (f (s (π (x i)))) _).trans ?_
    exact (add_le_add h (net (f (s (π (x i)))))).trans_eq (two_mul ε).symm
  have lower (i : Fin k) : z i ≤ 2 * ε + dist (s (w i)) p := by
    rw [← hx i]
    exact (dist_triangle _ (s (w i)) _).trans (add_le_add (near i) le_rfl)
  have upper (i : Fin k) : dist (s (w i)) p ≤ 2 * ε + z i := by
    rw [← hx i]
    refine (dist_triangle _ (f (x i)) _).trans ?_
    rw [dist_comm (s (w i)) (f (x i))]
    exact add_le_add (near i) le_rfl
  have strict (i j : Fin k) (hij : i.val < j.val) : dist (s (w i)) p < dist (s (w j)) p := by
    have hj : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have h := mul_le_mul_of_nonneg_right hj hg.le
    have l := lower j
    have u := upper i
    unfold z at l u
    linarith only [l, u, h, small, hg]
  refine ⟨w, ?_, fun i => ⟨π (x i), rfl⟩, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact ((strict i j hij).ne (congrArg (fun a => dist (s a) p) eq)).elim
    · exact Fin.ext hij
    · exact ((strict j i hij).ne (congrArg (fun a => dist (s a) p) eq.symm)).elim
  · intro i j h
    have one : dist (s (g j)) p ≤ ε + R := by
      refine (dist_triangle _ (f (s j)) _).trans ?_
      rw [dist_comm (s (g j)) (f (s j))]
      exact add_le_add (net (f (s j))) (cap (s j))
    have shrink : dist (f (s (g j))) p ≤ q * (ε + R) := by
      have c := hf (s (g j)) p
      rw [fixed] at c
      exact c.trans (mul_le_mul_of_nonneg_left one hq)
    have two : dist (s (g (g j))) p ≤ ε + q * (ε + R) := by
      refine (dist_triangle _ (f (s (g j))) _).trans ?_
      rw [dist_comm (s (g (g j))) (f (s (g j)))]
      exact add_le_add (net (f (s (g j)))) shrink
    change g (g j) = w i at h
    rw [h] at two
    have l := lower i
    unfold z at l
    have nn : 0 ≤ (i.val : ℝ) * gap := by positivity
    linarith only [two, l, nn, qe, small, hg]

/-- The starred exercise in Chapter 13. Every sufficiently fine grid
has a nontrivial Jordan chain at zero, for every readout and gain in
the fixed output dimension. -/
theorem obstruction (Y : Type*) [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (f : X → X) (hq : 0 ≤ q) (hlt : q < 1)
    (hf : ∀ x y, dist (f x) (f y) ≤ q * dist x y)
    (hne : ∃ a b, f a ≠ f b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ},
      0 ≤ ε → ε < ε₀ → ∀ (s : ι → X) (π : X → ι), (∀ x, dist x (s (π x)) ≤ ε) →
      ∀ (C : (ι → ℝ) →ₗ[ℝ] Y) (L : Y →ₗ[ℝ] (ι → ℝ)),
      let F := Nonlinear.transition f s π - L.comp C
      ∃ x, F (F x) = 0 ∧ F x ≠ 0 := by
  obtain ⟨ε₀, pos, fine⟩ := many_images f hq hlt hf hne (Module.finrank ℝ Y + 1)
  refine ⟨ε₀, pos, ?_⟩
  intro ι _ _ ε he small s π net C L
  obtain ⟨w, inj, hit, miss⟩ := fine he small s π net
  exact GridRank.no_observer (fun j => π (f (s j))) w inj hit miss (Nat.lt_succ_self _) C L

end LeanOptimization.OnlineControl.GridImages
