module

public import LeanOCO.Chapter07.Algorithm
public import LeanOCO.Chapter07.Leaders
public import LeanOCO.Chapter07.Sums
public import LeanOCO.Chapter07.Tracking

/-!
# Online conditional gradient, §7.5

The proof of Lemma 7.4 controls the drift of the moving quadratic.
Theorem 7.3 then follows by comparison with the exact regularized leader.
The auxiliary leaders are constructed inside the proof. The algorithm itself
needs only one linear minimization per round.
-/

@[expose] public section

namespace LeanOCO.Chapter07

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {D G : ℝ} {x g : ℕ → E}

/-- The minimum value in round zero is zero. -/
private theorem initial_min {c y : E} (hc : c ∈ K) (hy : ∀ z ∈ K,
    quadratic c (0 : E) y ≤ quadratic c 0 z) :
    quadratic c (0 : E) y = 0 := by
  apply le_antisymm
  · simpa [quadratic] using hy c hc
  · simp [quadratic]

/-- Lemma 7.4. The tracking bound holds against any sequence of exact
leaders, through the final update. -/
theorem IsOCGRun.tracking
    (run : IsOCGRun K T (ocgRate D G T) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    {y : ℕ → E} (hy : ∀ t, y t ∈ K ∧ ∀ z ∈ K,
      quadratic (x 0) (prefixGrad (ocgRate D G T) g t) (y t) ≤
      quadratic (x 0) (prefixGrad (ocgRate D G T) g t) z) :
    ∀ t ≤ T, quadratic (x 0) (prefixGrad (ocgRate D G T) g t) (x t) -
      quadratic (x 0) (prefixGrad (ocgRate D G T) g t) (y t) ≤
        2 * D ^ 2 * ocgStep t := by
  let η := ocgRate D G T
  let h := fun t => quadratic (x 0) (prefixGrad η g t) (x t) -
    quadratic (x 0) (prefixGrad η g t) (y t)
  refine tracking_bound (a := η * G) (h := h) (σ := ocgStep) ?_
    (fun t _ => ocgStep_pos t) (fun t _ => ocgStep_le_one t)
    (fun t _ => ocgStep_next t) (fun _ ht => ocgRate_scale hD hG ht) ?_
  · have hm := (hy 0).2
    rw [prefixGrad_zero] at hm
    simp only [h, prefixGrad_zero, initial_min run.start hm, sub_zero, ocgStep_zero]
    simp [quadratic, sq_nonneg]
  · intro t ht
    have hs := quadratic_stationary hK (hy (t+1)).1 (run.mem hK (t+1) ht) (hy (t+1)).2
    rw [prefixGrad_succ] at hs
    obtain ⟨v, hv, hlmo, hup⟩ := run.step t ht
    simp only [h, prefixGrad_succ]
    exact quadratic_progress_drift (ocgStep_pos t).le
      (ocgRate_pos hD hG (Nat.zero_lt_of_lt ht)).le
      (hd v hv _ (run.mem hK t ht.le)) (hg t ht) hup (hlmo _ (hy t).1)
      ((hy t).2 _ (hy (t+1)).1) hs

/-- Theorem 7.3, strengthened. The subgradient condition is needed only
at the points actually played. The cube of the fourth root is T^(3/4).
No fixed tie-breaking rule or differentiability of the losses is required. -/
theorem IsOCGRun.regret_le_sharp
    (run : IsOCGRun K T (ocgRate D G T) x g)
    (hc : IsCompact K) (hK : Convex ℝ K)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z)
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      115 / 24 * D * G * (Real.sqrt (Real.sqrt T)) ^ 3 := by
  let η := ocgRate D G T
  have hη : 0 < η := ocgRate_pos hD hG hT
  obtain ⟨y, hy⟩ := exists_leaders hc ⟨x 0, run.start⟩ (x 0) η g
  let F := fun t => quadratic (x 0) (prefixGrad η g t)
  let m := fun t => F t (y t)
  let h := fun t => F t (x t) - m t
  have hm0 : m 0 = 0 := by
    have hm := (hy 0).2
    rw [prefixGrad_zero] at hm
    simp only [m, F, prefixGrad_zero, initial_min run.start hm]
  have hstep : ∀ t < T,
      m t + η * inner ℝ (g t) (y t) - η ^ 2 * G ^ 2 / 4 ≤ m (t+1) := by
    intro t ht
    have hs := quadratic_stationary hK (hy t).1 (hy (t+1)).1 (hy t).2
    simp only [m, F, prefixGrad_succ, quadratic_update]
    exact leader_value_step (F := F t) hη.le (hg t ht) (quadratic_growth hs)
  have hfinal : m T ≤ D ^ 2 + η * ∑ t ∈ range T, inner ℝ (g t) u := by
    refine ((hy T).2 u hu).trans ?_
    rw [objective_eq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hd u hu _ run.start) 2) le_rfl
  have hgap : ∀ t < T, ‖x t - y t‖ ^ 2 ≤ h t := by
    intro t ht
    exact quadratic_growth (quadratic_stationary hK (hy t).1 (run.mem hK t ht.le) (hy t).2)
  have htrack := run.tracking hK hD hG hd hg hy
  have hsum := sum_sqrt_gap_le_sharp (h := h) (T := T) hD.le
    (fun t ht => htrack t ht.le)
  calc
    _ ≤ D ^ 2 / η + η * G ^ 2 * T / 4 + G * ∑ t ∈ range T, Real.sqrt (h t) :=
      regret_le_of_leader_gap (fun t ht => hsub t ht u hu) hη hm0 hstep hfinal hg hgap
    _ ≤ D ^ 2 / η + η * G ^ 2 * T / 4 +
        G * (8 / 3 * D * (Real.sqrt (Real.sqrt T)) ^ 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hG.le)
    _ ≤ _ := ocgRate_bound hD hG hT

/-- Theorem 7.3 with the book's constant 8, stated for every comparator. -/
theorem IsOCGRun.regret_le
    (run : IsOCGRun K T (ocgRate D G T) x g)
    (hc : IsCompact K) (hK : Convex ℝ K)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z)
    {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      8 * D * G * (Real.sqrt (Real.sqrt T)) ^ 3 := by
  apply (run.regret_le_sharp hc hK hD hG hT hd hg hsub hu).trans
  gcongr
  norm_num

/-- Best-in-hindsight form of the strengthened Theorem 7.3. We take an
infimum so that no separate attainment assumption on the losses is needed. -/
theorem IsOCGRun.regret_le_best
    (run : IsOCGRun K T (ocgRate D G T) x g)
    (hc : IsCompact K) (hK : Convex ℝ K)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ u : K, ∑ t ∈ range T, f t u.val) ≤
      115 / 24 * D * G * (Real.sqrt (Real.sqrt T)) ^ 3 := by
  let _ : Nonempty K := ⟨⟨x 0, run.start⟩⟩
  apply sub_le_comm.mp
  apply le_ciInf
  intro u
  have hr := run.regret_le_sharp hc hK hD hG hT hd hg hsub u.property
  rw [sum_sub_distrib] at hr
  exact sub_le_comm.mp hr

end LeanOCO.Chapter07
