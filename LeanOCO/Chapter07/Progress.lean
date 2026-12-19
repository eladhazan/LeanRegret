module

public import LeanOptimization.FrankWolfe.ConditionalGradient
public import LeanOCO.Basic

/-!
# One step of online conditional gradient

Hazan, *Introduction to Online Convex Optimization*, §7.5, Algorithm 27 and
Lemma 7.4. The vector `b` stores the scaled sum of gradients strictly before
the current round. The coefficient of the squared norm in the book is one,
so its contribution to the Taylor remainder is the full squared step length.
-/

@[expose] public section

namespace LeanOCO.Chapter07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regularized objective with center `c` and accumulated linear term `b`. -/
noncomputable def quadratic (c b z : E) : ℝ := ‖z - c‖ ^ 2 + inner ℝ b z

/-- The vector used by the linear minimization oracle. -/
noncomputable def quadGrad (c b x : E) : E := (2 : ℝ) • (x - c) + b

/-- Exact expansion, valid for every displacement. -/
theorem quadratic_add (c b x u : E) :
    quadratic c b (x + u) =
      quadratic c b x + inner ℝ (quadGrad c b x) u + ‖u‖ ^ 2 := by
  unfold quadratic quadGrad
  rw [show x + u - c = (x - c) + u by abel, norm_add_sq_real,
    inner_add_right, inner_add_left, real_inner_smul_left]
  ring

theorem quadratic_at (c b x z : E) :
    quadratic c b z =
      quadratic c b x + inner ℝ (quadGrad c b x) (z - x) + ‖z - x‖ ^ 2 := by
  have h := quadratic_add c b x (z - x)
  rw [show x + (z - x) = z by abel] at h
  exact h

/-- A constrained minimizer satisfies the first-order inequality, including
at the boundary. A strictly negative directional derivative would give a
feasible step with strictly smaller objective. -/
theorem quadratic_stationary {K : Set E} {c b y z : E}
    (hK : Convex ℝ K) (hy : y ∈ K) (hz : z ∈ K)
    (hmin : ∀ w ∈ K, quadratic c b y ≤ quadratic c b w) :
    0 ≤ inner ℝ (quadGrad c b y) (z - y) := by
  by_contra! hneg
  let a := min 1 (-(inner ℝ (quadGrad c b y) (z - y)) / (‖z - y‖ ^ 2 + 1))
  have hden : 0 < ‖z - y‖ ^ 2 + 1 := by positivity
  have ha : 0 < a := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hden)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hab : a * (‖z - y‖ ^ 2 + 1) ≤ -inner ℝ (quadGrad c b y) (z - y) :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hmem : y + a • (z - y) ∈ K := by
    rw [show y + a • (z - y) = (1 - a) • y + a • z by
      rw [sub_smul, one_smul, smul_sub]
      abel]
    exact hK hy hz (sub_nonneg.mpr ha1) ha.le (by ring)
  have hm := hmin _ hmem
  rw [quadratic_add, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hm
  have hdec : a * (inner ℝ (quadGrad c b y) (z - y) + a * ‖z - y‖ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg ha (by linarith only [ha, hab])
  linarith only [hm, hdec]

/-- Growth at the exact constrained leader. -/
theorem quadratic_growth {c b y z : E}
    (hstat : 0 ≤ inner ℝ (quadGrad c b y) (z - y)) :
    ‖z - y‖ ^ 2 ≤ quadratic c b z - quadratic c b y := by
  linarith only [quadratic_at c b y z, hstat]

/-- Quadratic growth converts objective error into distance to the leader. -/
theorem norm_le_sqrt_quadratic_gap {c b y z : E}
    (hstat : 0 ≤ inner ℝ (quadGrad c b y) (z - y)) :
    ‖z - y‖ ≤ Real.sqrt (quadratic c b z - quadratic c b y) := by
  exact Real.le_sqrt_of_sq_le (quadratic_growth hstat)

/-- One Frank–Wolfe step for the current quadratic. The oracle only needs
to beat the comparator `y`, so all minimizing tie choices are allowed. -/
theorem quadratic_progress {c b x y v x' : E} {σ D : ℝ}
    (hσ : 0 ≤ σ) (hD : ‖v - x‖ ≤ D) (hx : x' = x + σ • (v - x))
    (horacle : inner ℝ (quadGrad c b x) v ≤ inner ℝ (quadGrad c b x) y) :
    quadratic c b x' - quadratic c b y ≤
      (1 - σ) * (quadratic c b x - quadratic c b y) + D ^ 2 * σ ^ 2 := by
  rw [hx]
  have h := LeanOptimization.FrankWolfe.descent_exact (f := quadratic c b)
    (β := 2) hσ (by norm_num) hD
    (by rw [quadratic_at c b x y]; exact le_add_of_nonneg_right (sq_nonneg _))
    (by rw [quadratic_at c b x (x + σ • (v - x))]; norm_num) horacle
  simpa only [show (2 : ℝ) / 2 = 1 by norm_num, one_mul] using h

/-- The current gradient enters the objective for the next round. -/
theorem quadratic_update (c b g z : E) (η : ℝ) :
    quadratic c (b + η • g) z = quadratic c b z + η * inner ℝ g z := by
  unfold quadratic
  rw [inner_add_left, real_inner_smul_left, add_assoc]

/-- Descent plus the change in the objective. Here `y` and `y'` are the
current and next exact leaders. Only the displayed comparisons are needed. -/
theorem quadratic_progress_drift {c b x y v x' y' g : E} {σ D η G : ℝ}
    (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hD : ‖v - x‖ ≤ D) (hg : ‖g‖ ≤ G)
    (hx : x' = x + σ • (v - x))
    (horacle : inner ℝ (quadGrad c b x) v ≤ inner ℝ (quadGrad c b x) y)
    (hmin : quadratic c b y ≤ quadratic c b y')
    (hstat : 0 ≤ inner ℝ (quadGrad c (b + η • g) y') (x' - y')) :
    quadratic c (b + η • g) x' - quadratic c (b + η • g) y' ≤
      (1 - σ) * (quadratic c b x - quadratic c b y) + D ^ 2 * σ ^ 2 +
        η * G * Real.sqrt (quadratic c (b + η • g) x' - quadratic c (b + η • g) y') := by
  have hstep := quadratic_progress hσ hD hx horacle
  have hdist := norm_le_sqrt_quadratic_gap hstat
  have hcs := (real_inner_le_norm g (x' - y')).trans
    (mul_le_mul hg hdist (norm_nonneg _) ((norm_nonneg g).trans hg))
  rw [inner_sub_right] at hcs
  linarith only [hstep, hmin, mul_le_mul_of_nonneg_left hcs hη,
    quadratic_update c b g x' η, quadratic_update c b g y' η]

end LeanOCO.Chapter07
