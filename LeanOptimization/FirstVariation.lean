module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# First variation along a segment

After comparing a point to a fraction `t` of a feasible displacement and
dividing by `t`, only the first-order term survives as `t` decreases to zero.
-/

@[expose] public section

namespace LeanOptimization

open Filter Topology

theorem nonpos_of_le_mul_on_Ioo {a b : ℝ}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, a ≤ t * b) : a ≤ 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℝ => t * b) (𝓝[>] 0) (𝓝 0) := by simpa using ht.mul_const b
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] using h

end LeanOptimization
