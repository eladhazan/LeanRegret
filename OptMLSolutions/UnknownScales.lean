module

public import LeanOptimization.FirstOrder.UnknownScales

/-! Exercise 4.2. The proofs are shared with LeanRegret. -/

@[expose] public section

namespace OptMLSolutions.UnknownScales

alias projected_comparator := LeanOptimization.UnknownScales.projected_comparator
alias nonanticipating := LeanOptimization.UnknownScales.nonanticipating
alias feasible := LeanOptimization.UnknownScales.feasible
alias energy_regret := LeanOptimization.UnknownScales.energy_regret
alias regret := LeanOptimization.UnknownScales.regret

end OptMLSolutions.UnknownScales
