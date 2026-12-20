module

public import LeanOptimization.FirstOrder.DiameterSearch

/-! Exercise 4.2. The proofs are shared with LeanRegret. -/

@[expose] public section

namespace OptMLSolutions.Search

alias certified := LeanOptimization.UnknownScales.certified
alias find_bound := LeanOptimization.UnknownScales.find_bound
alias unknown_scales_energy := LeanOptimization.UnknownScales.unknown_scales_energy
alias unknown_scales := LeanOptimization.UnknownScales.unknown_scales

end OptMLSolutions.Search
