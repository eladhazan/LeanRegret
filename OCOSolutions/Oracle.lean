module

public import LeanOCO.OracleRegret.Coordinates
public import LeanOCO.OracleRegret.BlockPerturbation
public import LeanOCO.OracleRegret.FiniteWidth
public import LeanOCO.OracleRegret.HiddenGame

/-! # Chapter 14 exercises

Use the chapter proofs directly so that the exercise and book imports agree.
-/

@[expose] public section

namespace OCOSolutions.Oracle

alias augmentedCost_mem := LeanOCO.OracleRegret.augmentedCost_mem
alias coordinate_query := LeanOCO.OracleRegret.coordinate_query

alias block_perturbation := LeanOCO.OracleRegret.block_perturbation
alias block_gap := LeanOCO.OracleRegret.block_gap
alias block_oracle_iff := LeanOCO.OracleRegret.block_oracle_iff

alias finite_width := LeanOCO.OracleRegret.finite_width
alias oracle_finite := LeanOCO.OracleRegret.oracle_finite

alias game_lower_bound := LeanOCO.OracleRegret.game_lower_bound
alias game_time_lower := LeanOCO.OracleRegret.game_time_lower
alias game_saddle := LeanOCO.OracleRegret.game_saddle
alias game_best_responses := LeanOCO.OracleRegret.game_best_responses
alias game_binary := LeanOCO.OracleRegret.game_binary
alias response_lt := LeanOCO.OracleRegret.response_lt

end OCOSolutions.Oracle
