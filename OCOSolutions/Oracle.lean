module

public import LeanOCO.OracleRegret.Coordinates
public import LeanOCO.OracleRegret.BlockPerturbation
public import LeanOCO.OracleRegret.FiniteWidth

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

end OCOSolutions.Oracle
