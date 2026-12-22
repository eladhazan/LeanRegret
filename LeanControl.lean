module

public import LeanControl.Introduction
public import LeanControl.QuarticReduction
public import LeanControl.Continuation
public import LeanControl.StabilizingPolicy
public import LeanControl.ControlExamples
public import LeanControl.Rank
public import LeanControl.LQRCovariance
public import LeanControl.RiccatiSolution

public import LeanControl.ChapterSix
public import LeanControl.ChapterSeven
public import LeanControl.ChapterEight
public import LeanOptimization.Matrix.MartingaleAzuma
public import LeanControl.FittedDAC

public import LeanControl.Cayley
public import LeanControl.Kalman
public import LeanControl.Gaussian
public import LeanControl.GaussianBalance
public import LeanControl.SpectralPrediction
public import LeanControl.VectorPrediction
public import LeanControl.ComplexPoles
public import LeanControl.BurnIn
public import LeanControl.ObserverChecks
public import LeanControl.History
public import LeanControl.DRCCorrections

public import LeanControl.LiftMaps
public import LeanControl.LiftStability
public import LeanControl.PartialObservation
public import LeanControl.Covering
public import LeanControl.ObserverExercises
public import LeanControl.PredictionExercises
public import LeanControl.Separation
public import LeanControl.DynamicResponse
public import LeanControl.MemoryExample
public import LeanControl.BlockHistory
public import LeanControl.DiagonalDecay
public import LeanControl.PredictionBounds
public import LeanControl.DeterminantRegret
public import LeanControl.ShortBounds

public import LeanControl.ContractiveTail
public import LeanControl.CyclicObserver
public import LeanControl.ContractiveModel
public import LeanControl.PredictionTransfer
public import LeanControl.GridObstruction
public import LeanControl.CyclicGain
public import LeanControl.GridRank
public import LeanControl.GridImages

public import LeanControl.IdentificationBounds
public import LeanControl.ObserverGain
public import LeanControl.KalmanHistory
public import LeanControl.GaussianGain

/-!
# Introduction to Online Control

Foundations, online control, prediction, filtering, observers and
partial observation. See docs/OnlineControl.md for the proof index.
-/

-- Retain the original qualified names for users of the v1.2.0 umbrella import.
public section
namespace LeanOptimization.OnlineControl.MatrixAzuma
export LeanOptimization.MatrixAzuma (potential linearTerm trace_step centered_linearTerm
  Walk initial_potential scalar_step Reaches reaches_iff matrix_azuma matrix_azuma_integral
  matrix_azuma_martingale DilationSpace dilate dilate_symm dilate_bound dilate_reaches
  rectangular_azuma)
end LeanOptimization.OnlineControl.MatrixAzuma
