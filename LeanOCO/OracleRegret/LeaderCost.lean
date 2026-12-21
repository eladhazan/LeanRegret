module

public import LeanOCO.OracleRegret.Potential

/-!
# The cost of an exact perturbed leader

Break ties among exact leaders by taking the smallest current cost.
Only this scalar cost needs to be measurable.
-/

@[expose] public section

namespace LeanOCO.OracleRegret

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {L f : E → ℝ}

/-- A sublevel set of the leader's cost is a closed projection along the compact set K. -/
theorem exists_leader_cost (hK : IsCompact K) (hne : K.Nonempty) (hL : ContinuousOn L K)
    (hf : ContinuousOn f K) :
    ∃ b : E → ℝ, Measurable b ∧ ∀ z : E, ∃ y ∈ K, V K L z = ⟪z,y⟫ - L y ∧ f y = b z := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have cL : Continuous (fun y : K => L y) := continuousOn_iff_continuous_domRestrict.mp hL
  have cf : Continuous (fun y : K => f y) := continuousOn_iff_continuous_domRestrict.mp hf
  let S (z : E) := {y : K | V K L z = ⟪z,(y : E)⟫ - L y}
  have hc (z : E) : IsClosed (S z) :=
    isClosed_eq continuous_const ((continuous_const.inner continuous_subtype_val).sub cL)
  have hn (z : E) : (S z).Nonempty := by
    obtain ⟨y, hy, he⟩ := V_eq hK hne hL z
    exact ⟨⟨y,hy⟩, he⟩
  choose y hy hmin using fun z => (hc z).isCompact.exists_isMinOn (hn z) cf.continuousOn
  refine ⟨fun z => f (y z), ?_, fun z => ⟨y z, (y z).property, hy z, rfl⟩⟩
  apply measurable_of_Iic
  intro c
  have proj : (fun z => f (y z)) ⁻¹' Set.Iic c =
      Prod.fst '' {p : E × K | p.2 ∈ S p.1 ∧ f p.2 ≤ c} := by
    ext z
    constructor
    · exact fun h => ⟨(z, y z), ⟨hy z, h⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hx, hfx⟩, rfl⟩
      exact (hmin w hx).trans hfx
  rw [proj]
  apply IsClosed.measurableSet
  apply isClosedMap_fst_of_compactSpace
  exact (isClosed_eq ((continuous_V hK hne hL).comp continuous_fst)
    ((continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).sub
      (cL.comp continuous_snd))).inter (isClosed_le (cf.comp continuous_snd) continuous_const)

end LeanOCO.OracleRegret
