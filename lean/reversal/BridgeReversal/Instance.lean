import BridgeReversal.Structure
import BridgeReversal.Exact

namespace PHYS437.BridgeReversal

theorem realReversal :
    simple ((1,2)::outerEdges) ∧ fourPath (1,2) outerEdges ∧
    positive (lineWeight (1:ℝ) 1 1) ((1,2)::outerEdges) ∧
    occupancy (lineWeight (1:ℝ) 1 1) (1,2) outerEdges = 1/5 ∧
    occupancy (scale 2 (lineWeight 1 1 1)) (1,2) outerEdges = 2/11 := by
  refine ⟨by unfold simple outerEdges; decide,?_,?_,?_,?_⟩
  · exact ⟨0,3,by decide,(by exact ⟨(0,1),by decide,Or.inl ⟨rfl,rfl⟩⟩),
        (2,3),by decide,Or.inl ⟨rfl,rfl⟩⟩
  · intro e _
    simp [lineWeight]
  · rw [centerFormula]
    norm_num
  · have hs : scale 2 (lineWeight 1 1 1) = lineWeight 2 2 2 := by
      funext g
      simp [scale,lineWeight]
    rw [hs,centerFormula]
    norm_num

theorem chordedExample :
    let E : List Edge := [(0,1),(0,2),(0,3),(1,3),(2,3)]
    ∀ t : ℝ, 1 < t → ∃ w : Edge → ℝ, positive w ((1,2)::E) ∧
      occupancy (scale t w) (1,2) E < occupancy w (1,2) E := by
  intro E t ht
  apply (structuralReversal ht (by unfold simple E; decide : simple ((1,2)::E))).mpr
  exact ⟨0,3,by decide,(by exact ⟨(0,1),by unfold E; decide,Or.inl ⟨rfl,rfl⟩⟩),
      (2,3),by unfold E; decide,Or.inl ⟨rfl,rfl⟩⟩

end PHYS437.BridgeReversal
