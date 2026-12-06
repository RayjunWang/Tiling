import Theorems.RectangleTilingsRegularNetworkExteriorAssembly

/-! Literal named tube endpoints certify all regular corner contacts. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Only the named node at an actual tube end can contain an adjacent
end site. A regular endpoint profile therefore keeps every such site
inside that room core's transverse window. -/
theorem tubeEndSite_centered_of_profiles {ι : Type*}
    (node : ι → HalfOpenLatticeBox 3) (left right p : ι)
    (outer core inner : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hPair : Pairwise fun u v => Disjoint (node u).cells (node v).cells)
    (hLeft : (node left).upper axis = outer.lower axis ∧
      (node left).lower axis < (node left).upper axis ∧
      ∀ j ≠ axis, (node left).lower j ≤ core.lower j ∧ core.upper j ≤ (node left).upper j)
    (hRight : (node right).lower axis = outer.upper axis ∧
      (node right).lower axis < (node right).upper axis ∧
      ∀ j ≠ axis, (node right).lower j ≤ core.lower j ∧ core.upper j ≤ (node right).upper j)
    (hPL : p = left → CorridorRoomProfile outer core (node p) inner axis true)
    (hPR : p = right → CorridorRoomProfile outer core (node p) inner axis false)
    {x : Site 3} (hx : x ∈ (node p).cells)
    (hxEnd : x ∈ StraightCorridorShell.endSites outer core axis) :
    ∀ j ≠ axis, inner.lower j ≤ x j ∧ x j < inner.upper j := by
  obtain ⟨hPlane | hPlane, hCross⟩ := hxEnd
  · have hIn : x ∈ (node left).cells := by
      intro j
      by_cases hj : j = axis
      · subst j
        have hjoin := hLeft.1
        have hpos := hLeft.2.1
        omega
      · exact ⟨(hLeft.2.2 j hj).1.trans (hCross j hj).1, (hCross j hj).2.trans_le (hLeft.2.2 j hj).2⟩
    have he : p = left := by
      by_contra h
      exact Set.disjoint_left.mp (hPair h) hx hIn
    intro j hj
    have h := (hPL he).transverse j hj
    rw [h.2.2.1, h.2.2.2]
    exact hCross j hj
  · have hIn : x ∈ (node right).cells := by
      intro j
      by_cases hj : j = axis
      · subst j
        have hjoin := hRight.1
        have hpos := hRight.2.1
        omega
      · exact ⟨(hRight.2.2 j hj).1.trans (hCross j hj).1, (hCross j hj).2.trans_le (hRight.2.2 j hj).2⟩
    have he : p = right := by
      by_contra h
      exact Set.disjoint_left.mp (hPair h) hx hIn
    intro j hj
    have h := (hPR he).transverse j hj
    rw [h.2.2.1, h.2.2.2]
    exact hCross j hj

end ContinuousRectangleTilings
