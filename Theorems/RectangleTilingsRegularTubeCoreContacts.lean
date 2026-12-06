import Theorems.RectangleTilingsRegularTubeAttachments

/-! Read the actual core tangents at every retained regular room. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

/-- The end site on a registered side lies in the actual room and its
two tangential coordinates lie in the room core. -/
theorem CorridorRoomProfile.endSite_mem_room
    {outer core room roomCore : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}
    (A : CorridorRoomProfile outer core room roomCore axis side)
    (hPos : room.lower axis < room.upper axis) (hNest : roomCore.IsNestedIn room)
    {x : Site 3}
    (hEnd : x axis = if side then outer.lower axis - 1 else outer.upper axis)
    (hTang : ∀ j ≠ axis, core.lower j ≤ x j ∧ x j < core.upper j) :
    x ∈ room.cells ∧ ∀ j ≠ axis, roomCore.lower j ≤ x j ∧ x j < roomCore.upper j := by
  have hCore (j : Fin 3) (hj : j ≠ axis) :
      roomCore.lower j ≤ x j ∧ x j < roomCore.upper j := by
    have h := A.transverse j hj
    rw [h.2.2.1, h.2.2.2]
    exact hTang j hj
  refine ⟨?_, hCore⟩
  intro j
  by_cases hj : j = axis
  · subst j
    have h := A.end_face
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at h hEnd <;> omega
  · obtain ⟨hl, hu⟩ := hCore j hj
    exact ⟨(hNest j).1.trans hl, hu.trans_le (hNest j).2.2⟩

/-- In the actual protected network, a tube can meet a room with
an axial end site only through the correct core window of that room.
No endpoint-grid placement condition is needed for this readback. -/
theorem ProtectedNetworkLayout.link_endSites_in_roomCoreTangents
    {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (hg : 0 < g)
    (v : V) (e : E) (x : Site 3) (hx : x ∈ (L.room v).cells)
    (hEnd : x ∈ StraightCorridorShell.endSites (L.corridor e) (L.corridorCore e) (L.axis e)) :
    ∀ j ≠ L.axis e, (L.roomCore v).lower j ≤ x j ∧ x j < (L.roomCore v).upper j := by
  have owner (u : V) (hu : x ∈ (L.room u).cells) : u = v := by
    by_contra hne
    have he : (Sum.inl u : V ⊕ E) ≠ Sum.inl v := fun h => hne (Sum.inl.inj h)
    exact Finset.disjoint_left.mp (L.outer_disjoint he)
      (((L.room u).mem_finsetCells_iff _).mpr hu) (((L.room v).mem_finsetCells_iff _).mpr hx)
  rcases hEnd.1 with hl | hr
  · obtain ⟨hu, ht⟩ := (L.leftProfile e).endSite_mem_room (L.room_positive_of_margin hg _ _)
      ((L.roomMargins _).nested hg.le) hl hEnd.2
    exact owner _ hu ▸ ht
  · obtain ⟨hu, ht⟩ := (L.rightProfile e).endSite_mem_room (L.room_positive_of_margin hg _ _)
      ((L.roomMargins _).nested hg.le) hr hEnd.2
    exact owner _ hu ▸ ht

/-- An end site of a native lead is either in its actual native
enclosure, or in the actual admitted coarse room with core tangents. -/
theorem nativeWideLead_endSites_in_attached_nodes
    (R : HalfOpenLatticeBox 3) (mesh : ℕ) (q : Site 3) (side : Bool)
    (hMesh : 0 < mesh) (hPos : R.lower 2 < R.upper 2)
    (hFit : ∀ j ≠ (2 : Fin 3),
      R.lower j ≤ (RectilinearNetworkSkeleton.placedGridCore mesh q).lower j ∧
        (RectilinearNetworkSkeleton.placedGridCore mesh q).upper j ≤ R.upper j)
    {x : Site 3}
    (hx : x ∈ StraightCorridorShell.endSites
      (nativeWideLeadTube R mesh q side false) (nativeWideLeadTube R mesh q side true) 2) :
    x ∈ R.cells ∨ x ∈ (RectilinearNetworkSkeleton.placedGridRoom mesh q).cells ∧
      ∀ j ≠ (2 : Fin 3), (RectilinearNetworkSkeleton.placedGridCore mesh q).lower j ≤ x j ∧
        x j < (RectilinearNetworkSkeleton.placedGridCore mesh q).upper j := by
  open RectilinearNetworkSkeleton in
  have hM := Int.natCast_pos.mpr hMesh
  open RectilinearNetworkSkeleton in
  have hRoom : (placedGridRoom mesh q).lower 2 < (placedGridRoom mesh q).upper 2 := by
    simp [placedGridRoom]
    omega
  open RectilinearNetworkSkeleton in
  have hNest : (placedGridCore mesh q).IsNestedIn (placedGridRoom mesh q) :=
    fun j => by simp only [placedGridRoom, placedGridCore]; omega
  have hTangent (j : Fin 3) (hj : j ≠ 2) :
      R.lower j ≤ x j ∧ x j < R.upper j := by
    have h := hx.2 j hj
    have ht := hFit j hj
    simp only [nativeWideLeadTube, if_true, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at h
    exact ⟨ht.1.trans h.1, h.2.trans_le ht.2⟩
  cases side
  · rcases hx.1 with he | he
    · left
      intro j
      by_cases hj : j = 2
      · subst j
        simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at he
        exact ⟨by omega, by omega⟩
      · exact hTangent j hj
    · exact Or.inr ((nativeWideLead_roomProfile R mesh q false).endSite_mem_room hRoom hNest he hx.2)
  · rcases hx.1 with he | he
    · exact Or.inr ((nativeWideLead_roomProfile R mesh q true).endSite_mem_room hRoom hNest he hx.2)
    · left
      intro j
      by_cases hj : j = 2
      · subst j
        simp [nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab] at he
        exact ⟨by omega, by omega⟩
      · exact hTangent j hj

end ContinuousRectangleTilings
