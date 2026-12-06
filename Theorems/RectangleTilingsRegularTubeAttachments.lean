import Theorems.RectangleTilingsWideNativeLeadTube

/-! Exact attachment of physical late tubes in the common projected grid. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Actual room contacts give the two registered chart endpoints of a
straight tube. Only the physical core windows are registered. -/
theorem tubeEndAttachment_of_profiles {ι : Type}
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (node : ι → HalfOpenLatticeBox 3)
    (l r : ι) (hl : l ∈ I) (hr : r ∈ I)
    (coreL coreR outer core : HalfOpenLatticeBox 3) (axis : Fin 3)
    (hL : CorridorRoomProfile outer core (node l) coreL axis true)
    (hR : CorridorRoomProfile outer core (node r) coreR axis false)
    (hLP : (node l).lower axis < (node l).upper axis)
    (hRP : (node r).lower axis < (node r).upper axis)
    (hLC : coreL.IsNestedIn (node l)) (hRC : coreR.IsNestedIn (node r)) :
    TubeEndAttachment I B node outer core axis := by
  refine ⟨Or.inr ⟨l, hl, hL.end_face, hLP, ?_⟩, Or.inr ⟨r, hr, hR.end_face.symm, hRP, ?_⟩⟩
  · intro j hj
    obtain ⟨_, _, hc, hc'⟩ := hL.transverse j hj
    rw [← hc, ← hc']
    exact ⟨(hLC j).1, (hLC j).2.2⟩
  · intro j hj
    obtain ⟨_, _, hc, hc'⟩ := hR.transverse j hj
    rw [← hc, ← hc']
    exact ⟨(hRC j).1, (hRC j).2.2⟩

theorem ProtectedNetworkLayout.room_positive_of_margin
    {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (v : V) (j : Fin 3) :
    (L.room v).lower j < (L.room v).upper j := by
  have h := L.roomMargins v j none
  have hN := (L.roomMargins v).nested hg.le j
  simp only [annularGridInterval] at h
  omega

/-- The layout's actual corridor has both registered global endpoints,
with no chart placement assumption beyond reindexing its physical rooms. -/
theorem ProtectedNetworkLayout.linkTubeAttachment
    {V E ι : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (hg : 0 < g)
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (node : ι → HalfOpenLatticeBox 3)
    (roomKey : V → ι) (hKey : ∀ v, roomKey v ∈ I ∧ node (roomKey v) = L.room v) (e : E) :
    TubeEndAttachment I B node (L.corridor e) (L.corridorCore e) (L.axis e) := by
  apply tubeEndAttachment_of_profiles I B node (roomKey (L.left e)) (roomKey (L.right e))
    (hKey _).1 (hKey _).1 (L.roomCore (L.left e)) (L.roomCore (L.right e))
  · rw [(hKey _).2]
    exact L.leftProfile e
  · rw [(hKey _).2]
    exact L.rightProfile e
  · rw [(hKey _).2]
    exact L.room_positive_of_margin hg _ _
  · rw [(hKey _).2]
    exact L.room_positive_of_margin hg _ _
  · rw [(hKey _).2]
    exact (L.roomMargins _).nested hg.le
  · rw [(hKey _).2]
    exact (L.roomMargins _).nested hg.le

/-- The outside end sites of a real attached tube lie in its registered
nodes or outside the actual ambient. This proves free receiving corners
of unrelated native enclosures and stationary collars. -/
theorem TubeEndAttachment.endSites_avoid_foreign_region {ι : Type}
    {I : Finset ι} {B outer core : HalfOpenLatticeBox 3} {node : ι → HalfOpenLatticeBox 3}
    {axis : Fin 3} (A : TubeEndAttachment I B node outer core axis)
    (U : Set (Site 3)) (hU : U ⊆ B.cells) (hAway : ∀ p ∈ I, Disjoint U (node p).cells) :
    Disjoint U (StraightCorridorShell.endSites outer core axis) := by
  apply A.endSites_disjoint.mono_left
  intro x hx
  exact ⟨hU hx, fun ⟨p, hp, hy⟩ => Set.disjoint_left.mp (hAway p hp) hx hy⟩

end ContinuousRectangleTilings
