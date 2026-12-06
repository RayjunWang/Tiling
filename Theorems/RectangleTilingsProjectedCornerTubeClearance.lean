import Theorems.RectangleTilingsPreservedCornerReceiver

/-! At a true physical corner, only a registered tube mouth can block the outside site. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- The inner layer is immediately before the actual outside corner
site and retains the same two tangent coordinates. -/
def enclosureFaceInnerCornerSite (R : HalfOpenLatticeBox 3) (axis : Fin 3) (side : Bool) : Site 3 :=
  Function.update R.lower axis (if side then R.lower axis else R.upper axis - 1)

theorem enclosureFaceInnerCornerSite_mem (R : HalfOpenLatticeBox 3) (axis : Fin 3) (side : Bool)
    (hR : ∀ j, R.lower j < R.upper j) : enclosureFaceInnerCornerSite R axis side ∈ R.cells := by
  intro j
  by_cases hj : j = axis
  · subst j
    have h := hR axis
    cases side <;> simp [enclosureFaceInnerCornerSite] <;> omega
  · simpa only [enclosureFaceInnerCornerSite, Function.update_of_ne hj] using And.intro (le_refl (R.lower j)) (hR j)

theorem enclosureFaceInnerCornerSite_adjacent (R : HalfOpenLatticeBox 3) (axis : Fin 3) (side : Bool) :
    WireGridAdjacent (enclosureFaceInnerCornerSite R axis side) (enclosureFaceNeighborSite R axis side) := by
  refine ⟨axis, ?_, fun j hj => ?_⟩
  · cases side <;> simp [enclosureFaceInnerCornerSite, enclosureFaceNeighborSite]
  · simp only [enclosureFaceInnerCornerSite, enclosureFaceNeighborSite, Function.update_of_ne hj]

/-- A straight tube that stays outside a room cannot occupy its
outside corner point unless it has an end site at the inside corner.
The exterior collars handle all other tube axes and tangential approaches. -/
theorem StraightCorridorShell.cornerNeighbor_avoids_core {R outer core : HalfOpenLatticeBox 3}
    {axis : Fin 3} {g : ℤ} (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (normal : Fin 3) (side : Bool) (hR : ∀ j, R.lower j < R.upper j)
    (hOut : Disjoint outer.cells R.cells)
    (hEnd : enclosureFaceInnerCornerSite R normal side ∉ StraightCorridorShell.endSites outer core axis) :
    enclosureFaceNeighborSite R normal side ∉ core.cells := by
  intro hCore
  have hInside := enclosureFaceInnerCornerSite_mem R normal side hR
  have hNon : enclosureFaceInnerCornerSite R normal side ∉ core.cells := by
    intro h
    have hNest := G.nested hg.le
    exact Set.disjoint_left.mp hOut (fun j => ⟨(hNest j).1.trans (h j).1,
      (h j).2.trans_le (hNest j).2.2⟩) hInside
  rcases G.neighbour_mem_collar_or_end hg hNon hCore (enclosureFaceInnerCornerSite_adjacent R normal side) with h | h
  · exact Set.disjoint_left.mp hOut h.1 hInside
  · exact hEnd h

/-- A literal unregistered native corner is safe from any complete
coarse tube whose registered endpoint nodes are disjoint from the
native room. No gap is required between the outer tube and that room. -/
theorem StraightCorridorShell.cornerNeighbor_avoids_unregisteredCore {ι : Type}
    {I : Finset ι} {B R outer core : HalfOpenLatticeBox 3} {node : ι → HalfOpenLatticeBox 3}
    {axis : Fin 3} {g : ℤ} (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (A : TubeEndAttachment I B node outer core axis) (normal : Fin 3) (side : Bool)
    (hR : ∀ j, R.lower j < R.upper j) (hNested : R.IsNestedIn B)
    (hOut : Disjoint outer.cells R.cells) (hPair : ∀ t ∈ I, Disjoint R.cells (node t).cells) :
    enclosureFaceNeighborSite R normal side ∉ core.cells := by
  apply G.cornerNeighbor_avoids_core hg normal side hR hOut
  intro h
  have hu := enclosureFaceInnerCornerSite_mem R normal side hR
  have hB : enclosureFaceInnerCornerSite R normal side ∈ B.cells := fun j =>
    ⟨(hNested j).1.trans (hu j).1, (hu j).2.trans_le (hNested j).2.2⟩
  exact Set.disjoint_left.mp A.endSites_disjoint
    ⟨hB, fun ⟨t, ht, hx⟩ => Set.disjoint_left.mp (hPair t ht) hu hx⟩ h

end ContinuousRectangleTilings
