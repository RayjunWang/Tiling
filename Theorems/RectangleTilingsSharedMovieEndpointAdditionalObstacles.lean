import Theorems.RectangleTilingsSharedMovieEndpointGrid

/-! Register later parking without changing the actual machine or its endpoint rooms. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid

variable {ι κ : Type} {M : ℕ+} {events side width depth margin outerMargin guard : ℕ}
  {B : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
  (G : SharedMovieEndpointGrid M events B I O side width depth margin outerMargin guard)

/-- The machine and endpoint rooms have already been fixed. Their exact
geometry is retained when a later parked family is certified clear. -/
def appendObstacles (J : Finset κ) (T : κ → HalfOpenLatticeBox 3)
    (hAway : ∀ q ∈ J, G.machine.SeparatedBy (T q) (guard : ℤ)) :
    SharedMovieEndpointGrid M events B (I.disjSum J) (Sum.elim O T) side width depth margin outerMargin guard where
  machine := G.machine
  room := G.room
  nested := G.nested
  lateralSize := G.lateralSize
  depthSize := G.depthSize
  machinePeriodic := G.machinePeriodic
  wall := G.wall
  originalAvoid := by
    rintro (p | q) h
    · exact G.originalAvoid p (Finset.inl_mem_disjSum.mp h)
    · exact hAway q (Finset.inr_mem_disjSum.mp h)
  roomWidth := G.roomWidth
  roomNested := G.roomNested
  strips := G.strips
  roomPair := G.roomPair

theorem appendObstacles_machine (J : Finset κ) (T : κ → HalfOpenLatticeBox 3)
    (hAway : ∀ q ∈ J, G.machine.SeparatedBy (T q) (guard : ℤ)) :
    (G.appendObstacles J T hAway).machine = G.machine := rfl

theorem appendObstacles_room (J : Finset κ) (T : κ → HalfOpenLatticeBox 3)
    (hAway : ∀ q ∈ J, G.machine.SeparatedBy (T q) (guard : ℤ)) :
    (G.appendObstacles J T hAway).room = G.room := rfl

end ContinuousRectangleTilings.ProjectedArray.SharedMovieEndpointGrid
