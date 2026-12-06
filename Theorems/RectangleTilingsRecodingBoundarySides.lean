import Theorems.RectangleTilingsChosenBoundaryRecoder

/-! Read a selected literal recoder as the two actual boundary families
consumed by the complete positive interior assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

open BoundaryRetainingLane

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} {S : LiteralMoviePorts M movie face upper bound forward U}
  {W : EventInterval} {B : HalfOpenLatticeBox 3} {κ : Type}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin : ℕ}
  (L : RecodingLayout S W B J obstacle minimum central gap margin)

def leftBoundaryKey (forward : Bool) {n : ℕ} (p : Fin n) : Fin n ⊕ Fin n :=
  if forward then .inl p else .inr p

def rightBoundaryKey (forward : Bool) {n : ℕ} (p : Fin n) : Fin n ⊕ Fin n :=
  if forward then .inr p else .inl p

noncomputable def leftBoundary (p : Fin S.count) : PeriodicMovieClip M movie :=
  L.boundaryClip (leftBoundaryKey forward p)

noncomputable def rightBoundary (p : Fin S.count) : PeriodicMovieClip M movie :=
  L.boundaryClip (rightBoundaryKey forward p)

theorem leftBoundaryKey_injective (direction : Bool) (n : ℕ) :
    Function.Injective (leftBoundaryKey direction (n := n)) := by
  cases direction <;> intro p q h
  · exact Sum.inr.inj h
  · exact Sum.inl.inj h

theorem rightBoundaryKey_injective (direction : Bool) (n : ℕ) :
    Function.Injective (rightBoundaryKey direction (n := n)) := by
  cases direction <;> intro p q h
  · exact Sum.inl.inj h
  · exact Sum.inr.inj h

theorem boundaryKeys_ne (direction : Bool) {n : ℕ} (p q : Fin n) :
    leftBoundaryKey direction p ≠ rightBoundaryKey direction q := by
  cases direction <;> simp [leftBoundaryKey, rightBoundaryKey]

theorem twoBoundaries_readback :
    familyBoundary L.leftBoundary ∪ familyBoundary L.rightBoundary = L.inputRegion ∪ L.outputRegion := by
  cases forward
  · exact Finset.union_comm _ _
  · rfl

variable {pad terminalMin slotWidth : ℕ}
  (D : BoundaryRecoderChronology M W pad (terminalMin + (M : ℕ)) slotWidth)
  (lanes : ∀ p : Fin S.count ⊕ Fin S.count,
    BoundaryRetainingLane P (L.boundaryClip p) W (boundaryInward forward p)
      (D.targetOffset (boundaryInward forward p) (L.boundaryClip p).phaseGroup) terminalMin)

noncomputable def leftLane (p : Fin S.count) :
    BoundaryRetainingLane P (L.leftBoundary p) W true (D.targetOffset true (L.leftBoundary p).phaseGroup) terminalMin := by
  cases forward
  · exact lanes (.inr p)
  · exact lanes (.inl p)

noncomputable def rightLane (p : Fin S.count) :
    BoundaryRetainingLane P (L.rightBoundary p) W false (D.targetOffset false (L.rightBoundary p).phaseGroup) terminalMin := by
  cases forward
  · exact lanes (.inl p)
  · exact lanes (.inr p)

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

