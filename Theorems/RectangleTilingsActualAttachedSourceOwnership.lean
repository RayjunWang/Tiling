import Theorems.RectangleTilingsAttachedCapOriginalOwnership
import Theorems.RectangleTilingsOrdinaryBridgeOwnership
import Theorems.RectangleTilingsUnaryParkingTemporalBounds

/-! In the attached mixed batch, the ordinary originals retain precisely
the run cells of their own literal emitted boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

theorem attachedOrdinaryOriginal_ownership
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    (T : EventInterval) {face : ℤ} {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie face cu cb false U)
    (event : LiteralMoviePorts M movie T.upper eu eb false V)
    {κ : Type} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minWidth : ℕ}
    (R : FixedRunParking M movie A (backwardCapEventKeys cap event) (backwardCapEventSource cap event) J obstacle gap margin)
    (C : LiteralMovieChronology (-T.upper) (-T.lower) M)
    (hCount : C.count = (backwardCapEventKeys cap event).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-T.lower) minWidth)
    (physical : Finset (Site 4)) (native : Finset (Site 3))
    (hRead : physical ∩ extrudedRegion movie T.lower T.width A.finsetCells = extrudedRegion movie T.lower T.width native)
    (hInside : ∀ p, (event.footprint p).finsetCells ⊆ A.finsetCells)
    (hApart : ∀ p, Disjoint (event.footprint p).finsetCells native) (p : Fin event.count) :
    let key : ↥(backwardCapEventKeys cap event) := ⟨.inr p, by simp [backwardCapEventKeys]⟩
    ((D.X key).reflect 0).cells ∩ physical = (event.box p).finsetCells ∩ physical := by
  intro key
  let X := D.X key
  let bay := T.movieOriented false
  have hCut : X.cut = bay.lower := by
    change (D.X key).outgoing.start + ((D.X key).outgoing.width : ℤ) = -T.upper
    rw [D.sourceExact key]
    exact event.orientedParkingClip_end p
  have hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ bay.upper := (D.temporal_bounds key).2.1
  have hFoot : X.outgoing.footprint = event.footprint p := D.Xfoot key
  have hInter (x y : Finset (Site 4)) : reflectRegion movie 0 (x ∩ y) = reflectRegion movie 0 x ∩ reflectRegion movie 0 y := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hClock : 0 - (T.lower + (T.width : ℤ)) = bay.lower := by
    have h := T.width_cast
    change _ = -T.upper
    omega
  have hRead' := congrArg (reflectRegion movie 0) hRead
  rw [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hClock] at hRead'
  rw [← T.movieOriented_width false] at hRead'
  have hOwn := X.owned_cells_eq_original_clip bay A.finsetCells native (reflectRegion movie 0 physical)
    hCut hEnd (hFoot.symm ▸ hInside p) (hFoot.symm ▸ hApart p) hRead'
  have h := congrArg (reflectRegion movie 0) hOwn
  rw [hInter, hInter, reflectRegion_involutive, ← X.reflect_cells] at h
  have hSrc : reflectRegion movie 0 X.outgoing.movieCells = (event.box p).finsetCells := by
    change reflectRegion movie 0 (D.X key).outgoing.movieCells = _
    rw [D.sourceExact key]
    exact backwardCapEventSource_unoriented cap event (.inr p)
  rwa [hSrc] at h

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
