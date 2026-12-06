import Theorems.RectangleTilingsRecodingBoundarySides

/-! Close the exact actual recoder after its two stationary pads and all
its constructive phase slots have been tiled. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout

open BoundaryRetainingLane
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper countBound : ℕ}
  {forward : Bool} {U : Finset (Site 4)} {S : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {B : HalfOpenLatticeBox 3} {κ : Type}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {minimum central gap margin pad terminalMin slotWidth : ℕ}

theorem tile_literalResidual_of_pads_and_phases
    (layout : RecodingLayout S W B J obstacle minimum central gap margin)
    (D : BoundaryRecoderChronology M W pad (terminalMin + (M : ℕ)) slotWidth)
    (lanes : ∀ p : Fin S.count ⊕ Fin S.count,
      BoundaryRetainingLane P (layout.boundaryClip p) W (boundaryInward forward p)
        (D.targetOffset (boundaryInward forward p) (layout.boundaryClip p).phaseGroup) terminalMin)
    (foreign : Finset (Site 3)) (hMinimum : 0 < minimum)
    (hInside : layout.inputRegion ∪ layout.outputRegion ⊆ extrudedRegion movie W.lower W.width (B.finsetCells \ foreign))
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ W.width)
    (hFree : finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ foreign) = 0) :
    let base := B.finsetCells \ foreign
    let left := layout.leftBoundary
    let right := layout.rightBoundary
    let L := layout.leftLane D lanes
    let R := layout.rightLane D lanes
    let BLeft := Finset.univ.biUnion fun p => (left p).footprint.finsetCells
    let BRight := Finset.univ.biUnion fun q => (right q).footprint.finsetCells
    let X := fun p => (L p).bridge
    let Y := fun q => (R q).bridge
    let I := (Finset.univ : Finset (Fin S.count)).disjSum (Finset.univ : Finset (Fin S.count))
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    (finiteRegionCharge (deleteAxisPalette P movie) (base \ BLeft) = 0 →
      FiniteRegionTiling P (extrudedRegion movie W.lower pad (base \ BLeft))) →
    (finiteRegionCharge (deleteAxisPalette P movie) (base \ BRight) = 0 →
      FiniteRegionTiling P (extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear (base \ BRight))) →
    (∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
      let group := I.filter (fun p => (terminal p).phaseGroup = r)
      let old := StraightMovieBridge.continuingCollectorLanes Finset.univ X receive Finset.univ Y emit k
      finiteRegionCharge (deleteAxisPalette P movie) (base \ old) = 0 →
      (∀ level : ℤ, let active := group.filter (fun p => (terminal p).normalStart ≤ level ∧
          level < (terminal p).normalStart + ((terminal p).normalLength : ℤ))
        finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
          (active.biUnion fun p => (terminal p).crossSection) = 0) →
      FiniteRegionTiling P (extrudedRegion movie (D.core.cell k).lower (D.core.cell k).width (base \ old) \
        group.biUnion (fun p => (terminal p).movieCells))) →
    FiniteRegionTiling P (layout.literalResidual foreign) := by
  intro base left right L R BLeft BRight X Y I terminal receive emit fillLeft fillRight fillSlots
  have hL (p : Fin S.count) : (left p).footprint.finsetCells ⊆ base :=
    layout.boundaryClip_footprints_in_free foreign hMinimum hInside (leftBoundaryKey forward p)
  have hR (p : Fin S.count) : (right p).footprint.finsetCells ⊆ base :=
    layout.boundaryClip_footprints_in_free foreign hMinimum hInside (rightBoundaryKey forward p)
  have hLDis : Pairwise fun p q => Disjoint (left p).footprint.finsetCells (left q).footprint.finsetCells :=
    fun _ _ h => layout.boundaryClip_footprints_disjoint (fun he => h (leftBoundaryKey_injective forward _ he))
  have hRDis : Pairwise fun p q => Disjoint (right p).footprint.finsetCells (right q).footprint.finsetCells :=
    fun _ _ h => layout.boundaryClip_footprints_disjoint (fun he => h (rightBoundaryKey_injective forward _ he))
  have hDis (p q : Fin S.count) : Disjoint (left p).footprint.finsetCells (right q).footprint.finsetCells :=
    layout.boundaryClip_footprints_disjoint (boundaryKeys_ne forward p q)
  have hCharge : finiteRegionCharge P (familyBoundary left ∪ familyBoundary right) = 0 := by
    change finiteRegionCharge P (familyBoundary layout.leftBoundary ∪ familyBoundary layout.rightBoundary) = 0
    rw [layout.twoBoundaries_readback]
    exact (layout.clips_disjoint_and_charge_zero hP hM hPeriod).2
  have hTile := tile_boundaryRecoder_from_chosen_lanes D left right L R base hP hM
    hL hR hLDis hRDis hDis hFree hCharge fillLeft fillRight fillSlots
  change FiniteRegionTiling P (extrudedRegion movie W.lower W.width base \ (layout.inputRegion ∪ layout.outputRegion))
  rw [← layout.twoBoundaries_readback]
  exact hTile

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.RecodingLayout
