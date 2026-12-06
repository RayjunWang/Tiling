import Theorems.RectangleTilingsActualAttachedCapPrefix
import Theorems.RectangleTilingsActualCapThroughBirth
import Theorems.RectangleTilingsActualOrdinaryBirthPlacement

/-! Preserve the actual cap inventory and the first ordinary cohort
through the cap-adjacent birth and its reflected waiting representative. -/

set_option autoImplicit false
set_option maxHeartbeats 16500000
set_option maxRecDepth 13000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.CausalOrdinaryArrayState

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held next : ArrayBoundary P movie scale} {k : ℕ}

def transfer (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held)
    (hPhase : held.PhaseMatched M next) :
    CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k next where
  ordinary := X.ordinary
  catalogue := X.catalogue
  split := hPhase.1.symm.trans X.split
  ordinaryOrigin := X.ordinaryOrigin
  slots := X.slots
  arrays := X.arrays
  placement := by
    obtain ⟨place, hAt⟩ := X.placement
    have h : (if reverse then held.waitingDual M else held).PhaseMatched M
        (if reverse then next.waitingDual M else next) := by
      cases reverse
      · exact hPhase
      · exact hPhase.waitingDual M
    exact ⟨place.transfer h, fun p hp e he => hAt p (h.1.symm ▸ hp) e he⟩

end ContinuousRectangleTilings.ProjectedArray.CausalOrdinaryArrayState

namespace ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth

open ProjectedArray
open scoped Classical

theorem carries_first_cap_array {σ ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {V : EventInterval} {events : ℕ}
    {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {event : Fin events}
    {mesh scale arrayGap width sourceBound arrayBound maxCuts reserve stationGuard : ℕ} {guard : ℤ}
    {native : Finset (Site 4)} {capLanes : Finset (Site 3)} {boxes : σ → HalfOpenLatticeBox 3}
    {exitKeys : Finset ι} {exitBoxes : ι → HalfOpenLatticeBox 3} (cap : ArrayBoundary P movie scale)
    (Q : ActualOrdinaryBirth P M movie B V true room event mesh scale arrayGap width sourceBound
      arrayBound maxCuts reserve stationGuard guard native (cap.footprintSupport ∪ capLanes) boxes exitKeys exitBoxes)
    (initial : CausalOrdinaryArrayState room true mesh arrayGap maxCuts arrayBound
      (cap.waitingDual M) 0 (cap.waitingDual M))
    (hIndex : event.val = 0) (hScale : 0 < scale) (hPeriod : (M : ℕ) ∣ V.width)
    (hWidth : (M : ℕ) ≤ V.width)
    (hRoom : Pairwise fun a b => (room a).SeparatedBy (room b) 1)
    (hArrayInside : cap.footprintSupport ⊆ B.finsetCells)
    (hApart : Disjoint cap.footprintSupport Q.born.footprintSupport)
    (runPorts : Finset (Site 4))
    (hRun : runPorts ⊆ native ∩ extrudedRegion movie V.lower V.width B.finsetCells)
    (hClear : Disjoint (reflectRegion movie 0
      ((native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
        ((Q.ports ∪ runPorts) ∪ extrudedRegion movie V.lower V.width capLanes)))
      (extrudedRegion movie (-V.upper) V.width (cap.waitingDual M).footprintSupport)) :
    let reserveCells := (native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
        ((Q.ports ∪ runPorts) ∪ extrudedRegion movie V.lower V.width capLanes)
    ∃ input output : ArrayBoundary P movie scale,
      PositiveArrayStage B.finsetCells input output reserveCells V.lower V.width ∧
      output.PhaseMatched M cap ∧
      input.carriers = cap.carriers ∪ Q.born.carriers ∧
      Nonempty (CausalOrdinaryArrayState room true mesh arrayGap maxCuts arrayBound
        (cap.waitingDual M) 1 (input.waitingDual M)) := by
  intro reserveCells
  let held := cap.waitingDual M
  have hHeldFoot : held.footprintSupport = cap.footprintSupport := cap.waitingDual_footprintSupport M
  have hFit : held.Fits held.footprintSupport V.width :=
    fun p hp => ⟨(Nat.sub_le _ _).trans hWidth,
      Finset.subset_biUnion_of_mem (fun q : ArrayCarrier P => (arrayFootprint movie (held.atom q) scale).finsetCells) hp⟩
  have hBorn : Q.born.Fits Q.born.footprintSupport V.width :=
    fun p hp => ⟨(Q.strict p hp).le,
      Finset.subset_biUnion_of_mem (fun q : ArrayCarrier P => (arrayFootprint movie (Q.born.atom q) scale).finsetCells) hp⟩
  have hDis : Disjoint held.footprintSupport Q.born.footprintSupport := by
    rw [hHeldFoot]
    exact hApart
  have hInside : held.footprintSupport ⊆ B.finsetCells := by
    rw [hHeldFoot]
    exact hArrayInside
  have hEnd : 0 - (V.lower + (V.width : ℤ)) = -V.upper := by
    have h := V.width_cast
    omega
  have hReflectUnion (a b : Finset (Site 4)) :
      reflectRegion movie 0 (a ∪ b) = reflectRegion movie 0 a ∪ reflectRegion movie 0 b := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_union]
  have hReflectInter (a b : Finset (Site 4)) :
      reflectRegion movie 0 (a ∩ b) = reflectRegion movie 0 a ∩ reflectRegion movie 0 b := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hRunUnion : reserveCells = (native ∩ extrudedRegion movie V.lower V.width B.finsetCells) ∪
      (Q.ports ∪ extrudedRegion movie V.lower V.width capLanes) := by
    dsimp only [reserveCells]
    rw [show Q.ports ∪ runPorts ∪ extrudedRegion movie V.lower V.width capLanes =
      runPorts ∪ (Q.ports ∪ extrudedRegion movie V.lower V.width capLanes) by ac_rfl,
      ← Finset.union_assoc, Finset.union_eq_left.mpr hRun]
  have hPositive : PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) Q.born
      (reflectRegion movie 0 reserveCells ∪ extrudedRegion movie (-V.upper) V.width held.footprintSupport)
      (-V.upper) V.width := by
    have hSources : Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) =
        reflectRegion movie 0 Q.ports := by
      simpa only [Bool.not_true, Bool.false_eq_true, if_false] using Q.sources.orientedParkingClip_familyCover
    rw [hRunUnion, hReflectUnion, hReflectInter, hReflectUnion, reflectRegion_movie_extruded,
      reflectRegion_movie_extruded, hEnd, hHeldFoot, ← hSources]
    have hQ := Q.positive
    simp only [Bool.not_true, if_true, EventInterval.movieOriented_width] at hQ
    change PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) Q.born
      ((reflectRegion movie 0 native ∩ extrudedRegion movie (-V.upper) V.width B.finsetCells) ∪
        extrudedRegion movie (-V.upper) V.width (cap.footprintSupport ∪ capLanes) ∪
        Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells)) (-V.upper) V.width at hQ
    have hUnion : extrudedRegion movie (-V.upper) V.width (cap.footprintSupport ∪ capLanes) =
        extrudedRegion movie (-V.upper) V.width cap.footprintSupport ∪
          extrudedRegion movie (-V.upper) V.width capLanes := by
      ext u
      simp only [mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [hUnion] at hQ
    have hMask : (reflectRegion movie 0 native ∩ extrudedRegion movie (-V.upper) V.width B.finsetCells) ∪
        (extrudedRegion movie (-V.upper) V.width cap.footprintSupport ∪
          extrudedRegion movie (-V.upper) V.width capLanes) ∪
        Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) =
        (reflectRegion movie 0 native ∩ extrudedRegion movie (-V.upper) V.width B.finsetCells) ∪
          (Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) ∪
            extrudedRegion movie (-V.upper) V.width capLanes) ∪
          extrudedRegion movie (-V.upper) V.width cap.footprintSupport := by ac_rfl
    rw [← hMask]
    exact hQ
  obtain ⟨hStage, hOutput, hInput⟩ := PositiveArrayStage.reflectBirth_withActualCap V cap Q.born hScale hPeriod
    hFit hBorn hDis hInside hClear hPositive
  let next := held.spatialUnion Q.born hFit hBorn hDis
  have hBornTags : ∀ z : Q.catalogue.Slot, (Q.catalogue.owner z).1 = some event := by
    intro z
    rw [Q.owner]
    rfl
  obtain ⟨place, hPlace⟩ := Q.exists_birthPlacement hPeriod
  let state := initial.afterBirth (next := next) event hIndex Q.catalogue hBornTags Q.cut_count Q.local_count hRoom
    ⟨place, hPlace⟩ (ArrayBoundary.disjointCarriers hFit hBorn hDis hScale) rfl
    (fun p hp => by
      change Nat.ModEq M (if p ∈ held.carriers then held.height p else Q.born.height p) (held.height p)
      rw [if_pos hp])
    (fun p hp => by
      have hn := fun he => Finset.disjoint_left.mp (ArrayBoundary.disjointCarriers hFit hBorn hDis hScale) he hp
      change (if p ∈ held.carriers then held.height p else Q.born.height p) = Q.born.height p
      exact if_neg hn)
  exact ⟨next.reflectHeight V.width, held.reflectHeight V.width, hStage, hOutput, rfl,
    ⟨state.transfer (ArrayBoundary.phaseMatched_symm hInput)⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags.ActualOrdinaryBirth
