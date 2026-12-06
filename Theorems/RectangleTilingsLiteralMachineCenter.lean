import Theorems.RectangleTilingsParkedCollectorCenterCatalogueJoin
import Theorems.RectangleTilingsCollectorObstacleReadback
import Theorems.RectangleTilingsMachineNativeColumns
import Theorems.RectangleTilingsStationaryMachineColumns
import Theorems.RectangleTilingsExactGuardedArrayMachine

/-! Tile the actual center of a guarded machine. The bounded native
obstacles are the original stationary holes and the machine's unchanged
array footprints. The full-channel reserve is read on the same clock
as the collector, so sources outside that interval disappear there. -/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
    gap countBound maxWidth expansion a K}
  {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}

/-- The literal fixed native registry consists of actual active holes and
the exact live machine tracks. Its charge and geometry follow from their
original realizations. -/
theorem literal_machine_native_geometry
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (minimum bound count : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j, (projectedLatticeBox A movie).lower j + guard ≤ room.lower j ∧
      room.upper j + guard ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active, room.SeparatedBy (projectedLatticeBox (B p) movie) guard)
    (hGuardPhysical : guard ≤ (G : ℤ)) (hGuardTrack : guard ≤ (trackSpace : ℤ))
    (hMinPhysical : minimum ≤ g0) (hMinTrack : minimum ≤ scale)
    (hBoundPhysical : B0 ≤ bound) (hBoundTrack : scale * (M : ℕ) ≤ bound)
    (hCountPhysical : S.time.active.card + trackCount ≤ count) :
    let U := X.parts.middleInput
    let ambient := projectedLatticeBox A movie
    let phys := fun p => projectedLatticeBox (B p) movie
    let raw := (S.time.active.biUnion fun p => (phys p).finsetCells) ∪ U.footprintSupport
    let key := S.time.active.disjSum U.carriers
    let box := Sum.elim phys (fun p => arrayFootprint movie (U.atom p) scale)
    key.card ≤ count ∧
    (key.biUnion fun p => (box p).finsetCells) = raw ∧
    (∀ p ∈ key, (box p).IsNestedIn ambient) ∧
    (∀ p ∈ key, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ key, ∀ j, ((box p).lower j = ambient.lower j ∨ guard ≤ (box p).lower j - ambient.lower j) ∧
      ((box p).upper j = ambient.upper j ∨ guard ≤ ambient.upper j - (box p).upper j)) ∧
    ((key : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) guard) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ raw) = 0 := by
  intro U ambient phys raw key box
  obtain ⟨hNested, hSizes, hWalls, hPair⟩ := stationary_machine_geometry (S := S) hLen hGeom hSep
  have hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room := by
    intro p hp j
    obtain ⟨hl, hu⟩ := (hMachine.2.1 p hp).2 j
    change room.lower j + (trackSpace : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j at hl
    change (arrayFootprint movie (U.atom p) scale).upper j + (trackSpace : ℤ) ≤ room.upper j at hu
    have hspace : (0 : ℤ) ≤ trackSpace := Int.natCast_nonneg _
    have horder : (arrayFootprint movie (U.atom p) scale).lower j ≤
        (arrayFootprint movie (U.atom p) scale).upper j := by
      apply sub_nonneg.mp
      rw [arrayFootprint_width]
      positivity
    exact ⟨by omega, horder, by omega⟩
  obtain ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hCharge⟩ :=
    U.nativeColumns_with_unchangedPhysical M hM ambient room S.time.active phys minimum bound count guard
      hMinTrack hBoundTrack hGuard ((Nat.add_le_add_left hMachine.1 _).trans hCountPhysical)
      hRoom hRoomWall hTrack (fun p hp q hq hne => (hMachine.2.2.1 hp hq hne).lower_gap hGuardTrack)
      hNested
      (fun p hp j => ⟨(Int.ofNat_le.mpr hMinPhysical).trans (hSizes p hp j).1,
        (hSizes p hp j).2.trans (Int.ofNat_le.mpr hBoundPhysical)⟩)
      (fun p hp j => ⟨(hWalls p hp j).1.imp_right (hGuardPhysical.trans ·),
        (hWalls p hp j).2.imp_right (hGuardPhysical.trans ·)⟩)
      (fun p hp q hq hne => (hPair hp hq hne).lower_gap hGuardPhysical) hRoomPhysical
  have hNeutral := (W.stationary_machine_columns hLen (fun p hp => (hGeom p hp).nested) hZero).1
  exact ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hCharge hNeutral⟩

/-- The collector's stationary complement and clipped bridges are
exactly the restriction of the whole channel world to the center. -/
theorem literal_machine_center_residual
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (hLength : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (bridges firstParts lastParts : Finset (Site 4))
    (hPrefix : ∀ u ∈ firstParts, u movie < T.left.upper)
    (hSuffix : ∀ u ∈ lastParts, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let held := X.parts.middleInput.footprintSupport
    let world := W.wrappedPhysical ∪ ((firstParts ∪ lastParts) ∪ bridges)
    extrudedRegion movie T.left.upper center (base \ held) \ world =
      extrudedRegion movie T.left.upper C.height (base \ (physical ∪ held)) \
        bridges.filter (fun u => T.left.upper ≤ u movie ∧ u movie < T.right.lower) := by
  intro base physical held world
  have hCenter : C.height = center := by
    have h := C.height_cast
    have hr := T.right_lower
    omega
  have hStart : S.time.lo ≤ T.left.upper := by
    have h := T.left.ordered
    rw [T.left_lower] at h
    exact (le_add_of_nonneg_right (Int.natCast_nonneg H)).trans h
  have hEnd : T.left.upper + (center : ℤ) ≤ S.time.lo + ((H + middle + H : ℕ) : ℤ) := by
    rw [← T.right_lower]
    have h := T.right.ordered
    rw [T.right_upper] at h
    push_cast at h ⊢
    omega
  have hRead := (W.stationary_machine_columns hLength hRaw hZero).2 T.left.upper center hStart hEnd
  change W.wrappedPhysical ∩ extrudedRegion movie T.left.upper center base =
    extrudedRegion movie T.left.upper center physical at hRead
  rw [hCenter]
  ext u
  by_cases ht : T.left.upper ≤ u movie ∧ u movie < T.right.lower
  · have ht' : T.left.upper ≤ u movie ∧ u movie < T.left.upper + (center : ℤ) := by
      simpa only [← T.right_lower] using ht
    have hp : u ∉ firstParts := fun hp => (not_lt_of_ge ht.1 (hPrefix u hp)).elim
    have hs : u ∉ lastParts := fun hs => (not_lt_of_ge (hSuffix u hs) ht.2).elim
    have hc := Finset.ext_iff.mp hRead u
    simp only [Finset.mem_inter, mem_extrudedRegion, ht'.1, ht'.2, true_and] at hc
    simp only [world, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      mem_extrudedRegion, ht'.1, ht'.2, ht.2, true_and, and_true, hp, hs, false_or]
    tauto
  · have ht' : ¬ (T.left.upper ≤ u movie ∧ u movie < T.left.upper + (center : ℤ)) := by
      simpa only [← T.right_lower] using ht
    simp only [Finset.mem_sdiff, mem_extrudedRegion]
    exact ⟨fun h => (ht' ⟨h.1.1, h.1.2.1⟩).elim, fun h => (ht' ⟨h.1.1, h.1.2.1⟩).elim⟩

/-- Apply the checked positive collector to the literal middle of the
realized movie. The native obstacle patch is empty and the projected
charge vanishes after subtracting the actual tiled array footprints. -/
theorem tile_literal_machine_center
    (W : ScheduledMovieRealization S)
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {cutoff minimum capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j,
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ room.lower j ∧
      room.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      room.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ G)
    (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    {α β κ : Type}
    (J : Finset α) (F : α → StraightMovieBridge M movie)
    (E : Finset β) (D : β → StraightMovieBridge M movie)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (catalogue : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip F D) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card ≤ sourceCount)
    (hLeft : ∀ p ∈ J, (F p).arrival = (C.cell (actualCollectorReceive F p)).lower ∧
      (F p).arrivalWidth ≤ (C.cell (actualCollectorReceive F p)).width)
    (hRight : ∀ p ∈ E, (D p).cut = (C.cell (actualCollectorEmit D p)).upper ∧
      (D p).outgoing.width ≤ (C.cell (actualCollectorEmit D p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (F p).arrivalWidth ∧ (F p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (D p).outgoing.width ∧ (D p).outgoing.width ≤ oldBound)
    (hCuts : ∀ p ∈ J, (F p).cut ≤ T.left.upper) (hArrivals : ∀ p ∈ E, T.right.lower ≤ (D p).arrival)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (F p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (D p).outgoing.movieCells = 0)
    (firstParts lastParts : Finset (Site 4))
    (hPrefix : ∀ u ∈ firstParts, u movie < T.left.upper)
    (hSuffix : ∀ u ∈ lastParts, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let bridges := (J.biUnion fun p => (F p).cells) ∪ (E.biUnion fun p => (D p).cells)
    let world := W.wrappedPhysical ∪ ((firstParts ∪ lastParts) ∪ bridges)
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) := by
  intro base free bridges world
  let U := X.parts.middleInput
  let ambient := projectedLatticeBox A movie
  let phys (p : ι) := projectedLatticeBox (B p) movie
  let key := S.time.active.disjSum U.carriers
  let box : ι ⊕ ArrayCarrier P → HalfOpenLatticeBox 3 :=
    Sum.elim phys (fun p => arrayFootprint movie (U.atom p) scale)
  let physical := S.time.active.biUnion (fun p => (phys p).finsetCells)
  let raw := physical ∪ U.footprintSupport
  let g := budget.numerics.sourceGuard
  obtain ⟨hCard, hUnion, hNest, hSize, hWall, hBoxes, hZeroRaw⟩ :=
    W.literal_machine_native_geometry X hM hLen hGeom hSep hZero hMachine
      budget.spineMinimum physicalBound physicalCount (g : ℤ) (Int.natCast_nonneg g)
      hRoom hRoomWall hRoomPhysical (Int.ofNat_le.mpr hGuardPhysical) (Int.ofNat_le.mpr hGuardTrack)
      hMinPhysical hMinTrack hBoundPhysical hBoundTrack hCountPhysical
  let actual (p : ↥key) := box p.val
  have hActual : (Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) = raw := by
    change (Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) = physical ∪ U.footprintSupport
    change (Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) =
      (S.time.active.biUnion fun p => (phys p).finsetCells) ∪ U.footprintSupport
    rw [← hUnion]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hu⟩ => ⟨⟨p, hp⟩, hu⟩⟩
  have hOwner (p : ↥key) : ∃ q ∈ Q, (actual p).IsNestedIn (obstacle q) := by
    rcases p with ⟨p | p, hp⟩
    · exact hRegPhysical p (Finset.inl_mem_disjSum.mp hp)
    · exact hRegTrack p (Finset.inr_mem_disjSum.mp hp)
  choose owner hOwnerMem hOwnerNest using hOwner
  have readCatalogue := catalogue.obstacles_of_nested (Finset.univ : Finset ↥key) actual owner
    (fun p _ => hOwnerMem p) (fun p _ => hOwnerNest p)
  have hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun p : ↥key => (actual p).finsetCells) \ raw) := by
    rw [hActual, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hTiles := (budget.tile_center_of_catalogue hP hM C hCount ambient raw J F E D actual readCatalogue
    hAmbient hClock hLeft hRight hLeftWidth hRightWidth
    (by simpa only [Fintype.card_coe] using hCard) hSources
    (fun p => hNest p.val p.property) (fun p => hSize p.val p.property) (fun p => hWall p.val p.property)
    (fun p q hne => hBoxes p.property q.property (fun h => hne (Subtype.ext h)))
    (hActual.symm ▸ Finset.Subset.refl raw) hPatch hZeroRaw hCuts hArrivals sourceL sourceR hSource hL hR).2
  exact (W.literal_machine_center_residual X T C hLen (fun p hp => (hGeom p hp).nested) hZero
    bridges firstParts lastParts hPrefix hSuffix).symm ▸ hTiles

end ContinuousRectangleTilings.ScheduledMovieRealization
