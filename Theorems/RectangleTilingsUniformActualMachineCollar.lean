import Theorems.RectangleTilingsMachineCollarArrivalReadback

/-! One actual collar is uniformly solved whether its literal source
family is empty or positive. The result uses the real center arrivals. -/

set_option autoImplicit false
set_option maxHeartbeats 18500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_uniform_actualMachineCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C minimumScale : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧ 0 < minimumScale ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ scale : ℕ, minimumScale ≤ scale →
    ∀ physicalBound nativeCount sourceCount trackCount : ℕ,
    ∃ roomGap roomFloor : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S) {room : HalfOpenLatticeBox 3}
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
      {face : ℤ} {portUpper portCount : ℕ} {forward : Bool} {ports : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face portUpper portCount forward ports)
      (Q : EventInterval) {start finish : ℤ} (chronology : LiteralMovieChronology start finish M)
      {destination : Fin T.count → PeriodicMovieClip M movie}
      (F : MachineCollectorFace (P := P) (minWidth := minWidth) T chronology destination)
      (J fixed : Finset κ) (parked : κ → PeriodicMovieClip M movie)
      {parkGap parkMargin slotNeed : ℕ},
    let base := projectedLatticeBox A movie
    let U := X.parts.middleInput
    let old := fun p => projectedLatticeBox (B p) movie
    let native := S.time.active.disjSum U.carriers
    let column := Sum.elim old (fun p => arrayFootprint movie (U.atom p) scale)
    let registry := native.disjSum J
    let obstacle := Sum.elim column (fun p => (parked p).footprint)
    let physical := S.time.active.biUnion fun p => (old p).finsetCells
    let fixedRaw := fixed.biUnion (fun q => (parked q).footprint.finsetCells)
    ∀ (residue : Site 3) (g0 B0 G sourceWidth exportBound trackSpace : ℕ) (portGuard : ℤ),
    (0 < T.count → ∃ plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T base registry obstacle
      (Q.movieOriented forward) (Q.movieOriented forward).upper parkGap parkMargin minWidth slotNeed,
      (∀ p : Fin T.count, F.original p = if forward then plan.steps.X ⟨p, Finset.mem_univ _⟩
        else (plan.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      let short := Finset.univ.biUnion fun p => (plan.steps.Y p).cells
      let ambient := if forward then short else reflectRegion movie 0 short
      let window := fun u : Site 4 => if forward then u movie < Q.upper else Q.lower ≤ u movie
      (Finset.univ.biUnion fun p => (F.bridge p).cells).filter window = ambient.filter window) →
    roomGap ≤ trackSpace → (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    (∀ j, (M : ℤ) ∣ room.upper j - room.lower j) →
    (M : ℕ) ∣ Q.width → (M : ℕ) ≤ Q.width →
    physical ∪ fixedRaw ⊆ base.finsetCells \ room.finsetCells →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ fixedRaw) ∪ room.finsetCells)) →
    0 < H + middle + H →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard →
    GuardedParkingFace T U sourceWidth trackSpace portGuard →
    (∀ p, (T.orientedParkingClip p).footprint.IsNestedIn room) →
    room.IsNestedIn base →
    (∀ j, base.lower j + max guard (clearance : ℤ) ≤ room.lower j ∧
      room.upper j + max guard (clearance : ℤ) ≤ base.upper j) →
    (∀ p ∈ S.time.active, room.SeparatedBy (old p) srcGap) →
    (∀ p ∈ J, room.SeparatedBy (parked p).footprint srcGap) →
    (∀ p ∈ J, ∀ q ∈ S.time.active, (parked p).footprint.SeparatedBy (old q) srcGap) →
    srcGap ≤ (trackSpace : ℤ) → (separation : ℤ) ≤ portGuard → guard ≤ (G : ℤ) →
    minimumPhysical ≤ g0 → minimumPhysical ≤ scale → B0 ≤ physicalBound →
    scale * (M : ℕ) ≤ physicalBound → S.time.active.card + trackCount ≤ nativeCount →
    max C minimumPort ≤ sourceWidth → portUpper ≤ rawBound →
    clearance ≤ parkMargin → srcGap ≤ (parkGap : ℤ) → T.count + fixed.card ≤ sourceCount →
    fixed ⊆ J →
    (∀ p ∈ fixed, StationaryUnaryRod base (parked p) C rawBound clearance) →
    (∀ p ∈ fixed, let n := (parked p).normal
      ((parked p).footprint.lower n = base.lower n ∨ (parked p).footprint.upper n = base.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (parked p).footprint.upper n - (parked p).footprint.lower n) →
    ((fixed : Set κ).Pairwise fun p q => (parked p).footprint.SeparatedBy (parked q).footprint srcGap) →
    (∀ j, need j ≤ slotNeed) →
    (∀ j, height + 2 * ((pad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, max width (fine : ℤ) ≤ base.upper j - base.lower j) →
    FiniteRegionTiling P (extrudedRegion movie Q.lower Q.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie Q.lower Q.width (physical ∪ fixedRaw) ∪
        Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) := by
  obtain ⟨D₁, hD₁, grouped⟩ := exists_uniform_positiveGroupedMachineCollar_four hP movie
  obtain ⟨D₂, hD₂, zero⟩ := exists_uniform_positive_zeroPortMachineCollar_four hP movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hPeriod
  obtain ⟨minPort, minPhysical, C, hPort, hPhysical, hC, hCM, grouped⟩ :=
    grouped M hM ((le_max_left _ _).trans hPeriod)
  obtain ⟨minimumScale, hScale, zero⟩ := zero M hM ((le_max_right _ _).trans hPeriod)
  refine ⟨minPort, minPhysical, C, minimumScale, hPort, hPhysical, hC, hCM, hScale, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, grouped⟩ := grouped a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePeriod, grouped⟩ := grouped rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePeriod, ?_⟩
  intro growth rim clearance separation need scale hScale physicalBound nativeCount sourceCount trackCount
  obtain ⟨roomGap, roomFloor, zero⟩ := zero scale hScale trackCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := grouped physicalBound nativeCount sourceCount
  refine ⟨roomGap, roomFloor, guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ _ A I B kind bottom top H middle gap countBound maxWidth expansion oldA K S W room L R X
    face portUpper portCount forward ports T Q start finish chronology destination F J fixed parked parkGap parkMargin slotNeed
    base U old native column registry obstacle physical fixedRaw residue g0 B0 G sourceWidth exportBound trackSpace
    portGuard hPlan hZeroGap hZeroFloor hRoomPeriodic hQPeriod hQWidth hExteriorSupport hExterior
    hLen hGeom hSep hZero hMachine hFace hSourceRoom hRoom hRoomWall hRoomOld hRoomParked
    hOldParked hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMax
    hMargin hGap hCountSource hFixedSub hFixed hContact hFixedPair hNeed hLong hWide
  by_cases hPos : 0 < T.count
  · obtain ⟨plan, hOriginal, hArrival⟩ := hPlan hPos
    apply F.tile_collars_of_literal_parking Q plan (base.finsetCells \ U.footprintSupport) (physical ∪ fixedRaw)
      hOriginal hArrival
    have ht := solve W X T J fixed parked plan residue g0 B0 G sourceWidth exportBound trackSpace trackCount portGuard
      hLen hGeom hSep hZero hMachine hFace hSourceRoom hRoom hRoomWall hRoomOld hRoomParked hOldParked hTrackGap hPortGap
      hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMax hMargin hGap hCountSource hFixedSub
      hFixed hContact hFixedPair hNeed hLong hWide
    simpa only [Q.movieOriented_width] using ht
  · have noKeys : (Finset.univ : Finset (Fin T.count)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p _
      exact hPos (Nat.zero_lt_of_lt p.isLt)
    rw [noKeys, Finset.biUnion_empty, Finset.union_empty]
    exact zero X sourceWidth exportBound trackSpace portGuard base.finsetCells (physical ∪ fixedRaw) hMachine
      hZeroGap hZeroFloor hRoomPeriodic hExteriorSupport hRoom.finsetCells_subset hExterior Q.lower Q.width hQPeriod hQWidth

end ContinuousRectangleTilings.ProjectedArray
