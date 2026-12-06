import Theorems.RectangleTilingsMachineCollarRegistry
import Theorems.RectangleTilingsUniformGroupedUnaryCollar

/-! Run the positive grouped unary solver on the literal guarded machine
ports, its exact live array and physical columns, and real parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 17000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem exists_uniform_positiveGroupedMachineCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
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
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S) {scale : ℕ} {room : HalfOpenLatticeBox 3}
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
      {face : ℤ} {portUpper portCount : ℕ} {forward : Bool} {ports : Finset (Site 4)}
      (T : LiteralMoviePorts M movie face portUpper portCount forward ports)
      {Q : EventInterval} (J fixed : Finset κ) (parked : κ → PeriodicMovieClip M movie)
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
    ∀ (plan : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) T base registry obstacle Q
      Q.upper parkGap parkMargin minWidth slotNeed)
      (residue : Site 3) (g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ) (portGuard : ℤ),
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
        ((Finset.univ.biUnion fun p => (plan.steps.X p).cells) ∪ (Finset.univ.biUnion fun p => (plan.steps.Y p).cells)))) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_uniform_groupedUnaryCollar_withStationary_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hPeriod
  obtain ⟨minPort, minPhysical, C, hPort, hPhysical, hC, hCM, fill⟩ := fill M hM hPeriod
  refine ⟨minPort, minPhysical, C, hPort, hPhysical, hC, hCM, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, fill⟩ := fill a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePeriod, fill⟩ := fill rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePeriod, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := fill physicalBound nativeCount sourceCount
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ _ A I B kind bottom top H middle gap countBound maxWidth expansion oldA K S W scale room L R X
    face portUpper portCount forward ports T Q J fixed parked parkGap parkMargin slotNeed
    base U old native column registry obstacle physical fixedRaw plan residue g0 B0 G sourceWidth exportBound trackSpace
    trackCount portGuard hLen hGeom hSep hZero hMachine hFace hSourceRoom hRoom hRoomWall hRoomOld hRoomParked
    hOldParked hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMax
    hMargin hGap hCountSource hFixedSub hFixed hContact hFixedPair hNeed hLong hWide
  have hSrcGuard : guard ≤ srcGap := (le_add_of_nonneg_right (Int.natCast_nonneg growth)).trans (le_max_left _ _)
  have hRoomWalls (g : ℤ) (hg : g ≤ max guard (clearance : ℤ)) (j : Fin 3) :
      base.lower j + g ≤ room.lower j ∧ room.upper j + g ≤ base.upper j :=
    ⟨(add_le_add_right hg _).trans (hRoomWall j).1, (add_le_add_right hg _).trans (hRoomWall j).2⟩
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
  obtain ⟨hOldCount, hNativeUnion, hNativeNest, hNativeSize, hNativeWall, hNativePair, hNativeCharge⟩ :=
    W.literal_machine_native_geometry X hM hLen hGeom hSep hZero hMachine minPhysical physicalBound nativeCount
      guard hGuard.le hRoom (hRoomWalls guard (le_max_left _ _))
      (fun p hp => (hRoomOld p hp).lower_gap hSrcGuard) hOldGap (hSrcGuard.trans hTrackGap)
      hMinOld hMinTrack hMaxOld hMaxTrack hCountNative
  obtain ⟨hSourceClear, hFixedClear⟩ := hFace.clears_collar_registry room S.time.active old J parked srcGap hSourceRoom
    hTrack hRoomOld hRoomParked hOldParked hTrackGap
  have hClearance : 0 < clearance := by
    have hh : 0 < rim + growth := by dsimp [rim]; omega
    exact hh.trans_le (le_max_right _ _)
  have hPortWalls (p : Fin T.count) (j : Fin 3) : base.lower j + (clearance : ℤ) ≤ (T.footprint p).lower j ∧
      (T.footprint p).upper j + (clearance : ℤ) ≤ base.upper j := by
    have h := hSourceRoom p j
    exact ⟨(hRoomWalls clearance (le_max_right _ _) j).1.trans h.1,
      (add_le_add_left h.2.2 _).trans (hRoomWalls clearance (le_max_right _ _) j).2⟩
  have hRods (p : Fin T.count) := T.stationaryUnaryRod_of_interior base C sourceWidth rawBound clearance hC
    ((le_max_left _ _).trans hSourceMin) hCM hSourceMax hClearance (fun p j hj => (hFace.widths p j hj).1) hPortWalls p
  let inl : ι ⊕ ArrayCarrier P ↪ (ι ⊕ ArrayCarrier P) ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
  let active := native.map inl
  have hGroup : (active.biUnion fun p => (obstacle p).finsetCells) = physical ∪ U.footprintSupport := by
    calc
      _ = (native.biUnion fun p => (column p).finsetCells) := by
        ext u
        simp only [active, Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hu⟩ => ⟨p, hp, hu⟩, fun ⟨p, hp, hu⟩ => ⟨inl p, ⟨p, hp, rfl⟩, hu⟩⟩
      _ = _ := hNativeUnion
  have hActiveSub : active ⊆ registry := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inl_mem_disjSum.mpr hq
  have hActiveCount : active.card ≤ nativeCount := by simpa only [active, Finset.card_map] using hOldCount
  have hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((active.biUnion fun p => (obstacle p).finsetCells) \ (physical ∪ U.footprintSupport)) := by
    rw [hGroup, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hTile := solve plan.parking plan.chronology plan.count plan.steps residue active physical U.footprintSupport
    fixed parked Sum.inr hMargin hGap (fun j => (hRoom j).1.trans ((hRoom j).2.1.trans (hRoom j).2.2))
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hCountSource)
    hActiveCount hActiveSub (fun p _ => (hRods p).nested) (fun p _ => (hRods p).minWidth)
    (fun p _ h => by
      obtain ⟨hl, hr⟩ := T.orientedParkingClip_no_wall_contact base clearance hClearance hPortWalls p
        (T.orientedParkingClip p).normal
      exact (hl (h.resolve_right hr)).elim)
    (fun p _ j hj => ⟨(Int.ofNat_le.mpr ((le_max_right _ _).trans hSourceMin)).trans
      (T.orientedParkingClip_short_lower sourceWidth (fun p j hj => (hFace.widths p j hj).1) p j hj),
      (hRods p).maxWidth j hj⟩)
    (fun p _ => (hRods p).transverse) (fun p _ => (hRods p).normal) (fun p _ => (hRods p).nonspan)
    (fun _ _ _ _ hne => (hFace.pair hne).lower_gap hPortGap) (fun p _ q hq => hSourceClear p q hq)
    hFixed hContact (fun p hp => ⟨Finset.inr_mem_disjSum.mpr (hFixedSub hp), rfl⟩) hFixedPair
    (fun p hp q hq => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      exact hFixedClear p (hFixedSub hp) r hr)
    (fun p => (hNeed _).trans (plan.slot_width _ (plan.count.symm ▸ FixedRunParking.unaryOrder_lt p.property)))
    hLong hWide
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact hNativeNest q hq)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact hNativeSize q hq)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact hNativeWall q hq)
    (fun p hp q hq hne => by
      obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
      exact hNativePair hp' hq' (fun h => hne (congrArg inl h)))
    (hGroup.symm ▸ Finset.Subset.refl _) hPatch hNativeCharge plan.steps.Y rfl
  have hHeightEq : plan.chronology.height = Q.width :=
    Int.ofNat_inj.mp (plan.chronology.height_cast.trans Q.width_cast.symm)
  simpa only [hHeightEq] using hTile

end ContinuousRectangleTilings.ProjectedArray
