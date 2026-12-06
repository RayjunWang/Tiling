import Theorems.RectangleTilingsActualBankedCenterCatalogue
import Theorems.RectangleTilingsUniformActualMachineCollar
import Theorems.RectangleTilingsLiteralParkedMachineExterior

/-! Reuse the real bilateral parking plans on their native collar
registries and fill both collars on their original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 23000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open ScheduledMovieRealization (bankObstacleKeys)
open StraightMovieBridge (continuingLaneClip)
open scoped Classical

theorem exists_uniform_registeredMachineCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C minimumScale : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧
      0 < C ∧ C ≤ (M : ℕ) ∧ 0 < minimumScale ∧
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
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top H middle gap countBound maxWidth expansion oldA K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
        gap countBound maxWidth expansion oldA K}
      (W : ScheduledMovieRealization S)
      {events : ℕ} {Q : Finset κ} {oldRegistry : κ → HalfOpenLatticeBox 3}
      {side gridWidth gridDepth insideMargin outsideMargin gridGuard : ℕ}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q oldRegistry
        side gridWidth gridDepth insideMargin outsideMargin gridGuard)
      {L R : ArrayBoundary P movie scale}
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
      {collar center : ℕ} (T : MachineRecodingTiming M S.time.lo H middle collar center)
      (clock : LiteralMovieChronology T.left.upper T.right.lower M)
      (JL : Finset α) (YL : α → StraightMovieBridge M movie)
      (JR : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ)
      {lw rw lb rb parkGap parkMargin slotNeed : ℕ}
      (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
      (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
      (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
        ((bankObstacleKeys I).disjSum (JL.disjSum JR))
        (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
        parkGap parkMargin minWidth slotNeed)
      (F : MachineCollectorFace (P := P) (minWidth := minWidth) SL clock plan.left.parked)
      (D : MachineCollectorFace (P := P) (minWidth := minWidth) SR clock plan.right.parked)
      (residue : Site 3) (g0 B0 Gclose sourceWidth exportBound trackSpace : ℕ) (portGuard : ℤ),
    let base := projectedLatticeBox A movie
    let U := X.parts.middleInput
    let rooms := bankObstacleKeys I
    let outside := JL.disjSum JR
    let lanes := continuingLaneClip YL YR
    let registry := rooms.disjSum outside
    let obs := Sum.elim (W.bankObstacle G.machine) (fun p => (lanes p).footprint)
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let parkedL := JL.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let parkedR := JR.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    (0 < SL.count → ∃ q : SL.OrientedUnaryParkingPlan (P := P) base registry obs T.left T.left.upper
      parkGap parkMargin minWidth slotNeed,
      (∀ p, F.original p = q.steps.X ⟨p, Finset.mem_univ _⟩) ∧
      ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
        ((Finset.univ.biUnion fun p => (q.steps.Y p).cells).filter fun u => u movie < T.left.upper)) →
    (0 < SR.count → ∃ q : SR.OrientedUnaryParkingPlan (P := P) base registry obs (T.right.movieOriented false)
      (T.right.movieOriented false).upper parkGap parkMargin minWidth slotNeed,
      (∀ p, D.original p = (q.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
      ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
        ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (q.steps.Y p).cells)).filter fun u => T.right.lower ≤ u movie)) →
    (M : ℕ) ∣ collar → (M : ℕ) ≤ collar →
    0 < H + middle + H →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard →
    GuardedParkingFace SL U sourceWidth trackSpace portGuard → GuardedParkingFace SR U sourceWidth trackSpace portGuard →
    roomGap ≤ trackSpace → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    max guard (clearance : ℤ) ≤ (outsideMargin : ℤ) →
    (∀ p ∈ S.time.active, G.machine.SeparatedBy (projectedLatticeBox (B p) movie) srcGap) →
    srcGap ≤ (trackSpace : ℤ) → srcGap ≤ (bankGap : ℤ) → (separation : ℤ) ≤ portGuard → guard ≤ (Gclose : ℤ) →
    minimumPhysical ≤ g0 → minimumPhysical ≤ scale → B0 ≤ physicalBound →
    scale * (M : ℕ) ≤ physicalBound → S.time.active.card + trackCount ≤ nativeCount →
    max C minimumPort ≤ sourceWidth → lw ≤ rawBound → rw ≤ rawBound →
    clearance ≤ parkMargin → srcGap ≤ (parkGap : ℤ) → SL.count + JL.card ≤ sourceCount → SR.count + JR.card ≤ sourceCount →
    (∀ p ∈ outside, key p ∈ keys) →
    (∀ p ∈ outside, (lanes p).footprint.IsNestedIn (bank.box (key p, (lanes p).normal))) →
    (∀ p ∈ outside, StationaryUnaryRod base (lanes p) C rawBound clearance) →
    (∀ p ∈ outside, let n := (lanes p).normal
      ((lanes p).footprint.lower n = base.lower n ∨ (lanes p).footprint.upper n = base.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (lanes p).footprint.upper n - (lanes p).footprint.lower n) →
    (∀ j, need j ≤ slotNeed) →
    (∀ j, height + 2 * ((pad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, max width (fine : ℤ) ≤ base.upper j - base.lower j) →
    physical ∪ parkedL ⊆ base.finsetCells \ G.machine.finsetCells →
    physical ∪ parkedR ⊆ base.finsetCells \ G.machine.finsetCells →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie T.left.lower T.left.width (physical ∪ parkedL) ∪
        Finset.univ.biUnion (fun p => (F.original p).cells ∪ (F.bridge p).cells))) ∧
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width (base.finsetCells \ U.footprintSupport) \
      (extrudedRegion movie T.right.lower T.right.width (physical ∪ parkedR) ∪
        Finset.univ.biUnion (fun p => (D.original p).cells ∪ (D.bridge p).cells))) := by
  obtain ⟨bigD, hD, init⟩ := exists_uniform_actualMachineCollar_four hP movie
  refine ⟨bigD, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minPort, minPhysical, C, minScale, hp, hq, hC, hCM, hs, init⟩ := init M hM hDM
  refine ⟨minPort, minPhysical, C, minScale, hp, hq, hC, hCM, hs, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hp, hf, init⟩ := init a ha haM
  refine ⟨capMin, fineMin, hp, hf, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFine, init⟩ := init rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFine, ?_⟩
  intro growth rim clearance separation need scale hScale physicalBound nativeCount sourceCount trackCount
  obtain ⟨roomGap, roomFloor, guard, width, height, hg, hw, hh, solve⟩ :=
    init scale hScale physicalBound nativeCount sourceCount trackCount
  refine ⟨roomGap, roomFloor, guard, width, height, hg, hw, hh, ?_⟩
  intro srcGap ι κ τ α β _ A I B kind bottom top H middle gap countBound maxWidth expansion oldA K S W
    events Q oldRegistry side gridWidth gridDepth insideMargin outsideMargin gridGuard G L R X collar center T clock
    JL YL JR YR bankMesh phase keys bankSide bankGap bankMargin bank key lw rw lb rb parkGap parkMargin slotNeed SL SR plan F D
    residue g0 B0 Gclose sourceWidth exportBound trackSpace portGuard base U rooms outside lanes registry obs physical parkedL parkedR
    hLinkL hLinkR hPeriod hWidth hLen hGeom hSep hZero hMachine hFaceL hFaceR hArrayGap hArrayRoom
    hOutsideMargin hRoomPhysical hTrackGap hBankGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative
    hSourceMin hSourceMaxL hSourceMaxR hMargin hGap hCountL hCountR hKey hAddress hOutRods hContact hNeed hLong hWide
    hExtSupportL hExtSupportR hExtL hExtR
  let leftTag : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  let rightTag : β ↪ α ⊕ β := ⟨Sum.inr, Sum.inr_injective⟩
  let fixedL := JL.map leftTag
  let fixedR := JR.map rightTag
  have hSubL : fixedL ⊆ outside := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inl_mem_disjSum.mpr hq
  have hSubR : fixedR ⊆ outside := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inr_mem_disjSum.mpr hq
  have hReadL : (fixedL.biUnion fun p => (lanes p).footprint.finsetCells) = parkedL := by
    ext u
    simp only [fixedL, parkedL, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hu⟩
      exact ⟨p, hp, hu⟩
    · rintro ⟨p, hp, hu⟩
      exact ⟨leftTag p, ⟨p, hp, rfl⟩, hu⟩
  have hReadR : (fixedR.biUnion fun p => (lanes p).footprint.finsetCells) = parkedR := by
    ext u
    simp only [fixedR, parkedR, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hu⟩
      exact ⟨p, hp, hu⟩
    · rintro ⟨p, hp, hu⟩
      exact ⟨rightTag p, ⟨p, hp, rfl⟩, hu⟩
  obtain ⟨hBankPair, hBankRoom, hBankPhysical⟩ := W.literal_parked_machine_clearance bank outside lanes key
    hKey (fun _ _ _ _ h => key.injective h) hAddress
  have hRoomWall (j : Fin 3) : base.lower j + max guard (clearance : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + max guard (clearance : ℤ) ≤ base.upper j := by
    obtain ⟨hl, hu⟩ := G.wall j
    change base.lower j + (outsideMargin : ℤ) ≤ G.machine.lower j at hl
    change G.machine.upper j + (outsideMargin : ℤ) ≤ base.upper j at hu
    exact ⟨by omega, by omega⟩
  have hOldParked (p : α ⊕ β) (hp : p ∈ outside) (q : ι) (hq : q ∈ S.time.active) :
      (lanes p).footprint.SeparatedBy (projectedLatticeBox (B q) movie) srcGap :=
    ((hBankPhysical q hq p hp).symm).lower_gap hBankGap
  have hRoomParked (p : α ⊕ β) (hp : p ∈ outside) :
      G.machine.SeparatedBy (lanes p).footprint srcGap := (hBankRoom p hp).lower_gap hBankGap
  obtain ⟨_, hPhysKey, hTrackKey⟩ :=
    W.actual_movieBank_center_registry X hMachine (fun p hp => (hGeom p hp).nested) G.nested
  let native := S.time.active.disjSum U.carriers
  let column := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun p => arrayFootprint movie (U.atom p) scale)
  let small := native.disjSum outside
  let smallObs := Sum.elim column (fun p => (lanes p).footprint)
  have hCoverSmall : ∀ p ∈ small, ∃ q ∈ registry, (smallObs p).IsNestedIn (obs q) := by
    intro p hp
    rcases p with (p | p) | p
    · obtain ⟨q, hq, hn⟩ := hPhysKey p (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
      exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hn⟩
    · obtain ⟨q, hq, hn⟩ := hTrackKey p (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hp))
      exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hn⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hp),
        fun j => ⟨le_rfl, (lanes p).ordered j, le_rfl⟩⟩
  have hOldL := F.exists_short_collar_plan_with_nested_registry T.left small smallObs hCoverSmall hLinkL
  have hOldR := D.exists_short_collar_plan_with_nested_registry T.right small smallObs hCoverSmall hLinkR
  have hNested := X.literal_port_footprints_nested SL SR
  have hPair (fixed : Finset (α ⊕ β)) (hSub : fixed ⊆ outside) :
      (fixed : Set (α ⊕ β)).Pairwise fun p q => (lanes p).footprint.SeparatedBy (lanes q).footprint srcGap :=
    fun p hp q hq hne => (hBankPair (hSub hp) (hSub hq) hne).lower_gap hBankGap
  have left := solve W X SL T.left clock F outside fixedL lanes residue g0 B0 Gclose sourceWidth exportBound trackSpace
    portGuard hOldL hArrayGap hArrayRoom G.machinePeriodic (T.left_width.symm ▸ hPeriod) (T.left_width.symm ▸ hWidth)
    (hReadL.symm ▸ hExtSupportL) (hReadL.symm ▸ hExtL)
    hLen hGeom hSep hZero hMachine hFaceL hNested.1 G.nested hRoomWall hRoomPhysical hRoomParked hOldParked
    hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMaxL
    hMargin hGap (by simpa only [fixedL, Finset.card_map] using hCountL) hSubL
    (fun p hp => hOutRods p (hSubL hp)) (fun p hp => hContact p (hSubL hp)) (hPair fixedL hSubL) hNeed hLong hWide
  have right := solve W X SR T.right clock D outside fixedR lanes residue g0 B0 Gclose sourceWidth exportBound trackSpace
    portGuard hOldR hArrayGap hArrayRoom G.machinePeriodic (T.right_width.symm ▸ hPeriod) (T.right_width.symm ▸ hWidth)
    (hReadR.symm ▸ hExtSupportR) (hReadR.symm ▸ hExtR)
    hLen hGeom hSep hZero hMachine hFaceR hNested.2 G.nested hRoomWall hRoomPhysical hRoomParked hOldParked
    hTrackGap hPortGap hOldGap hMinOld hMinTrack hMaxOld hMaxTrack hCountNative hSourceMin hSourceMaxR
    hMargin hGap (by simpa only [fixedR, Finset.card_map] using hCountR) hSubR
    (fun p hp => hOutRods p (hSubR hp)) (fun p hp => hContact p (hSubR hp)) (hPair fixedR hSubR) hNeed hLong hWide
  exact ⟨hReadL ▸ left, hReadR ▸ right⟩

end ContinuousRectangleTilings.ProjectedArray
