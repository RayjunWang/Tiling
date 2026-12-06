import Theorems.RectangleTilingsActualBankedCenterCatalogue
import Theorems.RectangleTilingsFinishMachineFromPositiveOutside
import Theorems.RectangleTilingsMachineCollarArrivalReadback

/-! Finish the actual punctured region with the two causal outside worlds,
their original source charges, the fixed bank and the actual machine. -/

set_option autoImplicit false
set_option maxHeartbeats 17000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

theorem finish_banked_machine_with_outside_sources
    {ι τ κ α β : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {events : ℕ} {Q : Finset κ} {old : κ → HalfOpenLatticeBox 3}
    {side width depth insideMargin outsideMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) Q old
      side width depth insideMargin outsideMargin gridGuard)
    {scale collar center : ℕ} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    (key : α ⊕ β ↪ τ)
    (hKeys : ∀ p ∈ J.disjSum E, key p ∈ keys)
    (hAddress : ∀ p ∈ J.disjSum E, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal)))
    {lw rw lb rb minimum parkGap parkMargin slotNeed : ℕ}
    (SL : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (SR : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (plan : BilateralMachineUnaryParking (P := P) T SL SR (projectedLatticeBox A movie)
      ((bankObstacleKeys I).disjSum (J.disjSum E))
      (Sum.elim (W.bankObstacle G.machine) (fun p => (continuingLaneClip YL YR p).footprint))
      parkGap parkMargin minimum slotNeed)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) SL C plan.left.parked)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) SR C plan.right.parked)
    {cutoff capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hHPos : 0 < H)
    {g0 B0 guard sourceMinimum exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 guard (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (guard : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceMinimum exportBound trackSpace trackCount portGuard)
    (hFaceL : GuardedParkingFace SL X.parts.middleInput sourceMinimum trackSpace portGuard)
    (hFaceR : GuardedParkingFace SR X.parts.middleInput sourceMinimum trackSpace portGuard)
    (hPortGuard : 0 ≤ portGuard)
    (hBankGap : budget.numerics.sourceGuard ≤ bankGap) (hBankMargin : budget.numerics.sourceGuard ≤ bankMargin)
    (hParkGap : budget.numerics.sourceGuard ≤ parkGap) (hParkMargin : budget.numerics.sourceGuard ≤ parkMargin)
    (hOuter : max cutoff (max (pad + (M : ℕ)) budget.numerics.sourceGuard) ≤ outsideMargin)
    (hFloor : max cutoff minimum ≤ sourceMinimum)
    (hUpperL : lw ≤ min rawBound oldBound) (hUpperR : rw ≤ min rawBound oldBound)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      G.machine.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ guard) (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    (hOriginal : ∀ p ∈ J.disjSum E,
      CollectorOriginalGeometry (projectedLatticeBox A movie) (continuingLaneClip YL YR p)
        cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hAmbientRoom : ∀ j, ((max (((M : ℕ) + 1) * width) depth +
      budget.numerics.sourceGuard + budget.numerics.sourceGuard : ℕ) : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hCount : C.count = 3 * (M : ℕ)) (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hSources : J.card + E.card + SL.count + SR.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (YL p).cut ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start ∧ S.outsideStart ≤ (YR p).arrival)
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hSourceL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hSourceR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let outsideL := fun p => (XL p).cells ∪ (YL p).cells
    let outsideR := fun p => (XR p).cells ∪ (YR p).cells
    let machineL := fun p => (F.original p).cells ∪ (F.bridge p).cells
    let machineR := fun p => (D.original p).cells ∪ (D.bridge p).cells
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (∀ p ∈ J, outsideL p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideL p)) →
    (∀ p ∈ E, outsideR p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideR p)) →
    (J : Set α).PairwiseDisjoint outsideL → (E : Set β).PairwiseDisjoint outsideR →
    (J.biUnion outsideL ∪ E.biUnion outsideR) ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ J.biUnion outsideL) ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ E.biUnion outsideR) ∩ slabR) S.outsideStart S.rightHeight →
    finiteRegionCharge P (J.biUnion outsideL ∩ slabL) = ∑ p ∈ J, finiteRegionCharge P (sourceL p) →
    finiteRegionCharge P (E.biUnion outsideR ∩ slabR) = ∑ p ∈ E, finiteRegionCharge P (sourceR p) →
    phys ∪ padL ⊆ base \ G.machine.finsetCells → phys ∪ padR ⊆ base \ G.machine.finsetCells →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padL) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padR) ∪ G.machine.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \
      (extrudedRegion movie T.left.lower T.left.width (phys ∪ padL) ∪ Finset.univ.biUnion machineL)) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \
      (extrudedRegion movie T.right.lower T.right.width (phys ∪ padR) ∪ Finset.univ.biUnion machineR)) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base U free phys outsideL outsideR machineL machineR padL padR slabL slabR
    hOutsideL hOutsideR hPairL hPairR hOwner hStageL hStageR hChargeL hChargeR
    hPadL hPadR hExteriorL hExteriorR hCollarL hCollarR
  have hLen : 0 < H + middle + H := by omega
  have hRaw p hp := (hGeom p hp).nested
  have hN (j : Fin 3) :
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ G.machine.lower j ∧
      G.machine.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j := by
    have hg := Int.ofNat_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hOuter) :
      budget.numerics.sourceGuard ≤ outsideMargin)
    obtain ⟨hl, hu⟩ := G.wall j
    exact ⟨by omega, by omega⟩
  obtain ⟨hRoomIn, hPhysicalIn, hTrackIn⟩ := W.actual_movieBank_center_registry X hMachine hRaw G.nested
  obtain ⟨hOutside, hRegistered⟩ := W.literal_banked_center_catalogues G X T J YL E YR bank key hKeys hAddress
    SL SR plan cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard sourceMinimum hOriginal
    hBankGap hBankMargin hParkGap hParkMargin
    (max_le ((le_max_left _ _).trans hOuter) ((le_max_left _ _).trans ((le_max_right _ _).trans hOuter)))
    hFloor hUpperL hUpperR (fun p j hj => (hFaceL.widths p j hj).1) (fun p j hj => (hFaceR.widths p j hj).1) hAmbientRoom
  have hTLeft (p : α) (hp : p ∈ J) : (YL p).cut ≤ T.left.upper := by
    exact (hEarly p hp).2.trans ((T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered)
  have hTRight (p : β) (hp : p ∈ E) : T.right.lower ≤ (YR p).arrival := by
    have hEnd : T.right.upper ≤ S.outsideStart := by
      rw [T.right_upper]
      unfold ScheduledDirectionalMovie.outsideStart
      push_cast
      omega
    exact (T.right.ordered.trans hEnd).trans (hLate p hp).2
  have hCenter := W.tile_registered_center_with_outside_source_balance X T C budget hP hM hLen hGeom hSep hZero
    hMachine G.nested hN hRoomPhysical hGuardPhysical hGuardTrack hMinPhysical hMinTrack hBoundPhysical hBoundTrack
    hCountPhysical J XL YL E XR YR sourceL sourceR SL SR plan.left.parked plan.right.parked F D
    (bankObstacleKeys I) (W.bankObstacle G.machine) hOutside hRegistered hPhysicalIn hTrackIn hAmbient hClock hCount
    hSources hWidth (fun p hp => ⟨hTLeft p hp, hLeft p hp⟩) (fun p hp => ⟨hTRight p hp, hRight p hp⟩)
    hLeftWidth hRightWidth hSourceL hSourceR (fun p hp => (hEarly p hp).1) (fun p hp => (hLate p hp).1)
    hBottom hH hMiddle hHPos G.machinePeriodic hOwner hStageL hStageR hChargeL hChargeR
  rw [outside_and_machine_channels_union] at hCenter
  exact W.finish_machine_from_positive_outside X T C (fun R hR => hM R hR movie) hBottom hH hMiddle hLen hRaw hZero
    J XL YL E XR YR SL SR (bankObstacleKeys I) (W.bankObstacle G.machine) plan F D hCount hLeft hRight
    hEarly hLate hNewLeft hNewRight G.nested
    (fun p hp => (hRoomPhysical p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hRoomIn hPhysicalIn
    hFaceL hFaceR hPortGuard hOutside hRegistered hOutsideL hOutsideR hPairL hPairR hOwner hStageL hStageR
    hPadL hPadR hExteriorL hExteriorR hCollarL hCollarR hCenter

end ContinuousRectangleTilings.ScheduledMovieRealization
