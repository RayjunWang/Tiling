import Theorems.RectangleTilingsBilateralOutsideStageReadback
import Theorems.RectangleTilingsCausalOutsideSourceBalance
import Theorems.RectangleTilingsRegisteredLiteralMachineCenter

/-! Read the original outside source sum on the same external records
retimed to the collector, including the physical reflection on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped BigOperators Classical

theorem reflected_outside_source_charge
    {α : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (J : Finset α) (X Y : α → StraightMovieBridge M movie) (source : α → Finset (Site 4))
    (base : Finset (Site 3)) (lo : ℤ) (height : ℕ)
    (hSource : finiteRegionCharge P ((J.biUnion fun p => (X p).cells ∪ (Y p).cells) ∩
      extrudedRegion movie (-(lo + (height : ℤ))) height base) =
      ∑ p ∈ J, finiteRegionCharge P (source p)) :
    finiteRegionCharge P ((J.biUnion fun p => ((X p).reflect 0).cells ∪ ((Y p).reflect 0).cells) ∩
      extrudedRegion movie lo height base) =
      ∑ p ∈ J, finiteRegionCharge P (reflectRegion movie 0 (source p)) := by
  let channels := J.biUnion fun p => (X p).cells ∪ (Y p).cells
  let slab := extrudedRegion movie (-(lo + (height : ℤ))) height base
  have hInter : reflectRegion movie 0 (channels ∩ slab) =
      reflectRegion movie 0 channels ∩ reflectRegion movie 0 slab := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hClock : 0 - (-(lo + (height : ℤ)) + (height : ℤ)) = lo := by omega
  have h := reflected_family_clip_charge (movie := movie) J source (channels ∩ slab) hSource
  rw [hInter] at h
  dsimp only [channels, slab] at h
  rw [reflectRegion_movie_extruded, hClock, reflectRegion_biUnion] at h
  simpa only [reflectRegion_union, reflect_cells] using h

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped BigOperators Classical

theorem splitMachine_outsideSource_sum_zero
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    {α β : Type} (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hPos : 0 < H)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hOrder : ∀ j, room.lower j ≤ room.upper j)
    (hPeriod : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let streamL := J.biUnion fun p => (XL p).cells ∪ (YL p).cells
    let streamR := E.biUnion fun p => (XR p).cells ∪ (YR p).cells
    let left := extrudedRegion movie (A.lower movie) S.leftHeight base
    let right := extrudedRegion movie S.outsideStart S.rightHeight base
    (streamL ∪ streamR) ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ streamL) ∩ left) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ streamR) ∩ right) S.outsideStart S.rightHeight →
    finiteRegionCharge P (streamL ∩ left) = ∑ p ∈ J, finiteRegionCharge P (sourceL p) →
    finiteRegionCharge P (streamR ∩ right) = ∑ p ∈ E, finiteRegionCharge P (sourceR p) →
    (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  intro base streamL streamR left right hOwner hStageL hStageR hChargeL hChargeR
  obtain ⟨hMaskL, hMaskR⟩ := outside_channel_masks T C J XL YL E XR YR hCount hLeft hRight hEarly hLate
  obtain ⟨hSideL, hSideR⟩ := W.positive_outside_with_both_channel_families L R T C J XL YL E XR YR
    hCount hLeft hRight hEarly hLate hStageL hStageR
  have h := W.splitMachine_ownedOutside_clips_charge_zero hP hM hBottom hH hMiddle hPos hZero L R room X
    hOrder hPeriod (streamL ∪ streamR) hOwner hSideL hSideR
  rw [hMaskL, hMaskR, hChargeL, hChargeR] at h
  exact h

theorem tile_registered_center_with_outside_source_balance
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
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
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {lw rw lb rb : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (parkedL : Fin Sₗ.count → PeriodicMovieClip M movie) (parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim parkedL parkedR) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card + Sₗ.count + Sᵣ.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).cut ≤ T.left.upper ∧
      (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, T.right.lower ≤ (YR p).arrival ∧
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start)
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle) (hHPos : 0 < H)
    (hRoomPeriodic : ∀ j, (M : ℤ) ∣ room.upper j - room.lower j) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let outsideL := J.biUnion (fun p => (XL p).cells ∪ (YL p).cells)
    let outsideR := E.biUnion (fun p => (XR p).cells ∪ (YR p).cells)
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (outsideL ∪ outsideR) ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L ((W.wrappedPhysical ∪ outsideL) ∩ slabL)
      (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale) ((W.wrappedPhysical ∪ outsideR) ∩ slabR)
      S.outsideStart S.rightHeight →
    finiteRegionCharge P (outsideL ∩ slabL) = ∑ p ∈ J, finiteRegionCharge P (sourceL p) →
    finiteRegionCharge P (outsideR ∩ slabR) = ∑ p ∈ E, finiteRegionCharge P (sourceR p) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ (W.wrappedPhysical ∪ streams)) := by
  intro base free channelL channelR streams outsideL outsideR slabL slabR hOwner hStageL hStageR hChargeL hChargeR
  have hBalance := W.splitMachine_outsideSource_sum_zero X T C J XL YL E XR YR sourceL sourceR hCount
    (fun p hp => (hLeft p hp).2) (fun p hp => (hRight p hp).2) hEarly hLate
    hP hM hBottom hH hMiddle hHPos hZero (fun j => (hRoom j).2.1) hRoomPeriodic
    hOwner hStageL hStageR hChargeL hChargeR
  have hStart : S.time.lo ≤ T.left.upper :=
    (T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg H)).trans T.left.ordered
  have hEnd : T.right.lower ≤ S.outsideStart := by
    refine T.right.ordered.trans ?_
    rw [T.right_upper]
    unfold ScheduledDirectionalMovie.outsideStart
    push_cast
    omega
  exact W.tile_registered_literal_machine_center X T C budget hP hM hLen hGeom hSep hZero hMachine hRoom
    hRoomWall hRoomPhysical hGuardPhysical hGuardTrack hMinPhysical hMinTrack hBoundPhysical hBoundTrack
    hCountPhysical J XL YL E XR YR sourceL sourceR Sₗ Sᵣ parkedL parkedR F D Q obstacle hOutside hRegistered hRegPhysical
    hRegTrack hAmbient hClock hCount hSources hWidth hLeft hRight hLeftWidth hRightWidth hBalance hL hR
    (fun p hp u hu => (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le ((hEarly p hp).trans hStart))
    (fun p hp u hu => (hEnd.trans (hLate p hp)).trans (((XR p).mem_cells_iff_interval u).mp hu).1)

end ContinuousRectangleTilings.ScheduledMovieRealization
