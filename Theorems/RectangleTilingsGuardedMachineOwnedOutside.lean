import Theorems.RectangleTilingsGuardedMachineActualOutside
import Theorems.RectangleTilingsOwnedOutsideMappedCharge
import Theorems.RectangleTilingsEndpointArrayPlacement

/-! Compile the guarded machine on the actual endpoint placements and
positive outside world. The original run ports already owned by an outside
stream are counted exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem exists_uniform_guardedMachineOnOwnedOutsideStages_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount exportBound : ℕ, ∀ space : ℕ, ∃ arrayGap roomFloor : ℕ,
    ∀ {ι κ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (L R : ArrayBoundary P movie scale)
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (leftPlace : EndpointArrayPlacement G.room false arrayGap L)
      (rightPlace : EndpointArrayPlacement G.room true arrayGap R)
      (E : Finset α) (bridge : α → StraightMovieBridge M movie)
      (F : Finset β) (original : β → PeriodicMovieClip M movie),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    let streams := E.biUnion fun p => (bridge p).cells
    let world := W.wrappedPhysical ∪ streams
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom → L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L (world ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale) (world ∩ slabR) S.outsideStart S.rightHeight →
    streams ∩ W.wrappedPhysical = W.runChannels →
    (F.biUnion fun p => (original p).movieCells) = W.runChannels →
    (∀ p ∈ E, (bridge p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ p ∈ F, (original p).footprint.finsetCells ⊆ base) →
    (E : Set α).PairwiseDisjoint (fun p => (bridge p).cells) →
    (F : Set β).PairwiseDisjoint (fun p => (original p).movieCells) →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P (streams ∩ slabL) + finiteRegionCharge P (streams ∩ slabR) +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨threshold, hThreshold, build⟩ := exists_uniform_guardedMachineOnActualOutsideStages_countFirst_four hP movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hLimit floor
  obtain ⟨C, hC, hFloor, build⟩ := build M hM hLimit floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMinimum, hH, hHDiv, build⟩ := build guard hGuard
  refine ⟨minimum, H, hMinimum, hH, hHDiv, ?_⟩
  intro scale hScale hScalePeriod N
  obtain ⟨maxCount, exportBound, build⟩ := build scale hScale hScalePeriod N
  refine ⟨maxCount, exportBound, ?_⟩
  intro space
  obtain ⟨arrayGap, roomFloor, build⟩ := build space
  refine ⟨arrayGap, roomFloor, ?_⟩
  intro ι κ α β _ A I B kind bottom top mid gap countBound maxWidth expansion a K S W L R events J obs side width depth
    margin outerMargin reserveGap G leftPlace rightPlace E bridge F original base slabL slabR streams world
    hMid hMidH hBottom hCountL hCountR hPhysical hZero hSideL hSideR hOwner hRuns hBridgeIn hOrigIn hBridgePair hOrigPair
    hWidth hWidthPeriod hRoom hRoomWidth hPackWidth hPackDepth hMargin
  let addL := (streams ∩ slabL) \ W.wrappedPhysical
  let addR := (streams ∩ slabR) \ W.wrappedPhysical
  have hReserve (slab : Finset (Site 4)) : world ∩ slab = (W.wrappedPhysical ∩ slab) ∪ ((streams ∩ slab) \ W.wrappedPhysical) := by
    ext u
    simp only [world, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hDisj (slab : Finset (Site 4)) : Disjoint (W.wrappedPhysical ∩ slab) ((streams ∩ slab) \ W.wrappedPhysical) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).1)
  have hAddL := W.mapped_ownedOutside_additions_zero E bridge F original hOwner hRuns hBridgeIn hOrigIn hBridgePair hOrigPair
    (A.lower movie) S.leftHeight
  have hAddR := W.mapped_ownedOutside_additions_zero E bridge F original hOwner hRuns hBridgeIn hOrigIn hBridgePair hOrigPair
    S.outsideStart S.rightHeight
  obtain ⟨X, hX, _⟩ := build W L R addL addR events J obs side width depth margin outerMargin reserveGap G
    leftPlace.tag rightPlace.tag hMid hMidH hBottom hCountL hCountR hPhysical hZero
    (hReserve slabL ▸ hSideL) (hReserve slabR ▸ hSideR) (hDisj slabL) (hDisj slabR) hAddL hAddR
    hWidth hWidthPeriod hRoom hRoomWidth hPackWidth hPackDepth hMargin
    (fun p hp => ⟨leftPlace.side p hp, leftPlace.residue p hp, leftPlace.nested p hp⟩)
    (fun p hp => ⟨rightPlace.side p hp, rightPlace.residue p hp, rightPlace.nested p hp⟩)
    leftPlace.sameRoomSeparated rightPlace.sameRoomSeparated
  exact ⟨X, hX, W.splitMachine_ownedOutside_clips_charge_zero hP hM hBottom hHDiv hMid hH hZero L R G.machine X
    (fun j => (G.nested j).2.1) G.machinePeriodic streams hOwner hSideL hSideR⟩

theorem exists_uniform_guardedMachineOnOwnedOutsideStages_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N space : ℕ, ∃ maxCount arrayGap roomFloor exportBound : ℕ,
    ∀ {ι κ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (L R : ArrayBoundary P movie scale)
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (leftPlace : EndpointArrayPlacement G.room false arrayGap L)
      (rightPlace : EndpointArrayPlacement G.room true arrayGap R)
      (E : Finset α) (bridge : α → StraightMovieBridge M movie)
      (F : Finset β) (original : β → PeriodicMovieClip M movie),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    let streams := E.biUnion fun p => (bridge p).cells
    let world := W.wrappedPhysical ∪ streams
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom → L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L (world ∩ slabL) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale) (world ∩ slabR) S.outsideStart S.rightHeight →
    streams ∩ W.wrappedPhysical = W.runChannels →
    (F.biUnion fun p => (original p).movieCells) = W.runChannels →
    (∀ p ∈ E, (bridge p).outgoing.footprint.finsetCells ⊆ base) →
    (∀ p ∈ F, (original p).footprint.finsetCells ⊆ base) →
    (E : Set α).PairwiseDisjoint (fun p => (bridge p).cells) →
    (F : Set β).PairwiseDisjoint (fun p => (original p).movieCells) →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P (streams ∩ slabL) + finiteRegionCharge P (streams ∩ slabR) +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨D, hD, compile⟩ := exists_uniform_guardedMachineOnOwnedOutsideStages_countFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨minimum, H, hMin, hHPos, hH, build⟩ := build guard hGuard
  refine ⟨minimum, H, hMin, hHPos, hH, fun scale hs ha N space => ?_⟩
  obtain ⟨maxCount, exportBound, build⟩ := build scale hs ha N
  obtain ⟨gap, room, build⟩ := build space
  exact ⟨maxCount, gap, room, exportBound, build⟩

end ContinuousRectangleTilings.ProjectedArray
