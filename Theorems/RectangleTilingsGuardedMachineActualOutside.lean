import Theorems.RectangleTilingsSharedMovieEndpointCarrierGuards
import Theorems.RectangleTilingsExactGuardedArrayMachine
import Theorems.RectangleTilingsSplitMachineSourceCharge

/-! Construct the guarded central machine on the literal endpoint grid
with the exact outside array keys fixed at both seams. -/

set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_uniform_guardedMachineOnActualOutsideStages_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount exportBound : ℕ, ∀ space : ℕ, ∃ arrayGap roomFloor : ℕ,
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (L R : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (assignL assignR : ArrayCarrier P → MovieEndpointTag M events),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom →
    L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts → Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    (∀ p ∈ L.carriers,
      (assignL p).2.1 = false ∧ (assignL p).2.2.val = L.height p % (M : ℕ) ∧
      (arrayFootprint movie (L.atom p) scale).IsNestedIn (G.room (assignL p))) →
    (∀ p ∈ R.carriers,
      (assignR p).2.1 = true ∧ (assignR p).2.2.val = R.height p % (M : ℕ) ∧
      (arrayFootprint movie (R.atom p) scale).IsNestedIn (G.room (assignR p))) →
    ((L.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignL p = assignL q →
      (arrayFootprint movie (L.atom p) scale).SeparatedBy (arrayFootprint movie (L.atom q) scale) (arrayGap : ℤ)) →
    ((R.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignR p = assignR q →
      (arrayFootprint movie (R.atom p) scale).SeparatedBy (arrayFootprint movie (R.atom q) scale) (arrayGap : ℤ)) →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨D, hD, init⟩ := exists_guarded_splitMachine_of_exact_outside_charge_countFirst hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor
  obtain ⟨C, hC, hFloor, init⟩ := init M hM hDM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMin, hHP, hH, init⟩ := init guard hGuard
  refine ⟨minimum, H, hMin, hHP, hH, ?_⟩
  intro scale hs ha N
  obtain ⟨maxCount, exportBound, build⟩ := init scale hs ha N
  refine ⟨maxCount, exportBound, ?_⟩
  intro space
  obtain ⟨arrayGap, roomFloor, build⟩ := build space
  refine ⟨arrayGap, roomFloor, ?_⟩
  intro ι κ _ A I B kind bottom top mid gap countBound maxWidth expansion a K S W L R leftPorts rightPorts
    events J obs side width depth margin outerMargin reserveGap G assignL assignR base slabL slabR
    hMid hML hBottom hL hR hRaw hZero left right hl hr hzL hzR hw hwM hDim hwr hPack hDepth
    hGap hAssignL hAssignR hWithinL hWithinR
  have hLen : 0 < H + mid + H := by omega
  have hPeriod : (M : ℕ) ∣ H + mid + H := dvd_add (dvd_add hH hMid) hH
  have hOutside := W.outsideArrays_mappedChargeEq (fun T hT => hM T hT movie) hBottom hLen hPeriod
    hRaw hZero L R leftPorts rightPorts left right hl hr hzL hzR
  have hDepth' : (footprintPackingWidth (M : ℕ) scale arrayGap maxCount : ℤ) ≤ G.machine.upper 2 - G.machine.lower 2 := by
    rw [G.depthSize]
    exact Int.ofNat_le.mpr hDepth
  have hpL := G.carrierPairwise_of_rooms L assignL arrayGap hGap (fun p hp => (hAssignL p hp).2.2) hWithinL
  have hpR := G.carrierPairwise_of_rooms R assignR arrayGap hGap (fun p hp => (hAssignR p hp).2.2) hWithinR
  obtain ⟨X, hX⟩ := build L R G.machine width S.time.lo (A.lower movie) S.outsideStart mid
    hMid hML hL hR (S.outside_phase_data hBottom hPeriod).2 hOutside hw (Int.natCast_dvd_natCast.mpr hwM)
    hDim hwr G.machinePeriodic G.lateralSize hPack hDepth'
    (G.inputRoomSlots L assignL arrayGap hGap hAssignL) (G.outputRoomSlots R assignR arrayGap hGap hAssignR) hpL hpR
  have hRoom : ∀ j, G.machine.lower j ≤ G.machine.upper j := fun j => (G.nested j).2.1
  exact ⟨X, hX, W.splitMachine_all_source_charge_zero hP hM hBottom hH hMid hHP hZero
    L R leftPorts rightPorts G.machine X hRoom G.machinePeriodic left right hl hr⟩

theorem exists_uniform_guardedMachineOnActualOutsideStages_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N space : ℕ, ∃ maxCount arrayGap roomFloor exportBound : ℕ,
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (L R : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (assignL assignR : ArrayCarrier P → MovieEndpointTag M events),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom →
    L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts → Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    (∀ p ∈ L.carriers,
      (assignL p).2.1 = false ∧ (assignL p).2.2.val = L.height p % (M : ℕ) ∧
      (arrayFootprint movie (L.atom p) scale).IsNestedIn (G.room (assignL p))) →
    (∀ p ∈ R.carriers,
      (assignR p).2.1 = true ∧ (assignR p).2.2.val = R.height p % (M : ℕ) ∧
      (arrayFootprint movie (R.atom p) scale).IsNestedIn (G.room (assignR p))) →
    ((L.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignL p = assignL q →
      (arrayFootprint movie (L.atom p) scale).SeparatedBy (arrayFootprint movie (L.atom q) scale) (arrayGap : ℤ)) →
    ((R.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignR p = assignR q →
      (arrayFootprint movie (R.atom p) scale).SeparatedBy (arrayFootprint movie (R.atom q) scale) (arrayGap : ℤ)) →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨D, hD, compile⟩ := exists_uniform_guardedMachineOnActualOutsideStages_countFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨minimum, H, hMin, hHPos, hH, build⟩ := build guard hGuard
  refine ⟨minimum, H, hMin, hHPos, hH, fun scale hs ha N space => ?_⟩
  obtain ⟨maxCount, exportBound, build⟩ := build scale hs ha N
  obtain ⟨gap, room, build⟩ := build space
  exact ⟨maxCount, gap, room, exportBound, build⟩

theorem exists_uniform_guardedMachineOnActualOutsideStages_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∀ guard : ℤ, 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N space : ℕ, ∃ maxCount arrayGap roomFloor exportBound : ℕ,
    ∀ {ι κ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top mid gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + mid + H) gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (L R : ArrayBoundary P movie scale) (leftPorts rightPorts : Finset (Site 4))
      (events : ℕ) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3) (side width depth margin outerMargin reserveGap : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obs side width depth margin outerMargin reserveGap)
      (assignL assignR : ArrayCarrier P → MovieEndpointTag M events),
    let base := (projectedLatticeBox A movie).finsetCells
    let slabL := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    (M : ℕ) ∣ mid → H ≤ mid → (M : ℕ) ∣ bottom →
    L.carriers.card ≤ N → R.carriers.card ≤ N →
    (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∩ slabL) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (W.wrappedPhysical ∩ slabL) leftPorts → Disjoint (W.wrappedPhysical ∩ slabR) rightPorts →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P leftPorts) = 0 →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P rightPorts) = 0 →
    0 < width → (M : ℕ) ∣ width → (∀ j, (roomFloor : ℤ) ≤ G.machine.upper j - G.machine.lower j) →
    roomFloor ≤ width → footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ width →
    footprintPackingWidth (M : ℕ) scale arrayGap maxCount ≤ depth → arrayGap ≤ margin →
    (∀ p ∈ L.carriers,
      (assignL p).2.1 = false ∧ (assignL p).2.2.val = L.height p % (M : ℕ) ∧
      (arrayFootprint movie (L.atom p) scale).IsNestedIn (G.room (assignL p))) →
    (∀ p ∈ R.carriers,
      (assignR p).2.1 = true ∧ (assignR p).2.2.val = R.height p % (M : ℕ) ∧
      (arrayFootprint movie (R.atom p) scale).IsNestedIn (G.room (assignR p))) →
    ((L.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignL p = assignL q →
      (arrayFootprint movie (L.atom p) scale).SeparatedBy (arrayFootprint movie (L.atom q) scale) (arrayGap : ℤ)) →
    ((R.carriers : Set (ArrayCarrier P)).Pairwise fun p q => assignR p = assignR q →
      (arrayFootprint movie (R.atom p) scale).SeparatedBy (arrayFootprint movie (R.atom q) scale) (arrayGap : ℤ)) →
    ∃ X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R S.time.lo H mid,
      GuardedExactArrayMachineData X C exportBound space maxCount guard ∧
      finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P W.runChannels +
        finiteRegionCharge P (X.forward ∪ X.backward) = 0 := by
  obtain ⟨D, hD, compile⟩ := exists_uniform_guardedMachineOnActualOutsideStages_widthFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor guard hGuard => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  obtain ⟨minimum, H, hMin, hHP, hH, build⟩ := build guard hGuard
  exact ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, build⟩

end ContinuousRectangleTilings.ProjectedArray

