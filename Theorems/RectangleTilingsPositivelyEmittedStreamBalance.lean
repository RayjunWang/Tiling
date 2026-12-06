import Theorems.RectangleTilingsScheduledStageChargeReadback

/-! Compute the true charge of all emitted streams before any central
phase complement is filled. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem reserveDifference_subset_outside :
    let base := (projectedLatticeBox A movie).finsetCells
    S.wrappedPhysical \ S.rawPhysical ⊆
      extrudedRegion movie (A.lower movie) S.leftHeight base ∪
        extrudedRegion movie S.outsideStart S.rightHeight base := by
  intro base
  rw [S.reserve_difference_cells]
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  let packet := S.packet p
  have hReserve := Finset.mem_sdiff.mp hu |>.1
  have hU := (packet.reserve.mem_finsetCells_iff u).mp hReserve movie
  have hIn := (mem_literalMovie_ambient A movie u).mp (packet.geometry.in_ambient.finsetCells_subset hReserve)
  have hOwner := S.assigned p
  rw [← List.mem_toFinset, S.order_cover] at hOwner
  have hLeft := S.leftHeight_end
  have hRight := S.rightHeight_end
  have hW := packet.geometry.in_band
  change _ ≤ packet.reserve.lower movie ∧ packet.reserve.upper movie ≤ _ at hW
  rcases S.time.run_clear (S.assign p) hOwner with h | h
  · apply Finset.mem_union_right
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    refine ⟨?_, hRight.symm ▸ hIn.2.1, hIn.2.2⟩
    unfold outsideStart
    omega
  · apply Finset.mem_union_left
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hIn.1, hLeft.symm ▸ (show u movie < S.time.lo by omega), hIn.2.2⟩

private theorem charge_of_wrapped_outside
    {P : Finset (Box 4)} (L R raw wrapped ports : Finset (Site 4))
    (hDis : Disjoint L R) (hSub : raw ⊆ wrapped) (hOutside : wrapped \ raw ⊆ L ∪ R)
    (hQExtra : finiteRegionCharge P (wrapped \ raw) = finiteRegionCharge P ports)
    (hRaw : finiteRegionCharge P (L \ raw) + finiteRegionCharge P (R \ raw) = 0) :
    finiteRegionCharge P (L \ wrapped) + finiteRegionCharge P (R \ wrapped) +
      finiteRegionCharge P ports = 0 := by
  let extra := wrapped \ raw
  let Q := finiteRegionCharge P
  have hExtra : (extra ∩ L) ∪ (extra ∩ R) = extra := by
    ext u
    have h := fun hu : u ∈ extra => hOutside hu
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact (Finset.mem_inter.mp hu).1
      · exact (Finset.mem_inter.mp hu).1
    · intro hu
      rcases Finset.mem_union.mp (h hu) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, hr⟩)

  have hSplit := (congrArg Q hExtra).symm.trans
    (finiteRegionCharge_union P (extra ∩ L) (extra ∩ R)
      (hDis.mono Finset.inter_subset_right Finset.inter_subset_right))
  change Q extra = Q (extra ∩ L) + Q (extra ∩ R) at hSplit
  have piece (E : Finset (Site 4)) : Q (E \ raw) = Q (E \ wrapped) + Q (extra ∩ E) := by
    have he : (E \ wrapped) ∪ (extra ∩ E) = E \ raw := by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨hu, hwrap⟩ := Finset.mem_sdiff.mp hu
          exact Finset.mem_sdiff.mpr ⟨hu, fun hr => hwrap (hSub hr)⟩
        · obtain ⟨hu, huE⟩ := Finset.mem_inter.mp hu
          exact Finset.mem_sdiff.mpr ⟨huE, (Finset.mem_sdiff.mp hu).2⟩
      · intro hu
        obtain ⟨huE, huRaw⟩ := Finset.mem_sdiff.mp hu
        by_cases h : u ∈ wrapped
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨h, huRaw⟩, huE⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huE, h⟩)
    have hd : Disjoint (E \ wrapped) (extra ∩ E) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
    exact (congrArg Q he).symm.trans (finiteRegionCharge_union P _ _ hd)
  have reorder {G : Type} [AddCommSemigroup G] (l r x y : G) :
      l + r + (x + y) = (l + x) + (r + y) := add_add_add_comm l r x y
  calc
    Q (L \ wrapped) + Q (R \ wrapped) + Q ports =
        Q (L \ wrapped) + Q (R \ wrapped) +
          (Q (extra ∩ L) + Q (extra ∩ R)) :=
      congrArg (fun t => Q (L \ wrapped) + Q (R \ wrapped) + t)
        (hQExtra.symm.trans hSplit)
    _ = (Q (L \ wrapped) + Q (extra ∩ L)) +
          (Q (R \ wrapped) + Q (extra ∩ R)) := reorder _ _ _ _
    _ = 0 := (congrArg₂ (· + ·) (piece L).symm (piece R).symm).trans hRaw

theorem wrappedOutside_charge_add_runChannels_of_reserves
    (wrapped ports : Finset (Site 4)) (hSubset : S.rawPhysical ⊆ wrapped)
    (hOutside :
      let base := (projectedLatticeBox A movie).finsetCells
      wrapped \ S.rawPhysical ⊆
        extrudedRegion movie (A.lower movie) S.leftHeight base ∪
          extrudedRegion movie S.outsideStart S.rightHeight base)
    (hQExtra : finiteRegionCharge P (wrapped \ S.rawPhysical) = finiteRegionCharge P ports)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    finiteRegionCharge P (L \ wrapped) + finiteRegionCharge P (R \ wrapped) +
      finiteRegionCharge P ports = 0 := by
  intro base L R
  let Q := finiteRegionCharge P
  have hTime := S.time.within
  have hSpan : A.lower movie ≤ S.time.lo ∧ S.time.lo + (length : ℤ) ≤ A.upper movie := ⟨by omega, by omega⟩
  have hRaw := literalFreeInterval_outer_balance A I B movie S.time.lo length S.time.active S.time.active_subset
    hPos hSpan S.time.active_exact hZero (fun R hR => (hM R hR).trans hLength)
  change Q (L \ S.rawPhysical) + Q (R \ S.rawPhysical) = 0 at hRaw
  have hL := S.leftHeight_end
  have hR := S.rightHeight_end
  have hDis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
    have hr := ((mem_extrudedRegion _ _ _ _ _).mp hv).1
    change S.outsideStart ≤ u movie at hr
    change u movie < A.lower movie + (S.leftHeight : ℤ) at hl
    unfold outsideStart at hr
    omega
  exact charge_of_wrapped_outside L R S.rawPhysical wrapped ports hDis
    hSubset hOutside hQExtra hRaw

theorem wrappedOutside_charge_add_runChannels
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    finiteRegionCharge P (L \ S.wrappedPhysical) + finiteRegionCharge P (R \ S.wrappedPhysical) +
      finiteRegionCharge P S.runChannels = 0 := by
  exact S.wrappedOutside_charge_add_runChannels_of_reserves S.wrappedPhysical S.runChannels
    S.raw_subset_wrapped S.reserveDifference_subset_outside S.reserve_difference_charge_eq_runChannels
    hM hLength hPos hZero

private theorem charge_of_matched_stages {G : Type} [AddCommGroup G]
    (l r s m ao ri mi mo : G) (h : (l + ao) + (r + ri) + s = 0)
    (hL : ao + mi = 0) (hR : mo + ri = 0) (hMid : 0 = m + (mi + mo)) :
    l + r + s + m = 0 := by
  linear_combination (norm := abel) h - hL - hR + hMid.symm

/-- The positive central machine needs only its own neutral raw room.
Array joins account for the boundary charges, so this balance does not
use a tiling of any of the remaining phase complements. -/
theorem sourceCharge_zero_of_outside_and_machine_of_reserves {scale : ℕ}
    (wrapped ports : Finset (Site 4)) (hSubset : S.rawPhysical ⊆ wrapped)
    (hOutside :
      let base := (projectedLatticeBox A movie).finsetCells
      wrapped \ S.rawPhysical ⊆
        extrudedRegion movie (A.lower movie) S.leftHeight base ∪
          extrudedRegion movie S.outsideStart S.rightHeight base)
    (hQExtra : finiteRegionCharge P (wrapped \ S.rawPhysical) = finiteRegionCharge P ports)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((wrapped ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((wrapped ∩ R) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (wrapped ∩ L) leftPorts →
    Disjoint (wrapped ∩ R) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P ports +
      finiteRegionCharge P machinePorts = 0 := by
  intro base L R hL hR hDL hDR hMachine hRoom hJoinL hJoinR
  let Q := finiteRegionCharge P
  have hBalance := S.wrappedOutside_charge_add_runChannels_of_reserves wrapped ports hSubset hOutside hQExtra hM hLength hPos hZero
  change Q (L \ wrapped) + Q (R \ wrapped) + Q ports = 0 at hBalance
  have clip (slab physical : Finset (Site 4)) : slab \ (physical ∩ slab) = slab \ physical := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hLeft := hL.literal_punctured_charge hDL
  have hRight := hR.literal_punctured_charge hDR
  have hMiddle : PositiveArrayStage room machineIn machineOut (∅ ∪ machinePorts) middleStart middleHeight := by
    rwa [Finset.empty_union]
  have hMid := hMiddle.literal_punctured_charge (Finset.disjoint_empty_left _)
  simp only [Finset.sdiff_empty, hRoom] at hMid
  change Q (L \ (wrapped ∩ L)) = _ at hLeft
  change Q (R \ (wrapped ∩ R)) = _ at hRight
  rw [clip] at hLeft hRight
  have hEmpty1 : (ArrayBoundary.empty P movie scale).below (A.lower movie) = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  have hEmpty2 : (ArrayBoundary.empty P movie scale).above S.outsideStart S.rightHeight = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.above, arrayOutputTail]
  have hE : finiteRegionCharge P (∅ : Finset (Site 4)) = 0 := by simp [finiteRegionCharge]
  rw [hEmpty1, hE, zero_add] at hLeft
  rw [hEmpty2, hE, add_zero] at hRight
  rw [hLeft, hRight] at hBalance
  exact charge_of_matched_stages _ _ _ _ _ _ _ _ hBalance hJoinL hJoinR hMid

theorem sourceCharge_zero_of_outside_and_machine {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ S.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let R := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((S.wrappedPhysical ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((S.wrappedPhysical ∩ R) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (S.wrappedPhysical ∩ L) leftPorts →
    Disjoint (S.wrappedPhysical ∩ R) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P S.runChannels +
      finiteRegionCharge P machinePorts = 0 := by
  exact S.sourceCharge_zero_of_outside_and_machine_of_reserves S.wrappedPhysical S.runChannels
    S.raw_subset_wrapped S.reserveDifference_subset_outside S.reserve_difference_charge_eq_runChannels
    hM hLength hPos hZero leftOut rightIn machineIn machineOut leftPorts rightPorts machinePorts room
    middleStart middleHeight

end ContinuousRectangleTilings.ScheduledDirectionalMovie
