import Theorems.RectangleTilingsRealizedPhysicalGeometry
import Theorems.RectangleTilingsRealizedMovieRestoration
import Theorems.RectangleTilingsPositivelyEmittedStreamBalance

/-! The actual complete run shells account for their exact positive
replacement and lie outside the stationary collector. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace ContinuousRectangleTilings

open ProjectedArray

theorem ScheduledRunPortPacket.reserve_difference_charge_eq_ports
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band) :
    finiteRegionCharge P (R.reserve.finsetCells \ B.finsetCells) = finiteRegionCharge P R.ports := by
  have hSub : R.ports ⊆ R.reserve.finsetCells \ B.finsetCells := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨R.footprint (Finset.mem_union_right _ hu),
      fun hb => Finset.disjoint_left.mp R.avoids_hole hb hu⟩
  have hZ := R.positive.charge_eq_zero
  change finiteRegionCharge P (R.reserve.finsetCells \ (B.finsetCells ∪ R.ports)) = 0 at hZ
  have hPieces : R.reserve.finsetCells \ (B.finsetCells ∪ R.ports) =
      (R.reserve.finsetCells \ B.finsetCells) \ R.ports := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hPieces, finiteRegionCharge_sdiff_of_subset _ _ _ hSub] at hZ
  exact sub_eq_zero.mp hZ

namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
  (R : ScheduledMovieRealization S)

theorem reserve_difference_cells :
    R.wrappedPhysical \ R.rawPhysical =
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells \ (B p.val).finsetCells) := by
  ext u
  simp only [wrappedPhysical, rawPhysical, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, hRaw⟩
    cases hr : (kind p).isBaseRun
    · exact False.elim (hRaw ⟨p, hp, R.physicalBox_eq_native p hr ▸ hu⟩)
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : R.physicalBox p = (R.packet r).reserve := R.physicalBox_eq_run r
      rw [he] at hu
      exact ⟨r, mem_physicalRunInventory r, hu, fun hb => hRaw ⟨p, hp, hb⟩⟩
  · rintro ⟨r, _, hu, hHole⟩
    have he : R.physicalBox r.val = (R.packet r).reserve := R.physicalBox_eq_run r
    refine ⟨⟨r.val, r.property.1, he.symm ▸ hu⟩, ?_⟩
    rintro ⟨p, hp, hb⟩
    by_cases h : r.val = p
    · exact hHole (h.symm ▸ hb)
    · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp h) hu hb

theorem reserve_difference_charge_eq_runChannels :
    finiteRegionCharge P (R.wrappedPhysical \ R.rawPhysical) = finiteRegionCharge P R.runChannels := by
  rw [R.reserve_difference_cells]
  let runs := physicalRunInventory I kind
  let diff (p : PhysicalRunIndex I kind) := (R.packet p).reserve.finsetCells \ (B p.val).finsetCells
  have hDiff : finiteRegionCharge P (runs.biUnion diff) = ∑ p ∈ runs, finiteRegionCharge P (diff p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (R.run_disjoint hn).mono Finset.sdiff_subset Finset.sdiff_subset)
  have hPorts : finiteRegionCharge P R.runChannels = ∑ p ∈ runs, finiteRegionCharge P (R.packet p).ports := by
    unfold finiteRegionCharge runChannels
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (R.run_disjoint hn).mono (fun _ hu => (R.packet _).footprint (Finset.mem_union_right _ hu))
        (fun _ hu => (R.packet _).footprint (Finset.mem_union_right _ hu)))
  rw [hDiff, hPorts]
  exact Finset.sum_congr rfl (fun p _ => (R.packet p).reserve_difference_charge_eq_ports)

theorem reserveDifference_subset_outside :
    let base := (projectedLatticeBox A movie).finsetCells
    R.wrappedPhysical \ R.rawPhysical ⊆
      extrudedRegion movie (A.lower movie) S.leftHeight base ∪
        extrudedRegion movie S.outsideStart S.rightHeight base := by
  intro base
  rw [R.reserve_difference_cells]
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  let packet := R.packet p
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
    unfold ScheduledDirectionalMovie.outsideStart
    omega
  · apply Finset.mem_union_left
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hIn.1, hLeft.symm ▸ (show u movie < S.time.lo by omega), hIn.2.2⟩

theorem sourceCharge_zero_of_outside_and_machine {scale : ℕ}
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hLength : (M : ℕ) ∣ length)
    (hPos : 0 < length) (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (leftOut rightIn machineIn machineOut : ArrayBoundary P movie scale)
    (leftPorts rightPorts machinePorts : Finset (Site 4))
    (room : Finset (Site 3)) (middleStart : ℤ) (middleHeight : ℕ) :
    let base := (projectedLatticeBox A movie).finsetCells
    let L := extrudedRegion movie (A.lower movie) S.leftHeight base
    let slabR := extrudedRegion movie S.outsideStart S.rightHeight base
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) leftOut
      ((R.wrappedPhysical ∩ L) ∪ leftPorts) (A.lower movie) S.leftHeight →
    PositiveArrayStage base rightIn (ArrayBoundary.empty P movie scale)
      ((R.wrappedPhysical ∩ slabR) ∪ rightPorts) S.outsideStart S.rightHeight →
    Disjoint (R.wrappedPhysical ∩ L) leftPorts →
    Disjoint (R.wrappedPhysical ∩ slabR) rightPorts →
    PositiveArrayStage room machineIn machineOut machinePorts middleStart middleHeight →
    finiteRegionCharge P (extrudedRegion movie middleStart middleHeight room) = 0 →
    finiteRegionCharge P (leftOut.above (A.lower movie) S.leftHeight) +
      finiteRegionCharge P (machineIn.below middleStart) = 0 →
    finiteRegionCharge P (machineOut.above middleStart middleHeight) +
      finiteRegionCharge P (rightIn.below S.outsideStart) = 0 →
    finiteRegionCharge P leftPorts + finiteRegionCharge P rightPorts + finiteRegionCharge P R.runChannels +
      finiteRegionCharge P machinePorts = 0 := by
  exact S.sourceCharge_zero_of_outside_and_machine_of_reserves R.wrappedPhysical R.runChannels
    R.raw_subset_wrapped R.reserveDifference_subset_outside R.reserve_difference_charge_eq_runChannels
    hM hLength hPos hZero leftOut rightIn machineIn machineOut leftPorts rightPorts machinePorts room
    middleStart middleHeight

end ScheduledMovieRealization

end ContinuousRectangleTilings