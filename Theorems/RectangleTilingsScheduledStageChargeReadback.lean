import Theorems.RectangleTilingsClosedScheduledMovie

/-! Read true charges before the final phase processors are built. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace ContinuousRectangleTilings

open ProjectedArray

namespace ProjectedArray.PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {physical channels : Finset (Site 4)}
  {start : ℤ} {height : ℕ}

theorem literal_punctured_charge
    (S : PositiveArrayStage base A B (physical ∪ channels) start height)
    (hApart : Disjoint physical channels) :
    finiteRegionCharge P (extrudedRegion movie start height base \ physical) =
      finiteRegionCharge P channels +
        (finiteRegionCharge P (A.below start) + finiteRegionCharge P (B.above start height)) := by
  let full := extrudedRegion movie start height base
  let held := A.below start ∪ B.above start height
  have hSub : channels ∪ held ⊆ full \ physical := by
    intro u hu
    have hPs := (Finset.disjoint_union_left.mp S.reserveDisjoint).1
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_sdiff.mpr ⟨S.reserveSubset (Finset.mem_union_right _ h),
        fun hh => Finset.disjoint_left.mp hApart hh h⟩
    · have hm : held ⊆ full := Finset.union_subset (ArrayBoundary.below_subset S.inputFits start)
        (ArrayBoundary.above_subset S.outputFits start)
      exact Finset.mem_sdiff.mpr ⟨hm h, fun hh => Finset.disjoint_left.mp hPs hh h⟩
  have hZero := S.positive.charge_eq_zero
  change finiteRegionCharge P (full \ ((physical ∪ channels) ∪ held)) = 0 at hZero
  have hPieces : full \ ((physical ∪ channels) ∪ held) = (full \ physical) \ (channels ∪ held) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hPieces, finiteRegionCharge_sdiff_of_subset _ _ _ hSub,
    finiteRegionCharge_union _ _ _ (Finset.disjoint_union_left.mp S.reserveDisjoint).2,
    finiteRegionCharge_union _ _ _ S.boundaryDisjoint] at hZero
  exact sub_eq_zero.mp hZero

end ProjectedArray.PositiveArrayStage

theorem ScheduledRunPacket.reserve_difference_charge_eq_ports
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion a K band) :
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

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem reserve_difference_cells :
    S.wrappedPhysical \ S.rawPhysical =
      (physicalRunInventory I kind).biUnion (fun p => (S.packet p).reserve.finsetCells \ (B p.val).finsetCells) := by
  classical
  ext u
  simp only [wrappedPhysical, rawPhysical, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨p, hp, hu⟩, hRaw⟩
    cases hr : (kind p).isBaseRun
    · exact False.elim (hRaw ⟨p, hp, by simpa [scheduledMoviePhysicalBox, hr] using hu⟩)
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : scheduledMoviePhysicalBox S.packet p = (S.packet r).reserve := dif_pos ⟨hp, hr⟩
      rw [he] at hu
      exact ⟨r, mem_physicalRunInventory r, hu, fun hb => hRaw ⟨p, hp, hb⟩⟩
  · rintro ⟨r, _, hu, hHole⟩
    have he : scheduledMoviePhysicalBox S.packet r.val = (S.packet r).reserve := dif_pos r.property
    refine ⟨⟨r.val, r.property.1, he.symm ▸ hu⟩, ?_⟩
    rintro ⟨p, hp, hb⟩
    by_cases h : r.val = p
    · exact hHole (h.symm ▸ hb)
    · exact Finset.disjoint_left.mp (S.run_avoids_physical r p hp h) hu hb

theorem reserve_difference_charge_eq_runChannels :
    finiteRegionCharge P (S.wrappedPhysical \ S.rawPhysical) = finiteRegionCharge P S.runChannels := by
  rw [S.reserve_difference_cells]
  let runs := physicalRunInventory I kind
  let diff (p : PhysicalRunIndex I kind) := (S.packet p).reserve.finsetCells \ (B p.val).finsetCells
  have hDiff : finiteRegionCharge P (runs.biUnion diff) = ∑ p ∈ runs, finiteRegionCharge P (diff p) := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (S.run_disjoint hn).mono Finset.sdiff_subset Finset.sdiff_subset)
  have hPorts : finiteRegionCharge P S.runChannels = ∑ p ∈ runs, finiteRegionCharge P (S.packet p).ports := by
    unfold finiteRegionCharge runChannels
    exact Finset.sum_biUnion (fun _ _ _ _ hn =>
      (S.run_disjoint hn).mono (fun _ hu => (S.packet _).footprint (Finset.mem_union_right _ hu))
        (fun _ hu => (S.packet _).footprint (Finset.mem_union_right _ hu)))
  rw [hDiff, hPorts]
  exact Finset.sum_congr rfl (fun p _ => (S.packet p).reserve_difference_charge_eq_ports)

end ScheduledDirectionalMovie

end ContinuousRectangleTilings
