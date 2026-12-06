import Theorems.RectangleTilingsActualDirectionalHeldSolvers

/-! The selected atlas recipes consume the exact stored arrays and their
certified placement in the common endpoint grid. -/

set_option autoImplicit false
set_option maxHeartbeats 14500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray LiteralCohortTags
open scoped Classical

section

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {H : ActualDirectionalHeldSolvers P M movie U.scale}
  {L : ActualDirectionalMoviePlan U H.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}

theorem issuedChartOuterMargin :
    max L.ordinary.chartFat 1 ≤ L.machine.spatial.outerMargin := by
  have h := L.ordinary_inset
  unfold OrdinaryLateScalars.inset RectilinearNetworkSkeleton.gridPitch at h
  have hf := Int.natCast_pos.mpr (L.ordinaryFat_pos.trans_le L.ordinary.hChart)
  have ht : ((max L.ordinary.chartFat 1 : ℕ) : ℤ) = (L.ordinary.chartFat : ℤ) :=
    congrArg Nat.cast (max_eq_left (L.ordinaryFat_pos.trans_le L.ordinary.hChart))
  apply Int.ofNat_le.mp
  omega

theorem Prepared.ordinaryHeldAtlas_of_catalogue (V : L.Prepared W phase clearance size)
    (held : ArrayBoundary P movie U.scale)
    (catalogue : CausalHoldingRoomCatalogue V.grid.room L.ordinary.mesh L.ordinary.arrayGap held)
    (long : catalogue.Slot → Fin 3)
    (hCount : ∀ p, (catalogue.template p).carriers.card ≤ L.D.ordinary.arrayBound) :
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
      L.ordinary.mesh L.ordinary.chartFat L.storedWidth
      (fun p => (held.restrictKeys (catalogue.template p).carriers).footprintSupport) long,
      atlas.box = catalogue.room ∧
      Finset.univ.biUnion (fun p => (held.restrictKeys (catalogue.template p).carriers).footprintSupport) =
        held.footprintSupport := by
  have hMargin (j : Fin 3) : ((max L.ordinary.chartFat 1 : ℕ) : ℤ) ≤ (L.machine.spatial.outerMargin : ℤ) :=
    Int.ofNat_le.mpr (issuedChartOuterMargin (L := L))
  have hRooms (tag : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K)) (j : Fin 3) :
      (projectedLatticeBox A movie).lower j + (max L.ordinary.chartFat 1 : ℕ) ≤ (V.grid.room tag).lower j ∧
      (V.grid.room tag).upper j + (max L.ordinary.chartFat 1 : ℕ) ≤ (projectedLatticeBox A movie).upper j := by
    have hh := V.grid.wall j
    have hn := V.grid.roomNested tag j
    have hm := hMargin j
    exact ⟨by omega, by omega⟩
  obtain ⟨atlas, hBox, hMask⟩ := H.ordinary L.D.ordinary.arrayBound (projectedLatticeBox A movie) V.grid.room
    L.ordinary.mesh L.ordinary.chartFat L.ordinary.arrayGap held catalogue long
    (L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart))
    L.ordinary.hMeshChart L.ordinary.hMeshM L.held_ordinary_gap L.held_ordinary_depth hCount hRooms
  exact ⟨atlas.weakenWidth L.held_ordinary_width, hBox, hMask⟩

theorem Prepared.capHeldAtlas_of_arrays (V : L.Prepared W phase clearance size)
    (tag : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K))
    (held : ArrayBoundary P movie U.scale)
    (hHeld : ∀ p ∈ held.carriers,
      (arrayFootprint movie (held.atom p) U.scale).IsNestedIn (V.grid.room tag))
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale)
        (L.cap.arrayGap : ℤ)) :
    let grow := max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh
    let actual (p : ↥held.carriers) := (arrayFootprint movie (held.atom p.val) U.scale).finsetCells
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie)
      0 L.ordinary.mesh L.ordinary.chartFat L.storedWidth actual (fun _ => 0),
      Finset.univ.biUnion actual = held.footprintSupport ∧
      (∀ p, (atlas.box p).IsNestedIn V.grid.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ L.rooms.roomMarginNeed L.machine.arrayGap →
        (V.grid.room t).SeparatedBy (atlas.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (held.atom p.val) U.scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (atlas.box p) (δ : ℤ)) := by
  intro grow actual
  let mesh : ℕ+ := ⟨L.ordinary.mesh, L.ordinaryFat_pos.trans_le (L.ordinary.hChart.trans L.ordinary.hMeshChart)⟩
  let originalGrow := max H.capGap L.ordinary.mesh + L.ordinary.mesh
  have hGrow : originalGrow ≤ grow := Nat.add_le_add_right (max_le_max L.held_cap_gap le_rfl) _
  have hPair' (p : ArrayCarrier P) (hp : p ∈ held.carriers) (q : ArrayCarrier P)
      (hq : q ∈ held.carriers) (hne : p ≠ q) :
      (arrayFootprint movie (held.atom p) U.scale).SeparatedBy (arrayFootprint movie (held.atom q) U.scale)
        ((2 * originalGrow + 1 : ℕ) : ℤ) :=
    (hPair hp hq hne).lower_gap (Int.ofNat_le.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hGrow) 1).trans L.cap_held_spacing))
  obtain ⟨atlas, hMask, hMesh, hOther, hApart⟩ :=
    H.cap V.grid tag held mesh L.ordinary.chartFat L.ordinary.hMeshM L.ordinary.hMeshChart L.held_cap_depth
      (hGrow.trans L.held_cap_margin) (issuedChartOuterMargin (L := L)) hHeld hPair'
  have hWidth : U.scale * (M : ℕ) + 2 * originalGrow + 2 ≤ L.storedWidth :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hGrow) _) 2).trans L.held_cap_width
  refine ⟨atlas.weakenWidth hWidth, hMask, hMesh, ?_, ?_⟩
  · intro p t hne δ hδ
    exact hOther p t hne δ ((Nat.add_le_add_left hGrow _).trans hδ)
  · intro p R δ hs
    exact hApart p R δ (hs.lower_gap (Int.ofNat_le.mpr (Nat.add_le_add_left hGrow _)))

end

end ContinuousRectangleTilings.ActualDirectionalMoviePlan