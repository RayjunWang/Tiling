import Theorems.RectangleTilingsPreparedRightCapProgram
import Theorems.RectangleTilingsActualPreparedHeldAtlas

/-! The stored right inventory uses separate positive coarse charts for
the actual cap arrays and for each earlier ordinary event room. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size}
  {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)
  {k : ℕ} {held : ArrayBoundary P movie U.scale}
  (H : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap
    (2 * K) L.D.ordinary.arrayBound Z.cap k held)

abbrev rightHeldActual : (↥Z.cap.carriers ⊕ H.catalogue.Slot) → Finset (Site 3) :=
  Sum.elim (fun p => (arrayFootprint movie (Z.cap.atom p.val) U.scale).finsetCells)
    (fun p => (H.ordinary.restrictKeys (H.catalogue.template p).carriers).footprintSupport)

theorem exists_rightHeldAtlas :
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) (projectedLatticeBox A movie) 0
      L.ordinary.mesh L.ordinary.chartFat L.storedWidth (rightHeldActual Z H)
      (Sum.elim (fun _ => 0) (fun _ => 0)),
    (∀ p, (atlas.box p).IsNestedIn V.grid.machine) ∧
    Finset.univ.biUnion (rightHeldActual Z H) = held.footprintSupport ∧
    ∀ p ∈ held.carriers, ∃ z, (arrayFootprint movie (held.atom p) U.scale).IsNestedIn (atlas.box z) := by
  let tag := upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top
  obtain ⟨capAtlas, hCap, hCapMachine, hCapApart, _⟩ :=
    V.capHeldAtlas_of_arrays tag Z.cap Z.cap_obstacles Z.cap_separated
  obtain ⟨ordinaryAtlas, hOrdBox, hOrdinary⟩ :=
    V.ordinaryHeldAtlas_of_catalogue H.ordinary H.catalogue (fun _ => 0) H.arrays
  have hPadding : 1 + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.rooms.roomMarginNeed L.machine.arrayGap :=
    (by omega : 1 + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤
      2 * (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) + 1).trans
      (L.cap_held_spacing.trans L.cap_placement_gap)
  obtain ⟨wide, hCapBox, hOrdinaryBox, hRead⟩ := H.append_cap_atlas_away_from_compartments capAtlas ordinaryAtlas
    hCap hOrdinary hOrdBox tag rfl (fun p t ht => hCapApart p t ht 1 hPadding)
  let atlas := wide.weakenWidth (max_le le_rfl le_rfl : max L.storedWidth L.storedWidth ≤ L.storedWidth)
  have hCapBox' (p : ↥Z.cap.carriers) : atlas.box (.inl p) = capAtlas.box p := hCapBox p
  have hOrdBox' (p : H.catalogue.Slot) : atlas.box (.inr p) = H.catalogue.room p := (hOrdinaryBox p).trans (congrFun hOrdBox p)
  refine ⟨atlas, ?_, hRead, ?_⟩
  · rintro (p | p)
    · rw [hCapBox']
      exact hCapMachine p
    · rw [hOrdBox']
      intro j
      obtain ⟨hl, hm, hu⟩ := H.catalogue.nested p j
      obtain ⟨lo, _, hi⟩ := V.grid.roomNested (H.catalogue.owner p) j
      exact ⟨lo.trans hl, hm, hu.trans hi⟩
  · intro p hp
    rw [H.split] at hp
    rcases Finset.mem_union.mp hp with hc | ho
    · let q : ↥Z.cap.carriers := ⟨p, hc⟩
      refine ⟨.inl q, ?_⟩
      apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
      · intro j
        apply sub_pos.mp
        rw [arrayFootprint_width]
        exact Int.natCast_pos.mpr (Nat.mul_pos U.scale_pos (deleteAxisBox movie (Z.cap.atom p).tile.val j).pos)
      · exact atlas.contains (.inl q)
    · rw [H.catalogue.covers] at ho
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp ho
      refine ⟨.inr q, fun j => ?_⟩
      rw [hOrdBox']
      have h := H.catalogue.clear q p hq j
      let R := arrayFootprint movie ((H.catalogue.template q).atom p) U.scale
      change (H.catalogue.room q).lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ (H.catalogue.room q).upper j
      dsimp only [R]
      exact ⟨by have hh := h.1; omega, arrayFootprint_ordered _ _ _ j, by have hh := h.2; omega⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
