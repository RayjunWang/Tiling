import Theorems.RectangleTilingsActualDirectionalPrepared
import Theorems.RectangleTilingsSelectedCapArrayStock

/-! Select the literal upper-cap inventory in its actual endpoint room
with the wider guards, before any of the cap outlets are placed. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

abbrev WideCapArrays := SelectedCapArrayStock (P := P) M movie U.scale top L.wideCap.arrayGap
  (capArraySelectionBound M movie U.palette_period (2 * K + 3 + (M : ℕ)))
  (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top))
  ((projectedLatticeBox A movie).finsetCells \ W.upperCapOwners.biUnion (fun p => (V.nativeCap.footprint p).finsetCells))

theorem exists_wideCapArrays : Nonempty V.WideCapArrays := by
  let room := V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)
  let base := projectedLatticeBox A movie
  have hCount : W.upperCapOwners.card ≤ 2 * K + 3 + (M : ℕ) := by
    have hc := V.nativeCap.card_le.trans V.card_le
    omega
  have hGap : (0 : ℤ) ≤ 6 * (L.D.capCoarse : ℤ) + 1 := by positivity
  have hApart : (W.upperCapOwners : Set (ι ⊕ ι)).PairwiseDisjoint (fun p => (V.nativeCap.footprint p).finsetCells) := by
    intro p hp q hq hn
    have h := V.nativeCap.chart.separated hp hq hn
    have hD := h.disjoint_finsetCells hGap
    exact hD.mono (V.nativeCap.chart.inner p hp).finsetCells_subset (V.nativeCap.chart.inner q hq).finsetCells_subset
  have hNested (p : ι ⊕ ι) (hp : p ∈ W.upperCapOwners) :
      (V.nativeCap.footprint p).IsNestedIn base := by
    intro j
    have ho := V.nativeCap.chart.nested p hp j
    have hi := V.nativeCap.chart.inner p hp j
    exact ⟨ho.1.trans hi.1, hi.2.1, hi.2.2.trans ho.2.2⟩
  apply selectActualCapArrayStock M movie U.palette_period (2 * K + 3 + (M : ℕ)) base W.upperCapOwners
    V.nativeCap.footprint hCount hNested hApart U.scale top L.wideCap.arrayGap U.scale_pos U.scale_period room
  · exact V.nativeCap.neutral
  · intro j
    rw [V.grid.roomWidth]
    exact Int.ofNat_le.mpr ((footprintPackingWidth_mono _ _ _ L.cap_array_budget).trans L.cap_array_room)
  · intro x hx
    have hm := (V.grid.roomNested _).finsetCells_subset hx
    refine Finset.mem_sdiff.mpr ⟨V.grid.nested.finsetCells_subset hm, ?_⟩
    rintro h
    obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp h
    have ho := W.upperCapOwners_mem p hp
    have hi := ((mem_physicalCapInventory I A B movie true (Sum.elim id id p)).mp ho).1
    rw [V.nativeCap.owner_exact p hp] at hpx
    have hDis := (V.grid.originalAvoid (Sum.elim id id p) hi).disjoint_finsetCells
      (Int.natCast_nonneg _)
    exact Finset.disjoint_left.mp hDis hm hpx

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
