import Theorems.RectangleTilingsPreparedPositiveOutwardCap
import Theorems.RectangleTilingsSpacedCapCatalogueAssembly
import Theorems.RectangleTilingsSelectedCapArrayStock

/-! Identify the actual fixed stock protected by the spaced cap, and
reuse the exact cap-array inventory at the common endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option maxRecDepth 13000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

private theorem separated_stock_nested_right {A B X : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hX : X.IsNestedIn B) : A.SeparatedBy X gap := by
  obtain ⟨j, hj⟩ := h
  have hn := hX j
  exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
theorem exists_positiveOutward_from_spacedCatalogue (T : UpperCapRecodingWindow S)
    (attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K)))
    (Y : UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
      (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse)))
    {arrayCount : ℕ} {arrayDomain : Finset (Site 3)}
    (Uarr : SelectedCapArrayStock (P := P) M movie U.scale top L.wideCap.arrayGap arrayCount
      (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)) arrayDomain)
    {owner : Type} (keys : Finset owner) (stock : owner → HalfOpenLatticeBox 3)
    (C : SpacedPeriodicEnclosureRoster.PositiveCapCatalogue (P := P) (M := M) (B := projectedLatticeBox A movie)
      (I := keys) (X := stock) movie (A.upper movie - (top : ℤ)) top U.cap.aperture U.cap.capPad L.far
      L.wideCap.pairGap U.cap.capGuard (max L.cap.space L.lookReach) L.D.capPorts
      ((Y.owners.biUnion fun p => (Y.footprint p).finsetCells) ∪ Uarr.boundary.footprintSupport))
    (hArrayCount : arrayCount ≤ L.D.capArrays)
    (hArrayPhysical : Disjoint Uarr.boundary.footprintSupport (Y.owners.biUnion fun q => (Y.footprint q).finsetCells))
    (hActive : ∀ q ∈ W.upperCapOwners, ∃ t ∈ keys,
      (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie).IsNestedIn (stock t))
    (hNoOutlet : ∀ q : ↥Y.owners, (Y.chart.collars q).count = 0 → ∃ t ∈ keys, ∀ j,
      (stock t).lower j - (Y.chart.outer q.val).lower j ≤ (L.lookReach : ℤ) ∧
      (Y.chart.outer q.val).upper j - (stock t).upper j ≤ (L.lookReach : ℤ))
    (hHeld : ∀ q ∈ Uarr.boundary.carriers, ∃ t ∈ keys,
      (arrayFootprint movie (Uarr.boundary.atom q) U.scale).IsNestedIn (stock t))
    (hBank : ∀ j, ∃ t ∈ keys, (V.macroBank.box ((), j)).IsNestedIn (stock t))
    (hEvent : ∀ event, attached = some event → ∀ r, ∃ t ∈ keys,
      (V.grid.eventRoomEnvelope event true L.cap.eventPadding r).IsNestedIn (stock t)) :
    Nonempty (V.PositiveOutwardCap T attached) := by
  have hScalars := CapWideLayout.choose_core_bounds M U.cap.aperture U.cap.capGuard L.ordinary.mesh
    L.cap.space L.far (2 * K + 3 + (M : ℕ)) L.D.capArrays L.D.capPorts (max L.cap.arrayGap L.cap.space)
    (max (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) L.lookReach)
  rw [← L.wideCap_eq] at hScalars
  have hGap : L.cap.arrayGap ≤ L.wideCap.arrayGap :=
    (le_max_left _ _).trans ((Nat.le_add_left _ _).trans hScalars.2.2.2.2.2.2.2)
  have hAtlas : 1 + 4 * L.ordinary.mesh ≤ L.cap.space :=
    (Nat.le_add_right _ _).trans L.cap_held_atlas_gap
  have hRoom : (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)).IsNestedIn
      (projectedLatticeBox A movie) := fun j =>
    ⟨(V.grid.nested j).1.trans (V.grid.roomNested _ j).1, (V.grid.roomNested _ j).2.1,
      (V.grid.roomNested _ j).2.2.trans (V.grid.nested j).2.2⟩
  refine ⟨{
    look := Y
    array := Uarr.boundary
    channels := C.channels
    ports := C.ports
    positive := C.positive
    array_count := Uarr.arrayCount.trans hArrayCount
    array_height := Uarr.height_eq
    array_nested := Uarr.placed
    array_inset := ?_
    array_pair := ?_
    array_inside := Finset.biUnion_subset.mpr (fun p hp =>
      (Uarr.placed p hp).finsetCells_subset.trans hRoom.finsetCells_subset)
    physical_inside := Finset.biUnion_subset.mpr (fun p hp =>
      (Y.chart.inner p hp).finsetCells_subset.trans (Y.chart.nested p hp).finsetCells_subset)
    array_physical := hArrayPhysical
    port_width := C.widths
    port_pair := ?_
    active_clear := ?_
    no_outlet_clear := ?_
    transverse := C.transverse
    normal := C.normal
    helper := C.helper
    helper_clear := ?_
    source_held := ?_
    source_bank := ?_
    source_event := ?_
    source_inside := C.inside
    tile := C.tile }⟩
  · intro p hp j
    have h := Uarr.boundaryMargins p hp j
    have hg := Int.ofNat_le.mpr hGap
    change (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)).lower j +
        (L.cap.arrayGap : ℤ) ≤ (arrayFootprint movie (Uarr.boundary.atom p) U.scale).lower j ∧
      (arrayFootprint movie (Uarr.boundary.atom p) U.scale).upper j + (L.cap.arrayGap : ℤ) ≤
        (V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)).upper j
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hne
    exact (Uarr.boundaryPair hp hq hne).lower_gap (Int.ofNat_le.mpr hGap)
  · intro p q hne
    exact (C.pair hne).lower_gap (max_le
      (Int.ofNat_le.mpr hScalars.1) (by exact_mod_cast hScalars.2.1))
  · intro p q hq
    obtain ⟨t, ht, hNest⟩ := hActive q hq
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap
      (Int.ofNat_le.mpr (le_max_left _ _))

  · intro p q hq
    obtain ⟨t, ht, hGrow⟩ := hNoOutlet q hq
    obtain ⟨j, hj⟩ := C.clear_stock p t ht
    have hReach : (L.lookReach : ℤ) ≤ ((max L.cap.space L.lookReach : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (le_max_right _ _)
    have hm := hGrow j
    exact ⟨j, hj.imp (fun h => by omega) (fun h => by omega)⟩
  · intro p
    have h := C.helper_clear p
    have hw : (1 : ℤ) + 8 * (L.ordinary.mesh : ℤ) ≤ L.wideCap.pairGap := by exact_mod_cast hScalars.2.1
    have hPos : (0 : ℤ) ≤ L.ordinary.mesh := Int.natCast_nonneg _
    exact ⟨by omega, by omega⟩
  · intro p q hq
    obtain ⟨t, ht, hNest⟩ := hHeld q hq
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap
      (Int.ofNat_le.mpr (le_max_left _ _))
  · intro p j
    obtain ⟨t, ht, hNest⟩ := hBank j
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap (by
      exact_mod_cast hAtlas.trans (le_max_left L.cap.space L.lookReach))
  · intro p event he r
    obtain ⟨t, ht, hNest⟩ := hEvent event he r
    exact (separated_stock_nested_right (C.clear_stock p t ht) hNest).lower_gap (Int.natCast_nonneg _)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

