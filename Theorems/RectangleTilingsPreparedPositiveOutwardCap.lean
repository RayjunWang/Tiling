import Theorems.RectangleTilingsActualPreparedStandaloneCap
import Theorems.RectangleTilingsWideCapMachineReadback

/-! Package the actual outward cap and its late raw clearance for the
ordinary birth adjacent to the top cap. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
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

private abbrev upperCapRoom := V.grid.room (upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top)

structure PositiveOutwardCap (T : UpperCapRecodingWindow S) (attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))) where
  look : UpperCapLookahead V.nativeCap T (fun p => projectedLatticeBox (B p) movie) L.lookWidth
    (max (B0 + 2 * L.lookWidth + (M : ℕ)) (W.expansion + L.lookWidth + 4 * L.D.capCoarse))
  array : ArrayBoundary P movie U.scale
  channels : Finset (Site 4)
  ports : LiteralMoviePorts M movie (A.upper movie - (top : ℤ) + (top : ℤ))
    (U.cap.aperture + (M : ℕ)) L.D.capPorts true channels
  positive : 0 < ports.count
  array_count : array.carriers.card ≤ L.D.capArrays
  array_height : ∀ p ∈ array.carriers, array.height p = top
  array_nested : ∀ p ∈ array.carriers, (arrayFootprint movie (array.atom p) U.scale).IsNestedIn (upperCapRoom V)
  array_inset : ∀ p ∈ array.carriers, ∀ j,
    (upperCapRoom V).lower j + (L.cap.arrayGap : ℤ) ≤ (arrayFootprint movie (array.atom p) U.scale).lower j ∧
    (arrayFootprint movie (array.atom p) U.scale).upper j + (L.cap.arrayGap : ℤ) ≤ (upperCapRoom V).upper j
  array_pair : (array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (array.atom p) U.scale).SeparatedBy
      (arrayFootprint movie (array.atom q) U.scale) (L.cap.arrayGap : ℤ)
  array_inside : array.footprintSupport ⊆ (projectedLatticeBox A movie).finsetCells
  physical_inside : (look.owners.biUnion fun q => (look.footprint q).finsetCells) ⊆ (projectedLatticeBox A movie).finsetCells
  array_physical : Disjoint array.footprintSupport (look.owners.biUnion fun q => (look.footprint q).finsetCells)
  port_width : ∀ p j, j ≠ ports.normal p → (U.cap.aperture : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j
  port_pair : Pairwise fun p q => (ports.footprint p).SeparatedBy (ports.footprint q)
    (max (U.cap.capGuard : ℤ) (1 + 8 * (L.ordinary.mesh : ℤ)))
  active_clear : ∀ p q, q ∈ W.upperCapOwners →
    (ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie) (L.cap.space : ℤ)
  no_outlet_clear : ∀ p (q : ↥look.owners), (look.chart.collars q).count = 0 →
    (ports.footprint p).SeparatedBy (look.chart.outer q.val) 0
  transverse : ∀ p j, movie.succAbove j ≠ ports.normal p →
    (projectedLatticeBox A movie).lower j + (U.cap.capGuard : ℤ) ≤ (ports.footprint p).lower j ∧
    (ports.footprint p).upper j + (U.cap.capGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j
  normal : ∀ p j, movie.succAbove j = ports.normal p →
    (ports.footprint p).NormalWallMargins (projectedLatticeBox A movie) j U.cap.capPad ∧
    (U.cap.capPad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
    ((L.far : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j ∨
      (L.far : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j)
  helper : Fin ports.count → Fin 3
  helper_clear : ∀ p, let j := helper p
    4 * (L.ordinary.mesh : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j ∧
    4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j
  source_held : ∀ p q, q ∈ array.carriers →
    (ports.footprint p).SeparatedBy (arrayFootprint movie (array.atom q) U.scale) (L.cap.space : ℤ)
  source_bank : ∀ p j, (ports.footprint p).SeparatedBy (V.macroBank.box ((), j))
    (1 + 4 * (L.ordinary.mesh : ℤ))
  source_event : ∀ p event, attached = some event → ∀ r,
    (ports.footprint p).SeparatedBy (V.grid.eventRoomEnvelope event true L.cap.eventPadding r) 0
  source_inside : channels ⊆ extrudedRegion movie (A.upper movie - (top : ℤ)) top
    ((projectedLatticeBox A movie).finsetCells \ ((look.owners.biUnion fun q => (look.footprint q).finsetCells) ∪
      array.footprintSupport))
  tile : FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
    ((projectedLatticeBox A movie).finsetCells \ ((look.owners.biUnion fun q => (look.footprint q).finsetCells) ∪
      array.footprintSupport)) \ channels)

structure CapRawClearance {T : UpperCapRecodingWindow S}
    {attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))}
    (E : V.CapEmission T attached) where
  helper : E.Key → Fin 3
  helper_clear : ∀ p, let j := helper p
    4 * (L.ordinary.mesh : ℤ) ≤ (E.source p).footprint.lower j - (projectedLatticeBox A movie).lower j ∧
    4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper j - (E.source p).footprint.upper j
  pair : Pairwise fun p q => (E.source p).footprint.SeparatedBy (E.source q).footprint
    (1 + 8 * (L.ordinary.mesh : ℤ))
  bank : ∀ p j, (E.source p).footprint.SeparatedBy (V.macroBank.box ((), j))
    (1 + 4 * (L.ordinary.mesh : ℤ))

theorem PositiveOutwardCap.toEmission {T : UpperCapRecodingWindow S}
    {attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))}
    (F : V.PositiveOutwardCap T attached) :
    ∃ E : V.CapEmission T attached, Nonempty (V.CapRawClearance E) := by
  let G := V.grid.appendObstacles I (fun p => projectedLatticeBox (B p) movie) (fun p hp => by
    apply HalfOpenLatticeBox.SeparatedBy.symm
    apply (V.grid.originalAvoid p hp).symm.mono_endpoints
    intro j
    have hn := W.original_nested_physicalBox p (fun i => ((V.geom p hp).nested i).2.1) (movie.succAbove j)
    exact ⟨hn.1, hn.2.2⟩)
  obtain ⟨Z, hMachine, hArray, hFar, key, hKey⟩ := F.look.machineOutput_of_positiveOutward G F.array F.ports
    L.machine.sidePos F.array_count F.array_height F.array_nested F.array_inset F.array_inside F.physical_inside
    F.array_physical F.port_width (fun _ _ h => (F.port_pair h).lower_gap (le_max_left _ _))
    F.active_clear F.no_outlet_clear F.transverse F.normal L.farCap F.source_inside F.tile
  let E : V.CapEmission T attached := {
    look := F.look
    output := Z
    machine := hMachine
    positive := Nat.zero_lt_of_lt (key.symm ⟨0, F.positive⟩).isLt
    held := by rw [hArray]; exact F.array_nested
    heldPair := by rw [hArray]; exact F.array_pair
    sourceHeld := by
      intro p q hq
      rw [(hKey p).1, hArray] at ⊢
      exact F.source_held (key p) q (hArray ▸ hq)
    sourceBank := fun p j => by
      rw [(hKey p).1]
      exact (F.source_bank (key p) j).lower_gap (by positivity)
    sourceEvent := fun p event he r => by
      rw [(hKey p).1]
      exact F.source_event (key p) event he r
    sourceFar := hFar }
  refine ⟨E, ⟨{ helper := F.helper ∘ key, helper_clear := ?_, pair := ?_, bank := ?_ }⟩⟩
  · intro p
    change 4 * (L.ordinary.mesh : ℤ) ≤ (Z.ports.footprint p).lower (F.helper (key p)) - (projectedLatticeBox A movie).lower (F.helper (key p)) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper (F.helper (key p)) - (Z.ports.footprint p).upper (F.helper (key p))
    rw [(hKey p).1]
    exact F.helper_clear (key p)
  · intro p q h
    change (Z.ports.footprint p).SeparatedBy (Z.ports.footprint q) (1 + 8 * (L.ordinary.mesh : ℤ))
    rw [(hKey p).1, (hKey q).1]
    exact (F.port_pair (key.injective.ne h)).lower_gap (le_max_right _ _)
  · intro p j
    change (Z.ports.footprint p).SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))
    rw [(hKey p).1]
    exact F.source_bank (key p) j

theorem CapEmission.sourceRawRod {T : UpperCapRecodingWindow S}
    {attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))}
    (E : V.CapEmission T attached) {cutoff : ℕ} (hCutoff : cutoff ≤ U.bridgeMinimum) (p : E.Key) :
    StationaryUnaryRod (projectedLatticeBox A movie) (E.source p) cutoff U.machine.rawBound cutoff := by
  have hAp := hCutoff.trans (U.bridge_terminal.trans U.terminal_cap_aperture)
  have hPad : U.cap.aperture ≤ U.cap.capPad := (le_max_left _ _).trans U.cap_recoding_pad
  have hTime : (M : ℕ) ≤ U.cap.capPad := (Nat.le_add_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans U.cap_recoding_pad))
  obtain ⟨hNest, hWidths, _, hBound, hTransverse, hNormal, hNonspanning, _⟩ :=
    E.output.oriented_parking_geometry cutoff 0 U.machine.rawBound cutoff 0 0 hAp (Nat.zero_le _)
      U.raw_cap (hAp.trans hPad) (by simpa using hTime) (hAp.trans hPad)
      (Int.ofNat_le.mpr (hCutoff.trans U.bridge_cap_guard)) (Int.natCast_nonneg _)
      (U.cap_aperture_pos.trans_le hPad)
  exact ⟨hNest p, hWidths p, fun j hj => (hBound p j hj).2, hTransverse p, hNormal p, hNonspanning p⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

