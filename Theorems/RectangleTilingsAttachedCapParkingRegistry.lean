import Theorems.RectangleTilingsActualCapCrossingGuards
import Theorems.RectangleTilingsUpperCapWrappedRecodingInventory
import Theorems.RectangleTilingsMachineNativeColumns
import Theorems.RectangleTilingsAttachedCapRoomReservations

/-! The first mixed recoding sees exactly the original active columns and
the real held array columns of the cap and its adjacent event. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem capSource_clearHeldAfterAttachedEvent (held : ArrayBoundary P movie scale)
    {events gridSide gridWidth gridDepth gridMargin outerMargin gridGuard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) obstacles O
      gridSide gridWidth gridDepth gridMargin outerMargin gridGuard)
    (event : Fin events) (reverse : Bool) (padding sourceGap : ℕ)
    (hPadding : sourceGap ≤ padding)
    (hCap : ∀ p : Fin Z.ports.count, ∀ q ∈ Z.array.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (sourceGap : ℤ))
    (hRooms : ∀ p r, (Z.ports.footprint p).SeparatedBy (G.eventRoomEnvelope event reverse padding r) 0)
    (hHeld : ∀ q ∈ held.carriers, q ∈ Z.array.carriers ∨
      ∃ r : Fin (M : ℕ), (arrayFootprint movie (held.atom q) scale).IsNestedIn (G.room (some event, reverse, r))) :
    ∀ p : Fin Z.ports.count, ∀ q ∈ held.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ) := by
  intro p q hq
  rcases hHeld q hq with hc | ⟨r, hr⟩
  · exact hCap p q hc
  · exact (G.separates_of_clearEventRoomEnvelope event reverse padding r _ _ (hRooms p r) hr).lower_gap
      (Int.ofNat_le.mpr hPadding)

theorem attachedCap_nativeParkingRegistry (held : ArrayBoundary P movie scale)
    {g0 B0 G minimum bound nativeCount nativeGuard sourceGap : ℕ}
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : 0 < S.recodingHeight) (hCap : top + 1 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind Rcap.window.lower S.recodingHeight)
    (hMinimum : minimum ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ bound)
    (hCount : I.card + held.carriers.card ≤ nativeCount)
    (hNatGuard : nativeGuard ≤ G)
    (hSrcSpace : (sourceGap : ℤ) ≤ min space (lookWidth : ℤ))
    (hMachine : Z.machine.IsNestedIn (projectedLatticeBox A movie))
    (hWall : ∀ j, (projectedLatticeBox A movie).lower j + (nativeGuard : ℤ) ≤ Z.machine.lower j ∧
      Z.machine.upper j + (nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hNativeRoom : ∀ p ∈ V.active, Z.machine.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) (nativeGuard : ℤ))
    (hArray : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) scale).IsNestedIn Z.machine)
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (nativeGuard : ℤ))
    (hCapArray : ∀ p : Fin Z.ports.count, ∀ q ∈ held.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ)) :
    let base := projectedLatticeBox A movie
    let active := V.active.disjSum held.carriers
    let box := Sum.elim (fun p => projectedLatticeBox (B p) movie) (fun q => arrayFootprint movie (held.atom q) scale)
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    active.card ≤ nativeCount ∧
    (active.biUnion fun q => (box q).finsetCells) = physical ∪ held.footprintSupport ∧
    (∀ q ∈ active, (box q).IsNestedIn base) ∧
    (∀ q ∈ active, ∀ j, (minimum : ℤ) ≤ (box q).upper j - (box q).lower j ∧
      (box q).upper j - (box q).lower j ≤ (bound : ℤ)) ∧
    (∀ q ∈ active, ∀ j, ((box q).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (box q).lower j - base.lower j) ∧
      ((box q).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (box q).upper j)) ∧
    ((active : Set (ι ⊕ ArrayCarrier P)).Pairwise fun i j => (box i).SeparatedBy (box j) (nativeGuard : ℤ)) ∧
    (∀ p : Fin Z.ports.count, ∀ q ∈ active,
      (Z.ports.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ)) ∧
    Disjoint physical held.footprintSupport ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0 ∧
    (∀ height : ℕ, Rcap.window.lower + (height : ℤ) = Rcap.window.upper →
      extrudedRegion movie Rcap.window.lower height physical =
        W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.lower height base.finsetCells) := by
  intro base active box physical
  have hNative (p : ι) (hp : p ∈ V.active) :
      Z.machine.SeparatedBy (projectedLatticeBox (B p) movie) (nativeGuard : ℤ) := by
    simpa only [W.physicalBox_eq_native p (V.nonrun p hp)] using hNativeRoom p hp
  obtain ⟨hSize, hRead, hNest, hWidths, hWalls, hApart, finishCharge⟩ :=
    held.nativeColumns_with_unchangedPhysical M hM base Z.machine V.active
      (fun p => projectedLatticeBox (B p) movie) minimum bound nativeCount (nativeGuard : ℤ)
      (hMinimum.trans (min_le_right _ _)) ((le_max_right _ _).trans hBound) (Int.natCast_nonneg _)
      ((Nat.add_le_add_right V.count_le _).trans hCount) hMachine hWall hArray hPair V.nested
      (fun p hp j => ⟨(Int.ofNat_le.mpr (hMinimum.trans (min_le_left _ _))).trans (V.width p hp j).1,
        (V.width p hp j).2.trans (Int.ofNat_le.mpr ((le_max_left _ _).trans hBound))⟩)
      (fun p hp j => ⟨(V.lower p hp j).imp_right ((Int.ofNat_le.mpr hNatGuard).trans ·),
        (V.upper p hp j).imp_right ((Int.ofNat_le.mpr hNatGuard).trans ·)⟩)
      (fun _ hp _ hq hne => (V.separated hp hq hne).lower_gap (Int.ofNat_le.mpr hNatGuard)) hNative
  refine ⟨hSize, hRead, hNest, hWidths, hWalls, hApart, ?_, ?_, finishCharge V.projected_neutral,
    fun _ hTime => Rcap.stationaryInventory_wrapped_readback W hTime V⟩
  · intro p q hq
    rcases q with q | q
    · have hq' := Finset.inl_mem_disjSum.mp hq
      have hPort : (Z.ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (sourceGap : ℤ) := by
        rcases Rcap.stationary_owner_cap_or_crossing hHeight hCap hGeom V q hq' with h | h
        · exact (Z.clear_cap_physical_inventory p q h).lower_gap (hSrcSpace.trans (min_le_left _ _))
        · exact (Z.clear_crossing_physical_inventory p q h).lower_gap hSrcSpace
      simpa only [Sum.elim_inl, W.physicalBox_eq_native q (V.nonrun q hq')] using hPort
    · exact hCapArray p q (Finset.inr_mem_disjSum.mp hq)
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (((hNative p hp).subbox_left (hArray q hq)).disjoint_finsetCells
      (Int.natCast_nonneg _)) hv hu

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
