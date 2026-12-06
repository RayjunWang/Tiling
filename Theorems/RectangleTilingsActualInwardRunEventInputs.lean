import Theorems.RectangleTilingsActualOrdinaryMixedSourceGeometry
import Theorems.RectangleTilingsActualInwardOrdinaryCellShape
import Theorems.RectangleTilingsScheduledRecodingInventory

/-! Read one actual event's literal run family, native inventory, and
its real seam and parking band from the finalized schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 11200000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M bankMesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K buffer : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top W.expansion W.minSide W.portBound
      buffer (S.band (S.assign r)) (S.towardCollector (S.assign r)))
  (ha : 0 < W.minSide) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hPacket : ∀ r, W.packet r = (Q r).packet)
  (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
  {keys : Finset τ} {bankPhase : Site 3} {room : HalfOpenLatticeBox 3} {bankSide bankGap bankMargin : ℕ}
  (L : PreselectedTransverseLanes bankMesh bankPhase (projectedLatticeBox A movie) keys
    (bankObstacleKeys I) (W.bankObstacle room) bankSide bankGap bankMargin)

include hc in
theorem exists_inwardRunEventInputs
    (hLength : 0 < length) (hPark : 0 < S.recodingHeight)
    {g0 B0 G guard : ℕ} (hBottom : bottom < g0) (hTop : top < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hPadding : upper ≤ S.padding) (hG : maxWidth + bottom + top ≤ G)
    (hGuard : guard + W.expansion ≤ G)
    {lo hi : ℤ} (Clock : LiteralMovieChronology lo hi M) (k : Fin Clock.count)
    (hCell : Clock.cell k.val = (S.eventParkingSpan c).movieOriented (S.towardCollector c))
    (static : Finset (Site 3)) (hStatic : static ⊆ (projectedLatticeBox A movie).finsetCells) :
    let apart : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells :=
      fun p q hpq => by simpa only [hPacket] using W.run_disjoint hpq
    let d := S.towardCollector c
    let birth := (S.band c).movieOriented d
    let park := (S.recodingInterval c).movieOriented d
    let orig := if d then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    let extra := extrudedRegion movie lo Clock.height static
    let base := projectedLatticeBox A movie
    let T := S.protectedRunSourceBatch_withBound S.towardCollector Q ha upper hWidth apart c
    ∃ native : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight,
    let projected := native.active.biUnion (fun j => (projectedLatticeBox (B j) movie).finsetCells)
    InwardOrdinaryCellShape (movie := movie) Clock k base.finsetCells birth park (orig ∪ extra)
      (projected ∪ static) (W.eventRunStationary c) ∧
    park.width = S.recodingHeight ∧
    (orig ∪ extra) ∩ extrudedRegion movie birth.lower birth.width base.finsetCells =
      (orig ∩ extrudedRegion movie birth.lower birth.width base.finsetCells) ∪
        extrudedRegion movie birth.lower birth.width static ∧
    (∀ p : Fin T.count,
      (T.orientedParkingClip p).movieCells ⊆ orig ∧
      (T.orientedParkingClip p).footprint.finsetCells ⊆ W.eventRunStationary c ∧
      birth.lower ≤ (T.orientedParkingClip p).start) ∧
    (∀ p : Fin T.count, ∀ j ∈ native.active,
      (T.orientedParkingClip p).footprint.SeparatedBy (projectedLatticeBox (B j) movie) (guard : ℤ)) ∧
    (∀ p : Fin T.count, ∀ q ∈ keys, ∀ n,
      Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells) := by
  intro apart d birth park orig extra base T
  obtain ⟨native⟩ := S.recodingInventory c hc hPark g0 B0 G hGeom hSep hZero
  obtain ⟨shape, hHeight, hBirth⟩ := W.inwardOrdinaryCellShape c hc hPark Clock k hCell native static hStatic
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (Q r).packet.reserve := by rw [hPacket r]
  have hmin : 0 < g0 := (Nat.zero_le bottom).trans_lt hBottom
  have hPos := (S.band_bounds c hc).2.1
  refine ⟨native, shape, hHeight, hBirth, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨hCells, hFoot⟩ := S.protectedRunBatch_emission_readback S.towardCollector Q ha upper hWidth apart c W hReserve p
    exact ⟨hCells, hFoot, S.protectedRunBatch_starts_in_oriented_band S.towardCollector Q ha upper hWidth apart c
      hLength hBottom hTop hGeom hPadding p⟩
  · exact fun p j hj => S.protectedRunBatch_nativeClearance S.towardCollector Q ha upper hWidth apart c W hReserve hc
      hPark native hPos hGeom hmin (by have h := (S.band_bounds c hc).2.2.2; omega) hGuard hSep p j hj
  · exact fun p q hq n => S.protectedRunBatch_avoids_bank S.towardCollector Q ha upper hWidth apart c W hReserve L p q hq n

end ContinuousRectangleTilings.ScheduledMovieRealization
