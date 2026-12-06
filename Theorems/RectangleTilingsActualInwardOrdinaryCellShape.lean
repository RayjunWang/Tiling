import Theorems.RectangleTilingsInwardOrdinaryStationarySlab
import Theorems.RectangleTilingsOrdinaryBankPhysicalAvoidance
import Theorems.RectangleTilingsInwardOrdinaryEventReadback

/-! Read all time and physical slice facts for an actual ordinary cell from
the schedule and the real wrapped boxes. Earlier cap lanes are stationary. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure InwardOrdinaryCellShape {M : ℕ+} {movie : Fin 4} {lo hi : ℤ}
    (C : LiteralMovieChronology lo hi M) (k : Fin C.count) (base : Finset (Site 3))
    (birth park : EventInterval) (physical : Finset (Site 4)) (native released : Finset (Site 3)) where
  birth_start : birth.lower = (C.cell k.val).lower
  birth_end : birth.upper = park.lower
  park_end : park.upper = (C.cell k.val).upper
  birth_large : (M : ℕ) ≤ birth.width
  birth_period : (M : ℕ) ∣ birth.width
  park_pos : 0 < park.width
  park_period : (M : ℕ) ∣ park.width
  park_before_finish : park.upper ≤ hi
  park_finish_phase : park.upper ≡ hi [ZMOD (M : ℤ)]
  emission : maskedMovieSlice movie (park.lower - 1) physical base = native ∪ released
  stationary : physical ∩ extrudedRegion movie park.lower park.width base =
    extrudedRegion movie park.lower park.width native

end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem inwardOrdinaryCellShape (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hPark : 0 < S.recodingHeight) {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (k : Fin T.count) (hCell : T.cell k.val = (S.eventParkingSpan c).movieOriented (S.towardCollector c))
    {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind (S.recodingInterval c).lower S.recodingHeight)
    (static : Finset (Site 3)) (hStatic : static ⊆ (projectedLatticeBox A movie).finsetCells) :
    let d := S.towardCollector c
    let birth := (S.band c).movieOriented d
    let park := (S.recodingInterval c).movieOriented d
    let orig := if d then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    let extra := extrudedRegion movie start T.height static
    let base := (projectedLatticeBox A movie).finsetCells
    let native := V.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    InwardOrdinaryCellShape (movie := movie) T k base birth park (orig ∪ extra) (native ∪ static)
      (W.eventRunStationary c) ∧
    park.width = S.recodingHeight ∧
    (orig ∪ extra) ∩ extrudedRegion movie birth.lower birth.width base =
      (orig ∩ extrudedRegion movie birth.lower birth.width base) ∪
        extrudedRegion movie birth.lower birth.width static := by
  intro d birth park orig extra base native
  obtain ⟨hStart, hJoin, hEnd, hBirth, hBirthPeriod, hHeight, hPos, hPeriod, hBefore, hPhase⟩ :=
    S.inwardEvent_time c hc hPark T k hCell
  obtain ⟨hSlice, _, hPhysical⟩ := W.inwardEvent_physical c hc hPark V
  obtain ⟨hExtraSlice, hExtraBirth, hExtraPark⟩ :=
    inward_event_stationary_extrusion T k birth park hStart hJoin hEnd (M.pos.trans_le hBirth) base static hStatic
  obtain ⟨hMaskSlice, hMaskPark, hMaskBirth⟩ := inward_event_add_stationary birth park base native
    (W.eventRunStationary c) static orig extra hSlice hPhysical hExtraSlice hExtraBirth hExtraPark
  exact ⟨⟨hStart, hJoin, hEnd, hBirth, hBirthPeriod, hPos, hPeriod, hBefore, hPhase, hMaskSlice, hMaskPark⟩,
    hHeight, hMaskBirth⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
