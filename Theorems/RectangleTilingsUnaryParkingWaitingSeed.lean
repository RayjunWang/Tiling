import Theorems.RectangleTilingsOutgoingSliceWaiting
import Theorems.RectangleTilingsEventUnaryParkingJoin

/-! The literal last slice of a completed unary parking segment contains
exactly its parked lane catalogue.  Its checked positive stage therefore
supplies every following periodic wait without a second chart selection.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

theorem streams_lastSlice_eq_parked (hMin : 0 < minWidth) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)
    projectedRegionSlice movie (finish - 1) streams =
      I.biUnion (fun p => (R.parked p).footprint.finsetCells) := by
  intro streams
  have hEnd (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish - 1 := by
    have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hSum := Int.ofNat_le.mpr (D.slotWidth p)
    have hAfter : (1 : ℤ) ≤ D.after p := Int.ofNat_le.mpr (hMin.trans_le (D.widths p).2.2.1)
    push_cast at hSum
    omega
  have hBegin (p : ↥I) : (D.Y p).outgoing.start ≤ finish - 1 := by
    have ht := congrArg PeriodicMovieClip.start (D.departingExact p)
    change (D.Y p).outgoing.start = (C.cell (unaryOrder I p.val)).lower +
      ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ) at ht
    rw [ht]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hAfter : (1 : ℤ) ≤ D.after p := Int.ofNat_le.mpr (hMin.trans_le (D.widths p).2.2.1)
    omega
  ext x
  constructor
  · intro hx
    have hx4 := (mem_projectedRegionSlice movie (finish - 1) streams x).mp hx
    rcases Finset.mem_union.mp hx4 with hx | hx
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      have ht := ((D.X p).mem_cells_iff_interval _).mp hp
      simp only [Fin.insertNth_apply_same] at ht
      exact (not_lt_of_ge (hEnd p) ht.2.1).elim
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
      have ht := ((D.Y p).mem_cells_iff_interval _).mp hp
      have hm := ht.2.2
      rw [D.Yfoot p] at hm
      exact Finset.mem_biUnion.mpr ⟨p.val, p.property, by simpa only [Fin.removeNth_insertNth] using hm⟩
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    let q : ↥I := ⟨p, hp⟩
    apply (mem_projectedRegionSlice movie (finish - 1) streams x).mpr
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_univ _, ((D.Y q).mem_cells_iff_interval _).mpr ?_⟩
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    refine ⟨hBegin q, ?_, ?_⟩
    · have he := D.finalCut q
      have hn := Int.natCast_nonneg (D.Y q).arrivalWidth
      omega
    · rw [D.Yfoot q]
      exact hx

theorem reserve_lastSlice_eq_parked (hMin : 0 < minWidth) (hHeight : 0 < C.height) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)
    projectedRegionSlice movie (finish - 1)
      (streams.filter fun u => start ≤ u movie ∧ u movie < finish) =
        I.biUnion (fun p => (R.parked p).footprint.finsetCells) := by
  intro streams
  have hBounds : start ≤ finish - 1 ∧ finish - 1 < finish := by
    have he := C.height_cast
    have hp := Int.natCast_pos.mpr hHeight
    omega
  have he : projectedRegionSlice movie (finish - 1)
      (streams.filter fun u => start ≤ u movie ∧ u movie < finish) =
        projectedRegionSlice movie (finish - 1) streams := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_filter, Fin.insertNth_apply_same]
    exact and_iff_left hBounds
  rw [he]
  exact D.streams_lastSlice_eq_parked hMin

theorem wait_after_actualParking {scale : ℕ}
    (held : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hMin : 0 < minWidth) (hHeight : 0 < C.height)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (waitStart : ℤ) (waitHeight : ℕ) (hWait : 0 < waitHeight) (hPeriod : (M : ℕ) ∣ waitHeight) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height physical ∪ reserve) start C.height →
    held.PhaseMatched M (held.periodicRepresentative M) ∧
      (held.periodicRepresentative M).carriers = held.carriers ∧
      (held.periodicRepresentative M).footprintSupport = held.footprintSupport ∧
      PositiveArrayStage ambient.finsetCells (held.periodicRepresentative M) (held.periodicRepresentative M)
        (extrudedRegion movie waitStart waitHeight
          (physical ∪ I.biUnion (fun p => (R.parked p).footprint.finsetCells))) waitStart waitHeight := by
  intro streams reserve hPark
  have hz : start ≤ finish - 1 ∧ finish - 1 < start + (C.height : ℤ) := by
    have he := C.height_cast
    have hp := Int.natCast_pos.mpr hHeight
    omega
  have hPhysical : projectedRegionSlice movie (finish - 1)
      (extrudedRegion movie start C.height physical) = physical := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start (finish - 1) C.height physical x).trans
      (and_iff_right hz)
  have hReserve : projectedRegionSlice movie (finish - 1)
      (extrudedRegion movie start C.height physical ∪ reserve) =
        physical ∪ I.biUnion (fun p => (R.parked p).footprint.finsetCells) := by
    have hSlices : projectedRegionSlice movie (finish - 1)
        (extrudedRegion movie start C.height physical ∪ reserve) =
          projectedRegionSlice movie (finish - 1) (extrudedRegion movie start C.height physical) ∪
            projectedRegionSlice movie (finish - 1) reserve := by
      ext x
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [hSlices, hPhysical, D.reserve_lastSlice_eq_parked hMin hHeight]
  exact hPark.wait_of_constantInventory_slice (finish - 1) hz _ hReserve M hM waitStart waitHeight hWait hPeriod

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
