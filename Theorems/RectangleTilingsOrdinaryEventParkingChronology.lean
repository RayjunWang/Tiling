import Theorems.RectangleTilingsEventUnaryParkingJoin
import Theorems.RectangleTilingsPositiveLiteralCollarStage
import Theorems.RectangleTilingsPrefixArrayStages

/-! One literal event, one parking of its original batch, and the following wait. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

def literalBridgeCells : Finset (Site 4) :=
  (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
    (Finset.univ.biUnion fun p : ↥I => (D.Y p).cells)

def parkedArrivalFootprints
    (_D : UnaryParkingConnectors (P := P) R C hCount finish minWidth) : Finset (Site 3) :=
  Finset.univ.biUnion fun p : ↥I => (R.parked p.val).footprint.finsetCells

/-- Use the actual positive collar compiled slot by slot. Source and parked
clearance supply the reserve/array disjointness; no separate positive stage
or global exterior tiling is assumed. Earlier parked lanes may be included
literally in `physical`. -/
theorem constantArray_of_literal_collar {scale : ℕ}
    (held : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hPhysical : physical ⊆ ambient.finsetCells)
    (hFits : held.Fits (ambient.finsetCells \ physical) C.height)
    (hOriginal : ∀ p ∈ I, (source p).footprint.finsetCells ⊆
      ambient.finsetCells \ (physical ∪ held.footprintSupport))
    (hParked : ∀ p ∈ I, (R.parked p).footprint.finsetCells ⊆
      ambient.finsetCells \ (physical ∪ held.footprintSupport))
    (hTile : FiniteRegionTiling P
      (extrudedRegion movie start C.height (ambient.finsetCells \ held.footprintSupport) \
        (extrudedRegion movie start C.height physical ∪ D.literalBridgeCells))) :
    PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height physical ∪
        D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish)) start C.height := by
  have hSafe : D.literalBridgeCells ∩ extrudedRegion movie start C.height ambient.finsetCells ⊆
      extrudedRegion movie start C.height
        (ambient.finsetCells \ (physical ∪ held.footprintSupport)) := by
    intro u hu
    obtain ⟨hb, hf⟩ := Finset.mem_inter.mp hu
    obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hf
    refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, ?_⟩
    rcases Finset.mem_union.mp hb with hx | hy
    · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
      rw [(D.X p).exactCells, D.Xfoot p] at hx
      exact hOriginal p.val p.property ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
    · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
      rw [(D.Y p).exactCells, D.Yfoot p] at hy
      exact hParked p.val p.property ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2
  have hStage := PositiveArrayStage.constantInventory_of_literal_collar held ambient.finsetCells physical
    D.literalBridgeCells start C.height hPhysical hFits hSafe hTile
  have hRead : D.literalBridgeCells ∩ extrudedRegion movie start C.height ambient.finsetCells =
      D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish) := by
    ext u
    have hEnd : start + (C.height : ℤ) = finish := by have h := C.height_cast; omega
    constructor
    · intro hu
      obtain ⟨hb, hf⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hf
      exact Finset.mem_filter.mpr ⟨hb, hl, by omega⟩
    · intro hu
      obtain ⟨hb, hl, hh⟩ := Finset.mem_filter.mp hu
      have hFoot : Fin.removeNth movie u ∈ ambient.finsetCells := by
        rcases Finset.mem_union.mp hb with hx | hy
        · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
          rw [(D.X p).exactCells, D.Xfoot p] at hx
          exact (Finset.mem_sdiff.mp (hOriginal p.val p.property
            ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2)).1
        · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
          rw [(D.Y p).exactCells, D.Yfoot p] at hy
          exact (Finset.mem_sdiff.mp (hParked p.val p.property
            ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2)).1
      exact Finset.mem_inter.mpr ⟨hb, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, by omega, hFoot⟩⟩
  exact hRead ▸ hStage

/-- After parking finishes, every remaining connector cell belongs to its
already chosen parked column. No second lane selection is performed. -/
theorem late_bridge_cells_subset_parked
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start)
    (height : ℕ) :
    D.literalBridgeCells.filter (fun u => finish ≤ u movie ∧ u movie < finish + (height : ℤ)) ⊆
      extrudedRegion movie finish height D.parkedArrivalFootprints := by
  have hRead := D.exact_boundary_connectors hFace
  change D.literalBridgeCells = _ at hRead
  have hOrder : start ≤ finish := by
    have h := C.height_cast
    have hNonneg : (0 : ℤ) ≤ C.height := Int.natCast_nonneg _
    omega
  intro u hu
  obtain ⟨hb, hlo, hhi⟩ := Finset.mem_filter.mp hu
  rw [hRead] at hb
  rcases Finset.mem_union.mp hb with hb | hb
  · rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hb
      have hEnd := ((mem_extrudedRegion _ _ _ _ _).mp hu).2.1
      change u movie < (source p).start + ((source p).width : ℤ) at hEnd
      rw [hFace p hp] at hEnd
      omega
    · exact (not_lt_of_ge hlo (Finset.mem_filter.mp hb).2.2).elim
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hb
    have hFoot := ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2
    exact (mem_extrudedRegion _ _ _ _ _).mpr
      ⟨hlo, hhi, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hFoot⟩⟩

/-- The following stationary columns absorb the true parked arrival ends.
The union is unchanged if the literal connector inventory is clipped at the
end of the wait rather than at the end of parking. -/
theorem stationary_gap_absorbs_arrivals
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start)
    (height : ℕ) (physical : Finset (Site 3)) :
    D.literalBridgeCells.filter (fun u => u movie < finish) ∪
        extrudedRegion movie finish height (physical ∪ D.parkedArrivalFootprints) =
      D.literalBridgeCells.filter (fun u => u movie < finish + (height : ℤ)) ∪
        extrudedRegion movie finish height (physical ∪ D.parkedArrivalFootprints) := by
  ext u
  constructor
  · intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨hb, ht⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, by omega⟩)
    · exact Finset.mem_union_right _ hu
  · intro hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨hb, ht⟩ := Finset.mem_filter.mp hu
      by_cases hEarly : u movie < finish
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hEarly⟩)
      · have hPark := D.late_bridge_cells_subset_parked hFace height
          (Finset.mem_filter.mpr ⟨hb, le_of_not_gt hEarly, ht⟩)
        obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hPark
        exact Finset.mem_union_right _ ((mem_extrudedRegion _ _ _ _ _).mpr
          ⟨hl, hh, Finset.mem_union_right _ hp⟩)
    · exact Finset.mem_union_right _ hu

/-- Compile the actual emitted original batch exactly once and then hold its
globally fixed parked columns through the next stationary gap. The three
positive inputs are local compiler outputs, not a global filling premise. -/
theorem append_after_emission_and_stationary_gap {scale : ℕ}
    (held before after waiting : ArrayBoundary P movie scale)
    (time : ℤ) (eventHeight waitHeight : ℕ)
    (hStart : start = time + (eventHeight : ℤ))
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (hEventPeriod : (M : ℕ) ∣ eventHeight)
    (hEventJoin : after.PhaseMatched M held)
    (hWaitJoin : held.PhaseMatched M waiting)
    (eventPhysical : Finset (Site 4)) (parkPhysical waitPhysical : Finset (Site 3))
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start)
    (hEvent : PositiveArrayStage ambient.finsetCells before after
      (eventPhysical ∪ I.biUnion (fun p => (source p).movieCells)) time eventHeight)
    (hPark : PositiveArrayStage ambient.finsetCells held held
      (extrudedRegion movie start C.height parkPhysical ∪
        D.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish)) start C.height)
    (hWait : PositiveArrayStage ambient.finsetCells waiting waiting
      (extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints))
      finish waitHeight) :
    PositiveArrayStage ambient.finsetCells before (waiting.shiftHeight (eventHeight + C.height))
      (((eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints)) ∪
        D.literalBridgeCells.filter (fun u => u movie < finish + (waitHeight : ℤ)))
      time (eventHeight + C.height + waitHeight) := by
  have hFirst := D.append_after_literal_emission held before after time eventHeight hStart hM
    hEventPeriod hEventJoin eventPhysical parkPhysical hFace hEvent hPark
  have hEnd : finish = time + ((eventHeight + C.height : ℕ) : ℤ) := by
    have h := C.height_cast
    omega
  have hWait' : PositiveArrayStage ambient.finsetCells waiting waiting
      (extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints))
      (time + ((eventHeight + C.height : ℕ) : ℤ)) waitHeight :=
    (congrArg (fun t => PositiveArrayStage ambient.finsetCells waiting waiting
      (extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints)) t waitHeight)
      hEnd).mp hWait
  have hJoined := hFirst.append hWait' hM (dvd_add hEventPeriod C.height_dvd)
    (hWaitJoin.shiftHeight_left hEventPeriod)
  have hRead := D.stationary_gap_absorbs_arrivals hFace waitHeight waitPhysical
  have hKeep :
      ((eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        D.literalBridgeCells.filter (fun u => u movie < finish)) ∪
        extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints) =
      ((eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints)) ∪
        D.literalBridgeCells.filter (fun u => u movie < finish + (waitHeight : ℤ)) := by
    rw [Finset.union_assoc, hRead]
    simp only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
  change PositiveArrayStage _ _ _
    (((eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
      D.literalBridgeCells.filter (fun u => u movie < finish)) ∪
      extrudedRegion movie finish waitHeight (waitPhysical ∪ D.parkedArrivalFootprints)) _ _ at hJoined
  exact hKeep ▸ hJoined

/-- Extend an already realized chronological prefix with this actual
event/parking/wait block. The original reserve is retained as a literal union. -/
theorem extend_realized_prefix {scale : ℕ}
    (initial previous before final : ArrayBoundary P movie scale)
    (origin : ℤ) (prefixHeight blockHeight : ℕ)
    (prefixKeep blockKeep : Finset (Site 4))
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ))
    (hPeriod : (M : ℕ) ∣ prefixHeight)
    (hJoin : previous.PhaseMatched M before)
    (hPrefix : PositiveArrayStage ambient.finsetCells initial previous prefixKeep origin prefixHeight)
    (hBlock : PositiveArrayStage ambient.finsetCells before final blockKeep
      (origin + (prefixHeight : ℤ)) blockHeight) :
    PositiveArrayStage ambient.finsetCells initial (final.shiftHeight prefixHeight)
      (prefixKeep ∪ blockKeep) origin (prefixHeight + blockHeight) :=
  hPrefix.append hBlock hM hPeriod hJoin

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
