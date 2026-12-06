import Theorems.RectangleTilingsUnaryParkingExactBoundaries

/-! Join the actual event emission and its periodic parking segment.
All reserved stream cells before the parked arrival belong to the
literal positive connector inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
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

theorem emission_and_interior_readback
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    streams.filter (fun u => u movie < finish) = (I.biUnion fun p => (source p).movieCells) ∪ reserve := by
  intro streams reserve
  have he := D.exact_boundary_connectors hFace
  change streams = ((I.biUnion fun p => (source p).movieCells) ∪ reserve) ∪
    (Finset.univ.biUnion fun p : ↥I => ((R.parked p.val).atFace finish (D.finalWidth p)).movieCells) at he
  let S := I.biUnion (fun p => (source p).movieCells)
  let A := Finset.univ.biUnion (fun p : ↥I => ((R.parked p.val).atFace finish (D.finalWidth p)).movieCells)
  have hs (u : Site 4) (hu : u ∈ S) : u movie < finish := by
    dsimp only [S] at hu
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hu
    have ht := ((mem_extrudedRegion _ _ _ _ _).mp hx).2.1
    have hn : (0 : ℤ) ≤ C.height := Int.natCast_nonneg _
    have hc := C.height_cast
    change u movie < (source p).start + ((source p).width : ℤ) at ht
    rw [hFace p hp] at ht
    omega
  have ha (u : Site 4) (hu : u ∈ A) : finish ≤ u movie := by
    dsimp only [A] at hu
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hu
    exact ((mem_extrudedRegion _ _ _ _ _).mp hx).1
  ext u
  constructor
  · intro hu
    obtain ⟨hIn, ht⟩ := Finset.mem_filter.mp hu
    rw [he] at hIn
    rcases Finset.mem_union.mp hIn with h | h
    · exact h
    · exact (not_lt_of_ge (ha u h) ht).elim
  · intro hu
    refine Finset.mem_filter.mpr ⟨he.symm ▸ Finset.mem_union_left _ hu, ?_⟩
    rcases Finset.mem_union.mp hu with h | h
    · exact hs u h
    · exact (Finset.mem_filter.mp h).2.2

theorem append_after_literal_emission {scale : ℕ}
    (A before after : ArrayBoundary P movie scale) (time : ℤ) (height : ℕ)
    (hStart : start = time + (height : ℤ))
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ)) (hPeriod : (M : ℕ) ∣ height)
    (hJoin : after.PhaseMatched M A)
    (eventPhysical : Finset (Site 4)) (parkPhysical : Finset (Site 3))
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells before after
      (eventPhysical ∪ I.biUnion (fun p => (source p).movieCells)) time height →
    PositiveArrayStage ambient.finsetCells A A
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) start C.height →
    PositiveArrayStage ambient.finsetCells before (A.shiftHeight height)
      ((eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        streams.filter (fun u => u movie < finish)) time (height + C.height) := by
  intro streams reserve hEvent hPark
  have hPark' : PositiveArrayStage ambient.finsetCells A A
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) (time + (height : ℤ)) C.height := by
    exact (congrArg (fun t => PositiveArrayStage ambient.finsetCells A A
      (extrudedRegion movie start C.height parkPhysical ∪ reserve) t C.height) hStart).mp hPark
  have hWhole := hEvent.append hPark' hM hPeriod hJoin
  have he : streams.filter (fun u => u movie < finish) = _ := D.emission_and_interior_readback hFace
  have hRegion : (eventPhysical ∪ I.biUnion (fun p => (source p).movieCells)) ∪
        (extrudedRegion movie start C.height parkPhysical ∪ reserve) =
      (eventPhysical ∪ extrudedRegion movie start C.height parkPhysical) ∪
        streams.filter (fun u => u movie < finish) := by
    rw [he]
    ext u
    simp only [Finset.mem_union]
    tauto
  exact hRegion ▸ hWhole

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
