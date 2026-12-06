import Theorems.RectangleTilingsUnaryParkingArrayStage
import Theorems.RectangleTilingsBoundaryRecoderBridgePads

/-! When the parking segment is bracketed by the emission and parked
arrival cuts, its positive bridges use exactly the original emitted
ends, the reserved interior, and the literal parked ends. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem exact_boundary_connectors (hSourceFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    streams = ((I.biUnion fun p => (source p).movieCells) ∪ reserve) ∪
      (Finset.univ.biUnion fun p : ↥I => ((R.parked p.val).atFace finish (D.finalWidth p)).movieCells) := by
  intro streams reserve
  have hArrival (p : ↥I) : (D.Y p).arrival = finish :=
    congrArg PeriodicMovieClip.start (D.parkedExact p)
  have hBegin (p : ↥I) : start ≤ (D.Y p).outgoing.start := by
    rw [D.departingExact p]
    have hp := (C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).1
    have hw : (D.after p : ℤ) ≤ ((C.cell (unaryOrder I p.val)).width : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_add_left _ _).trans (D.slotWidth p))
    change start ≤ (C.cell (unaryOrder I p.val)).lower + ((C.cell (unaryOrder I p.val)).width : ℤ) - (D.after p : ℤ)
    change start ≤ (C.cell (unaryOrder I p.val)).lower at hp
    omega
  have hEnd (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish := by
    have he := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at he
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrivalWidth = D.before p at hw
    rw [he, hw]
    have hBefore : (D.before p : ℤ) ≤ ((C.cell (unaryOrder I p.val)).width : ℤ) :=
      Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (D.slotWidth p))
    have hp := (C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2
    change (C.cell (unaryOrder I p.val)).upper ≤ finish at hp
    have hC := (C.cell (unaryOrder I p.val)).width_cast
    omega
  ext u
  constructor
  · intro hu
    by_cases hLo : u movie < start
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rcases Finset.mem_union.mp hu with hx | hy
      · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hx, _, hmem⟩ := (D.X p).mem_cells_iff_interval u |>.mp hx
        rw [D.sourceExact p] at hx hmem
        exact Finset.mem_biUnion.mpr ⟨p.val, p.property,
          (mem_extrudedRegion _ _ _ _ _).mpr ⟨hx, (hSourceFace p.val p.property).symm ▸ hLo, hmem⟩⟩
      · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
        have hh := ((D.Y p).mem_cells_iff_interval u |>.mp hy).1
        exact (not_lt_of_ge ((hBegin p).trans hh) hLo).elim
    · by_cases hHi : u movie < finish
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hu, le_of_not_gt hLo, hHi⟩))
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_union.mp hu with hx | hy
        · obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
          exact (hHi (((D.X p).mem_cells_iff_interval u |>.mp hx).2.1.trans_le (hEnd p))).elim
        · obtain ⟨p, _, hy⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨_, hh, hp⟩ := (D.Y p).mem_cells_iff_interval u |>.mp hy
          rw [hArrival p] at hh
          refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ?_⟩
          rw [← D.parkedExact p]
          change u ∈ extrudedRegion movie (D.Y p).arrival (D.Y p).arrivalWidth (D.Y p).outgoing.footprint.finsetCells
          rw [hArrival p]
          exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨le_of_not_gt hHi, hh, hp⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp h
        let q : ↥I := ⟨p, hp⟩
        have he := D.sourceExact q
        change (D.X q).outgoing = source p at he
        rw [← he] at hmem
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ hmem)⟩)
      · exact (Finset.mem_filter.mp h).1
    · obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
      rw [← D.parkedExact p] at h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_union_right _ h⟩)

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
