import Theorems.RectangleTilingsUnaryParkingAssembly
import Theorems.RectangleTilingsStationaryArrayHold

/-! A complete unary parking segment holds the actual array. Its
reservation is the union of the original physical columns and the
portions of the real positive connectors inside this segment. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray StraightMovieBridge
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {arrival : ℤ} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)

theorem constantArray_of_orderedSlots {scale : ℕ}
    (A : ArrayBoundary P movie scale) (physical : Finset (Site 3))
    (hPhysical : physical ⊆ ambient.finsetCells)
    (hA : A.Fits (ambient.finsetCells \ physical) C.height)
    (hOriginal : ∀ p ∈ I, (source p).footprint.finsetCells ⊆ ambient.finsetCells \ (physical ∪ A.footprintSupport))
    (hParked : ∀ p ∈ I, (R.parked p).footprint.finsetCells ⊆ ambient.finsetCells \ (physical ∪ A.footprintSupport)) :
    let bridges := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := bridges.filter fun u => start ≤ u movie ∧ u movie < finish
    (∀ p : ↥I,
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ ((physical ∪ A.footprintSupport) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    PositiveArrayStage ambient.finsetCells A A
      (extrudedRegion movie start C.height physical ∪ reserve) start C.height := by
  intro bridges reserve hSlots
  have hFill := D.tile_ordered_slots (physical ∪ A.footprintSupport) hSlots
  have hSafe : reserve ⊆ extrudedRegion movie start C.height
      (ambient.finsetCells \ (physical ∪ A.footprintSupport)) := by
    intro u hu
    obtain ⟨hb, hl, hr⟩ := Finset.mem_filter.mp hu
    have hHeight := C.height_cast
    apply (mem_extrudedRegion _ _ _ _ u).mpr
    refine ⟨hl, by omega, ?_⟩
    rcases Finset.mem_union.mp hb with h | h
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
      rw [(D.X p).exactCells, D.Xfoot p] at hp
      exact hOriginal p.val p.property ((mem_extrudedRegion _ _ _ _ u).mp hp).2.2
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
      rw [(D.Y p).exactCells, D.Yfoot p] at hp
      exact hParked p.val p.property ((mem_extrudedRegion _ _ _ _ u).mp hp).2.2
  have hFit : A.Fits ambient.finsetCells C.height := fun p hp =>
    ⟨(hA p hp).1, (hA p hp).2.trans Finset.sdiff_subset⟩
  have hBoth := A.below_union_above_eq_full_support start C.height (fun p hp => (hA p hp).1)
  refine ⟨hFit, hFit, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hp | hs
    · obtain ⟨hl, hr, hb⟩ := (mem_extrudedRegion _ _ _ _ u).mp hp
      exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hr, hPhysical hb⟩
    · obtain ⟨hl, hr, hb⟩ := (mem_extrudedRegion _ _ _ _ u).mp (hSafe hs)
      exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hr, (Finset.mem_sdiff.mp hb).1⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hPu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hQu⟩ := Finset.mem_biUnion.mp hv
    have hP := (mem_extrudedRegion _ _ _ _ u).mp hPu
    have hQ := (mem_extrudedRegion _ _ _ _ u).mp hQu
    by_cases h : p = q
    · subst q
      exact (not_lt_of_ge hQ.1) hP.2.1
    · exact Finset.disjoint_left.mp (A.disjoint hp hq h) hP.2.2 hQ.2.2
  · rw [hBoth]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hArray := ((mem_extrudedRegion _ _ _ _ u).mp hv).2.2
    rcases Finset.mem_union.mp hu with h | h
    · have hP := ((mem_extrudedRegion _ _ _ _ u).mp h).2.2
      obtain ⟨p, hp, hF⟩ := Finset.mem_biUnion.mp hArray
      exact (Finset.mem_sdiff.mp ((hA p hp).2 hF)).2 hP
    · have hN := ((mem_extrudedRegion _ _ _ _ u).mp (hSafe h)).2.2
      exact (Finset.mem_sdiff.mp hN).2 (Finset.mem_union_right _ hArray)
  · rw [hBoth]
    have hRegion :
        extrudedRegion movie start C.height (ambient.finsetCells \ (physical ∪ A.footprintSupport)) \ bridges =
        extrudedRegion movie start C.height ambient.finsetCells \
          ((extrudedRegion movie start C.height physical ∪ reserve) ∪
            extrudedRegion movie start C.height A.footprintSupport) := by
      ext u
      have hEnd : start + (C.height : ℤ) = finish := by
        have h := C.height_cast
        omega
      simp only [reserve, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, mem_extrudedRegion, hEnd]
      tauto
    exact hRegion ▸ hFill

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
