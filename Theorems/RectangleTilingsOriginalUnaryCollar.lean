import Theorems.RectangleTilingsPositiveSpineStationaryUnary
import Theorems.RectangleTilingsUnaryParkingAssembly
import Theorems.RectangleTilingsArrayMovieReflection

/-! Read each checked unary slot in the whole collar. Earlier parked
lanes stay in the same projected columns through every local move. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

theorem tile_original_collar_withStationary
    {ι κ σ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)
    (fixed : Finset σ) (lane : σ → PeriodicMovieClip M movie)
    (physical held : Finset (Site 3)) :
    let lanes := fixed.biUnion (fun q => (lane q).footprint.finsetCells)
    let bridges := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    (∀ p : ↥I,
      let k := unaryOrder I p.val
      let live := (I.erase p.val).disjSum fixed
      let source := Sum.elim (R.state (unaryOrder I) k) lane
      let raw := live.biUnion (fun q => (source q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ ((physical ∪ held) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie start C.height (ambient.finsetCells \ held) \
      (extrudedRegion movie start C.height (physical ∪ lanes) ∪ bridges)) := by
  intro lanes bridges hSlots
  have hStep (p : ↥I) :
      let k := unaryOrder I p.val
      let raw := (I.erase p.val).biUnion (fun q => (R.state (unaryOrder I) k q).footprint.finsetCells)
      FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
        (ambient.finsetCells \ (((physical ∪ lanes) ∪ held) ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
    intro k raw
    have h := hSlots p
    dsimp only at h
    have hRaw : ((I.erase p.val).disjSum fixed).biUnion (fun q =>
        ((Sum.elim (R.state (unaryOrder I) k) lane) q).footprint.finsetCells) = raw ∪ lanes := by
      ext u
      simp only [Finset.mem_union, Finset.mem_biUnion, raw, lanes]
      constructor
      · rintro ⟨q | q, hq, hu⟩
        · exact Or.inl ⟨q, Finset.inl_mem_disjSum.mp hq, hu⟩
        · exact Or.inr ⟨q, Finset.inr_mem_disjSum.mp hq, hu⟩
      · rintro (⟨q, hq, hu⟩ | ⟨q, hq, hu⟩)
        · exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hu⟩
        · exact ⟨.inr q, Finset.inr_mem_disjSum.mpr hq, hu⟩
    change FiniteRegionTiling P (extrudedRegion movie (C.cell k).lower (C.cell k).width
      (ambient.finsetCells \ ((physical ∪ held) ∪
        ((I.erase p.val).disjSum fixed).biUnion (fun q =>
          ((Sum.elim (R.state (unaryOrder I) k) lane) q).footprint.finsetCells))) \ _) at h
    rw [hRaw] at h
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using h
  have h := D.tile_ordered_slots ((physical ∪ lanes) ∪ held) hStep
  have hRead :
      extrudedRegion movie start C.height (ambient.finsetCells \ ((physical ∪ lanes) ∪ held)) \ bridges =
      extrudedRegion movie start C.height (ambient.finsetCells \ held) \
        (extrudedRegion movie start C.height (physical ∪ lanes) ∪ bridges) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_extrudedRegion]
    tauto
  exact hRead ▸ h

end FixedRunParking.UnaryParkingConnectors

theorem tile_collar_unreflect {P : Finset (Box 4)} (movie : Fin 4) (W : EventInterval)
    (base : Finset (Site 3)) (world : Finset (Site 4))
    (h : FiniteRegionTiling P (extrudedRegion movie (W.movieOriented false).lower W.width base \
      reflectRegion movie 0 world)) :
    FiniteRegionTiling P (extrudedRegion movie W.lower W.width base \ world) := by
  have hStart : -(W.lower + (W.width : ℤ)) = (W.movieOriented false).lower := by
    change -(W.lower + (W.width : ℤ)) = -W.upper
    rw [W.width_cast]
    ring
  have he : reflectRegion movie 0 (extrudedRegion movie W.lower W.width base \ world) =
      extrudedRegion movie (W.movieOriented false).lower W.width base \ reflectRegion movie 0 world := by
    rw [reflectRegion_sdiff, reflectRegion_movie_extruded]
    change extrudedRegion movie (0 - (W.lower + (W.width : ℤ))) W.width base \ reflectRegion movie 0 world = _
    rw [zero_sub, hStart]
  have h' : FiniteRegionTiling P (reflectRegion movie 0
      (extrudedRegion movie W.lower W.width base \ world)) := he.symm ▸ h
  simpa only [reflectRegion_involutive] using h'.reflect movie 0

end ContinuousRectangleTilings
