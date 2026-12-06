import Theorems.RectangleTilingsOriginalUnaryCollar
import Theorems.RectangleTilingsForwardUnaryParkingCharge
import Theorems.RectangleTilingsBackwardUnaryParkingCharge

/-! Read the collector-length bridges inside their original unary
collars, where the shorter positive construction already applies. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

theorem FiniteRegionTiling.replace_reserve_with_same_movie_window
    {P : Finset (Box 4)} (movie : Fin 4) (start : ℤ) (height : ℕ) (base : Finset (Site 3))
    (physical auxiliary original replacement : Finset (Site 4))
    (hSame : original.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)) =
      replacement.filter (fun u => start ≤ u movie ∧ u movie < start + (height : ℤ)))
    (h : FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original))) :
    FiniteRegionTiling P (extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement)) := by
  have he : extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ original) =
      extrudedRegion movie start height base \ ((physical ∪ auxiliary) ∪ replacement) := by
    ext u
    by_cases hs : start ≤ u movie ∧ u movie < start + (height : ℤ)
    · have hm := Finset.ext_iff.mp hSame u
      simp only [Finset.mem_filter, hs, and_true] at hm
      simp only [Finset.mem_sdiff, Finset.mem_union, hm]
    · simp only [Finset.mem_sdiff, mem_extrudedRegion]
      exact ⟨fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim, fun hu => (hs ⟨hu.1.1, hu.1.2.1⟩).elim⟩
  exact he ▸ h

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_collar_with_extendedArrivals
    (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)
    (Y : ↥I → StraightMovieBridge M movie)
    (fixed held : Finset (Site 3))
    (hRead : (Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish) =
      (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish)) :
    let slab := extrudedRegion movie start C.height (ambient.finsetCells \ held)
    let columns := extrudedRegion movie start C.height fixed
    let before := Finset.univ.biUnion fun p => (D.X p).cells
    FiniteRegionTiling P (slab \ (columns ∪ (before ∪ Finset.univ.biUnion fun p => (D.Y p).cells))) →
    FiniteRegionTiling P (slab \ (columns ∪ (before ∪ Finset.univ.biUnion fun p => (Y p).cells))) := by
  intro slab columns before hTile
  have hEnd : start + (C.height : ℤ) = finish := by have := C.height_cast; omega
  have hEq : (Finset.univ.biUnion fun p => (D.Y p).cells).filter
      (fun u => start ≤ u movie ∧ u movie < start + (C.height : ℤ)) =
      (Finset.univ.biUnion fun p => (Y p).cells).filter
        (fun u => start ≤ u movie ∧ u movie < start + (C.height : ℤ)) := by
    rw [hEnd]
    ext u
    have h := Finset.ext_iff.mp hRead u
    simp only [Finset.mem_filter] at h ⊢
    tauto
  have hTile' : FiniteRegionTiling P (slab \ ((columns ∪ before) ∪ Finset.univ.biUnion fun p => (D.Y p).cells)) := by
    simpa only [Finset.union_assoc] using hTile
  have h := hTile'.replace_reserve_with_same_movie_window movie start C.height
    (ambient.finsetCells \ held) columns before
    (Finset.univ.biUnion fun p => (D.Y p).cells) (Finset.univ.biUnion fun p => (Y p).cells) hEq
  simpa only [Finset.union_assoc] using h

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
