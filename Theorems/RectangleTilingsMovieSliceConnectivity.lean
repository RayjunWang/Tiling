import Theorems.RectangleTilingsPrivateWrapperGlobalExterior

/-! Lift actual connected movie slices using one literal unused normal line. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

/-- Every movie-height slice is connected in the literal complement.
One actual unused normal line joins them. No connectivity assertion of
the three-dimensional product is an input. -/
theorem movie_exterior_connected_of_slices (B : HalfOpenLatticeBox 2)
    (start : ℤ) (height : ℕ) (hHeight : 0 < height) (blocked : Finset (Site 3))
    (hSlices : ∀ z, start ≤ z → z < start + (height : ℤ) →
      RegionPathConnected LatticeUnitAdjacent (B.cells \ {p | liftSite z p ∈ blocked}))
    (backbone : Site 2) (hBackbone : backbone ∈ B.cells)
    (hFree : ∀ z, start ≤ z → z < start + (height : ℤ) → liftSite z backbone ∉ blocked) :
    RegionPathConnected LatticeUnitAdjacent ((tailPrismBox start height B).cells \ (blocked : Set (Site 3))) := by
  let U := (tailPrismBox start height B).cells \ (blocked : Set (Site 3))
  have hHeight' : (0 : ℤ) < height := Int.natCast_pos.mpr hHeight
  have hInside (z : ℤ) (hz : start ≤ z ∧ z < start + (height : ℤ))
      (p : Site 2) (hp : p ∈ B.cells) : liftSite z p ∈ (tailPrismBox start height B).cells := by
    intro j
    exact Fin.cases hz (fun k => hp k) j
  have reach (z : ℤ) (hz : start ≤ z ∧ z < start + (height : ℤ))
      (p : Site 2) (hp : p ∈ B.cells) (hBlocked : liftSite z p ∉ blocked) :
      RegionPath LatticeUnitAdjacent U (liftSite z p) (liftSite start backbone) := by
    have hs := hSlices z hz.1 hz.2 ⟨hp, hBlocked⟩ ⟨hBackbone, hFree z hz.1 hz.2⟩
    have hLift : RegionPath LatticeUnitAdjacent U (liftSite z p) (liftSite z backbone) := by
      apply Relation.ReflTransGen.lift (liftSite z) ?_ hs
      intro u v huv
      exact ⟨⟨hInside z hz u huv.1.1, huv.1.2⟩,
        ⟨hInside z hz v huv.2.1.1, huv.2.1.2⟩, liftSite_adjacent z huv.2.2⟩
    have hNormal : RegionPath LatticeUnitAdjacent U (liftSite z backbone) (liftSite start backbone) := by
      apply normal_line_path
      intro t ht ht'
      have hT : start ≤ t ∧ t < start + (height : ℤ) := by constructor <;> omega
      exact ⟨hInside t hT backbone hBackbone, hFree t hT.1 hT.2⟩
    exact hLift.trans hNormal
  have toBackbone (u : Site 3) (hu : u ∈ U) :
      RegionPath LatticeUnitAdjacent U u (liftSite start backbone) := by
    have he : u = liftSite (u 0) (fun j => u j.succ) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have hz : start ≤ u 0 ∧ u 0 < start + (height : ℤ) := hu.1 0
    have hp : (fun j => u j.succ) ∈ B.cells := fun j => hu.1 j.succ
    rw [he]
    exact reach (u 0) hz (fun j => u j.succ) hp (by simpa only [← he] using hu.2)
  intro u v hu hv
  exact (toBackbone u hu).trans (Relation.ReflTransGen.symmetric
    (fun _ _ ⟨hx, hy, j, hs, he⟩ => ⟨hy, hx, j, hs.symm, fun k hk => (he k hk).symm⟩) (toBackbone v hv))

theorem movie_exterior_nonempty_of_backbone (B : HalfOpenLatticeBox 2)
    (start : ℤ) (height : ℕ) (hHeight : 0 < height) (blocked : Finset (Site 3))
    (p : Site 2) (hp : p ∈ B.cells) (hFree : liftSite start p ∉ blocked) :
    ((tailPrismBox start height B).finsetCells \ blocked).Nonempty := by
  refine ⟨liftSite start p, Finset.mem_sdiff.mpr ⟨?_, hFree⟩⟩
  apply (tailPrismBox_slice _ _ _ _ _).mpr
  have hh := Int.natCast_pos.mpr hHeight
  exact ⟨le_rfl, by omega, (B.mem_finsetCells_iff _).mpr hp⟩

end ContinuousRectangleTilings
