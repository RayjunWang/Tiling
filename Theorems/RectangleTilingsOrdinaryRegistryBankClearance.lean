import Theorems.RectangleTilingsOrdinaryRecodingRegistry
import Theorems.RectangleTilingsRealizedMovieRoomBank
import Theorems.RectangleTilingsInwardOrdinaryEventReadback

/-! Actual earlier cap lanes and ordinary lanes share the fixed bank.
The local recoding registry keeps the same chosen destinations. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem maskedMovieSlice_union (movie : Fin 4) (z : ℤ) (U V : Finset (Site 4)) (base : Finset (Site 3)) :
    maskedMovieSlice movie z (U ∪ V) base = maskedMovieSlice movie z U base ∪ maskedMovieSlice movie z V base := by
  ext u
  simp only [maskedMovieSlice, Finset.mem_inter, mem_projectedRegionSlice, Finset.mem_union]
  tauto

theorem extrudedRegion_union_sets (movie : Fin 4) (lo : ℤ) (height : ℕ) (U V : Finset (Site 3)) :
    extrudedRegion movie lo height (U ∪ V) = extrudedRegion movie lo height U ∪ extrudedRegion movie lo height V := by
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

theorem inward_event_add_stationary {movie : Fin 4} (birth park : EventInterval)
    (base native released static : Finset (Site 3)) (physical capWorld : Finset (Site 4))
    (hSlice : maskedMovieSlice movie (park.lower - 1) physical base = native ∪ released)
    (hPark : physical ∩ extrudedRegion movie park.lower park.width base = extrudedRegion movie park.lower park.width native)
    (hCapSlice : maskedMovieSlice movie (park.lower - 1) capWorld base = static)
    (hCapBirth : capWorld ∩ extrudedRegion movie birth.lower birth.width base = extrudedRegion movie birth.lower birth.width static)
    (hCapPark : capWorld ∩ extrudedRegion movie park.lower park.width base = extrudedRegion movie park.lower park.width static) :
    maskedMovieSlice movie (park.lower - 1) (physical ∪ capWorld) base = (native ∪ static) ∪ released ∧
      (physical ∪ capWorld) ∩ extrudedRegion movie park.lower park.width base =
        extrudedRegion movie park.lower park.width (native ∪ static) ∧
      (physical ∪ capWorld) ∩ extrudedRegion movie birth.lower birth.width base =
        (physical ∩ extrudedRegion movie birth.lower birth.width base) ∪ extrudedRegion movie birth.lower birth.width static := by
  refine ⟨?_, ?_, ?_⟩
  · rw [maskedMovieSlice_union, hSlice, hCapSlice]
    ac_rfl
  · rw [Finset.union_inter_distrib_right, hPark, hCapPark, extrudedRegion_union_sets]
  · rw [Finset.union_inter_distrib_right, hCapBirth]

namespace PreselectedTransverseLanes

variable {τ κ ι σ : Type} {M : ℕ+} {movie : Fin 4} {P : Finset (Box 4)} {scale : ℕ}
  {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem destination_clear_of_originalRegistry {p : τ × Fin 3} (hp : p.1 ∈ I)
    {dest B : HalfOpenLatticeBox 3} (hDest : dest.IsNestedIn (L.box p))
    (hBox : ∃ j ∈ J, B.IsNestedIn (O j)) : dest.SeparatedBy B (gap : ℤ) := by
  obtain ⟨j, hj, hBox⟩ := hBox
  have h := (L.clears_obstacles p hp j hj).mono_endpoints (fun t => ⟨(hDest t).1, (hDest t).2.2⟩)
  exact (h.symm.mono_endpoints (fun t => ⟨(hBox t).1, (hBox t).2.2⟩)).symm

theorem destinations_clear_of_distinctAddresses {p q : τ × Fin 3} (hp : p.1 ∈ I) (hq : q.1 ∈ I) (hne : p ≠ q)
    {dest before : HalfOpenLatticeBox 3} (hDest : dest.IsNestedIn (L.box p))
    (hBefore : before.IsNestedIn (L.box q)) : dest.SeparatedBy before (gap : ℤ) := by
  have h := (L.separated (Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩) hne).mono_endpoints (fun t => ⟨(hDest t).1, (hDest t).2.2⟩)
  exact (h.symm.mono_endpoints (fun t => ⟨(hBefore t).1, (hBefore t).2.2⟩)).symm

theorem destination_clear_recodeRegistry {p : τ × Fin 3} (hp : p.1 ∈ I)
    {dest : HalfOpenLatticeBox 3} (hDest : dest.IsNestedIn (L.box p))
    (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3) (held : ArrayBoundary P movie scale)
    (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie) (key : σ → τ)
    (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (native q).IsNestedIn (O j))
    (hHeld : ∀ q ∈ held.carriers, ∃ j ∈ J, (arrayFootprint movie (held.atom q) scale).IsNestedIn (O j))
    (hFixed : ∀ q ∈ fixed, key q ∈ I ∧ key q ≠ p.1 ∧
      (clip q).footprint.IsNestedIn (L.box (key q, (clip q).normal))) :
    ∀ q ∈ OrdinaryRecodingRegistry.keys nativeKeys held fixed,
      dest.SeparatedBy (OrdinaryRecodingRegistry.box native held clip q) (gap : ℤ) := by
  rintro (q | (q | q)) hq
  · exact L.destination_clear_of_originalRegistry hp hDest
      (hNative q (Finset.inl_mem_disjSum.mp hq))
  · exact L.destination_clear_of_originalRegistry hp hDest
      (hHeld q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)))
  · obtain ⟨hKey, hn, hIn⟩ := hFixed q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    exact L.destinations_clear_of_distinctAddresses hp hKey (fun h => hn ((congrArg Prod.fst h).symm)) hDest hIn

end PreselectedTransverseLanes
end ContinuousRectangleTilings
