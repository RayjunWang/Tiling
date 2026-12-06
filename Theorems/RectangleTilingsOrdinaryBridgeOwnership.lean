import Theorems.RectangleTilingsOrdinaryAppendedSources
import Theorems.RectangleTilingsActualProtectedRunBatches

/-! Inside a wrapped hole, an original source bridge contributes only
the literal emitted clip. Its later continuation travels in the
recoding complement, where the old run wrapper has been released. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

variable {M : ℕ+} {movie : Fin 4}

theorem owned_cells_eq_original_clip (X : StraightMovieBridge M movie)
    (park : EventInterval) (base stationary : Finset (Site 3)) (physical : Finset (Site 4))
    (hCut : X.cut = park.lower) (hEnd : X.arrival + ((X.arrivalWidth : ℕ) : ℤ) ≤ park.upper)
    (hInside : X.outgoing.footprint.finsetCells ⊆ base)
    (hApart : Disjoint X.outgoing.footprint.finsetCells stationary)
    (hRead : physical ∩ extrudedRegion movie park.lower park.width base =
      extrudedRegion movie park.lower park.width stationary) :
    X.cells ∩ physical = X.outgoing.movieCells ∩ physical := by
  ext u
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨?_, hp⟩
    obtain ⟨hl, hu, hf⟩ := (X.movieCells_mem u).mp hx
    have hWidth := park.width_cast
    have hb : u movie < X.cut := by
      by_contra hn
      have hz : u ∈ extrudedRegion movie park.lower park.width base := by
        refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨?_, ?_, hInside hf⟩
        · omega
        · omega
      have hh := Finset.mem_inter.mpr ⟨hp, hz⟩
      rw [hRead] at hh
      exact Finset.disjoint_left.mp hApart hf ((mem_extrudedRegion _ _ _ _ _).mp hh).2.2
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hb, hf⟩
  · rintro ⟨hx, hp⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx), hp⟩

theorem family_owned_cells_of_original_clips {κ : Type} (keys : Finset κ)
    (X Y : κ → StraightMovieBridge M movie) (physical : Finset (Site 4))
    (hX : ∀ p ∈ keys, (X p).cells ∩ physical = (X p).outgoing.movieCells ∩ physical)
    (hY : ∀ p ∈ keys, Disjoint (Y p).cells physical) :
    (keys.biUnion (fun p => (X p).cells ∪ (Y p).cells)) ∩ physical =
      keys.biUnion (fun p => (X p).outgoing.movieCells ∩ physical) := by
  ext u
  constructor
  · intro hu
    obtain ⟨hXY, hU⟩ := Finset.mem_inter.mp hu
    obtain ⟨p, hp, hXY⟩ := Finset.mem_biUnion.mp hXY
    rcases Finset.mem_union.mp hXY with hx | hy
    · exact Finset.mem_biUnion.mpr ⟨p, hp, hX p hp ▸ Finset.mem_inter.mpr ⟨hx, hU⟩⟩
    · exact False.elim (Finset.disjoint_left.mp (hY p hp) hy hU)
  · intro hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    rw [← hX p hp] at hu
    obtain ⟨hx, hU⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ hx⟩, hU⟩

end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V) (hDis : Disjoint U V)

theorem appended_sources_owned_cells (physical : Finset (Site 4))
    (hOrdinary : Disjoint (if forward then U else reflectRegion movie 0 U) physical)
    (hRun : (if forward then V else reflectRegion movie 0 V) ⊆ physical) :
    Finset.univ.biUnion (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells ∩ physical) =
      if forward then V else reflectRegion movie 0 V := by
  let left := if forward then U else reflectRegion movie 0 U
  let right := if forward then V else reflectRegion movie 0 V
  have hCover : Finset.univ.biUnion (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells) = left ∪ right := by
    refine (ordinary.append run hDis).orientedParkingClip_cover.trans ?_
    by_cases h : forward = true
    · simp only [left, right, if_pos h]
    · simp only [left, right, if_neg h, reflectRegion_union]
  change _ = right
  ext u
  constructor
  · intro hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hs, hp⟩ := Finset.mem_inter.mp hu
    have h := hCover ▸ Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hs⟩
    exact (Finset.mem_union.mp h).resolve_left (fun hl => Finset.disjoint_left.mp hOrdinary hl hp)
  · intro hu
    have hn : u ∈ Finset.univ.biUnion (fun p => ((ordinary.append run hDis).orientedParkingClip p).movieCells) :=
      hCover.symm ▸ Finset.mem_union_right _ hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hp, hRun hu⟩⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
