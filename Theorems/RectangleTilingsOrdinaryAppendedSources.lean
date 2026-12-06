import Theorems.RectangleTilingsPositiveOrdinaryRecoding
import Theorems.RectangleTilingsProtectedRunEmissionReadback
import Theorems.RectangleTilingsActualEventSourceParking

/-! Read the actual source requirements for one ordinary recoding from
its two literal emitted families. Run-owned sources remain in the
physical wrapper and the exterior sources occur once in the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper leftBound rightBound : ℕ}
  {forward : Bool} {U V : Finset (Site 4)}
  (ordinary : LiteralMoviePorts M movie face upper leftBound forward U)
  (run : LiteralMoviePorts M movie face upper rightBound forward V)
  (hDis : Disjoint U V)

theorem appended_source_requirements
    {P : Finset (Box 4)} {κ : Type} {B : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {park : EventInterval} {arrival : ℤ}
    {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) (ordinary.append run hDis) B J obstacle park arrival gap margin minWidth slotNeed)
    (birth : EventInterval) (hCut : birth.upper = park.lower) (physical : Finset (Site 4))
    (native prior released : Finset (Site 3))
    (hExterior : (if forward then U else reflectRegion movie 0 U) ⊆ extrudedRegion movie birth.lower birth.width B.finsetCells)
    (hExteriorApart : ∀ p : Fin ordinary.count, Disjoint (ordinary.orientedParkingClip p).footprint.finsetCells
      ((native ∪ prior) ∪ released))
    (hReleased : released ⊆ B.finsetCells \ (native ∪ prior))
    (hRunCells : ∀ p : Fin run.count, (run.orientedParkingClip p).movieCells ⊆ physical)
    (hRunFoot : ∀ p : Fin run.count, (run.orientedParkingClip p).footprint.finsetCells ⊆ released)
    (hStarts : ∀ p : Fin run.count, birth.lower ≤ (run.orientedParkingClip p).start) :
    let T := ordinary.append run hDis
    let external := ordinary.compositeLeft run hDis
    (∀ p, birth.lower ≤ (T.orientedParkingClip p).start) ∧
    (∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ B.finsetCells) ∧
    (∀ p ∈ external, (T.orientedParkingClip p).movieCells ⊆ extrudedRegion movie birth.lower birth.width B.finsetCells) ∧
    (∀ p : Fin T.count, p ∉ external →
      (Q.steps.X ⟨p, Finset.mem_univ _⟩).cells ∩ extrudedRegion movie birth.lower birth.width B.finsetCells ⊆ physical) ∧
    (∀ p : Fin T.count, p ∉ external → (T.orientedParkingClip p).footprint.finsetCells ⊆ released) ∧
    Disjoint released (external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells)) ∧
    released ∪ external.biUnion (fun p => (T.orientedParkingClip p).footprint.finsetCells) ⊆
      B.finsetCells \ (native ∪ prior) ∧
    external.biUnion (fun p => (T.orientedParkingClip p).movieCells) = if forward then U else reflectRegion movie 0 U := by
  intro T external
  have hSect (p : Fin ordinary.count) : (ordinary.orientedParkingClip p).movieCells ⊆
      extrudedRegion movie birth.lower birth.width B.finsetCells := by
    intro u hu
    apply hExterior
    rw [← ordinary.orientedParkingClip_cover]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
  have hBase (p : Fin ordinary.count) : (ordinary.orientedParkingClip p).footprint.finsetCells ⊆ B.finsetCells :=
    ordinary.orientedParkingClip_inside_of_cells p birth B.finsetCells (hSect p)
  have hStart (p : Fin ordinary.count) : birth.lower ≤ (ordinary.orientedParkingClip p).start := by
    let clip := ordinary.orientedParkingClip p
    let x : Site 4 := movie.insertNth (α := fun _ => ℤ) clip.start clip.footprint.lower
    have hu : x ∈ clip.movieCells := by
      rw [PeriodicMovieClip.movieCells, mem_extrudedRegion]
      simp only [x, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      refine ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (ordinary.orientedParkingClip_pos p)), ?_⟩
      exact (clip.footprint.mem_finsetCells_iff _).mpr
        (fun j => ⟨le_rfl, ordinary.orientedParkingClip_positive p j⟩)
    simpa only [x, Fin.insertNth_apply_same] using ((mem_extrudedRegion _ _ _ _ _).mp (hSect p hu)).1
  have hX (p : Fin T.count) (h : p ∈ external) : ∃ q : Fin ordinary.count,
      T.orientedParkingClip p = ordinary.orientedParkingClip q := by
    obtain ⟨q, hq⟩ := (ordinary.compositeLeft_read run hDis p).mp h
    exact ⟨q, by simp only [T, ordinary.append_orientedClip run hDis, hq, Sum.elim_inl]⟩
  have hY (p : Fin T.count) (h : p ∉ external) : ∃ q : Fin run.count,
      T.orientedParkingClip p = run.orientedParkingClip q := by
    obtain ⟨q, hq⟩ := (ordinary.compositeRight_read run hDis p).mp h
    exact ⟨q, by simp only [T, ordinary.append_orientedClip run hDis, hq, Sum.elim_inr]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ordinary.append_oriented_geometry run hDis (fun clip => birth.lower ≤ clip.start) hStart hStarts
  · exact ordinary.append_oriented_geometry run hDis (fun clip => clip.footprint.finsetCells ⊆ B.finsetCells)
      hBase (fun p => (hRunFoot p).trans (hReleased.trans Finset.sdiff_subset))
  · intro p hp
    obtain ⟨q, hq⟩ := hX p hp
    rw [hq]
    exact hSect q
  · intro p hp u hu
    obtain ⟨q, hq⟩ := hY p hp
    obtain ⟨hx, hv⟩ := Finset.mem_inter.mp hu
    have ht := ((mem_extrudedRegion _ _ _ _ _).mp hv).2.1
    have hWidth := birth.width_cast
    have hV : u movie < park.lower := by omega
    have hs := (Q.before_parking_is_source p u hV).mp hx
    change u ∈ (T.orientedParkingClip p).movieCells at hs
    rw [hq] at hs
    exact hRunCells q hs
  · intro p hp
    obtain ⟨q, hq⟩ := hY p hp
    rw [hq]
    exact hRunFoot q
  · apply Finset.disjoint_left.mpr
    intro u hu hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq⟩ := hX p hp
    rw [hq] at hx
    exact Finset.disjoint_left.mp (hExteriorApart q) hx (Finset.mem_union_right _ hu)
  · refine Finset.union_subset hReleased (Finset.biUnion_subset.mpr ?_)
    intro p hp u hu
    obtain ⟨q, hq⟩ := hX p hp
    rw [hq] at hu
    exact Finset.mem_sdiff.mpr ⟨hBase q hu, fun hm => Finset.disjoint_left.mp (hExteriorApart q) hu (Finset.mem_union_left _ hm)⟩
  · ext u
    have hOne := Finset.ext_iff.mp (ordinary.compositeLeft_biUnion run hDis PeriodicMovieClip.movieCells) u
    have hTwo := Finset.ext_iff.mp ordinary.orientedParkingClip_cover u
    simp only [T, external, Finset.mem_biUnion] at hOne hTwo ⊢
    exact hOne.trans hTwo

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
