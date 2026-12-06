import Theorems.RectangleTilingsActualFullBandOrdinaryBirth
import Theorems.RectangleTilingsActualInwardRunEventInputs

/-! Project the literal birth mask onto its actual old, native, and emitted
footprints. Every disjointness assertion for the reserved old arrays is
then a readback of those chosen boxes. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ProjectedArray.LiteralMoviePorts.disjoint_emitted_from_projected
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper bound forward U) (F : Finset (Site 3))
    (hF : ∀ p, Disjoint (T.orientedParkingClip p).footprint.finsetCells F) (level : ℤ) (height : ℕ) :
    Disjoint (if forward then U else reflectRegion movie 0 U) (extrudedRegion movie level height F) := by
  rw [← T.orientedParkingClip_cover]
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
  exact Finset.disjoint_left.mp (hF p)
    ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2

theorem extruded_disjoint_of_footprints {movie : Fin 4} {z w : ℤ} {H K : ℕ}
    {U V : Finset (Site 3)} (h : Disjoint U V) :
    Disjoint (extrudedRegion movie z H U) (extrudedRegion movie w K V) := by
  exact Finset.disjoint_left.mpr (fun _ hx hy =>
    Finset.disjoint_left.mp h ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2)

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem projected_member_of_wrappedPhysical (reverse : Bool) (x : Site 4)
    (hx : x ∈ (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical)) :
    ∃ p ∈ I, movie.removeNth x ∈ (projectedLatticeBox (W.physicalBox p) movie).finsetCells := by
  have read (x : Site 4) (h : x ∈ W.wrappedPhysical) :
      ∃ p ∈ I, movie.removeNth x ∈ (projectedLatticeBox (W.physicalBox p) movie).finsetCells := by
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp h
    exact ⟨p, hp, ((projectedLatticeBox (W.physicalBox p) movie).mem_finsetCells_iff _).mpr
      (fun j => ((W.physicalBox p).mem_finsetCells_iff x).mp hx (movie.succAbove j))⟩
  cases reverse
  · exact read x hx
  · have h := (mem_reflectRegion movie 0 W.wrappedPhysical x).mp hx
    have hEqual : movie.removeNth (reflectSite movie 0 x) = movie.removeNth x := by
      funext j
      simp [reflectSite, Fin.removeNth]
    have hr := read (reflectSite movie 0 x) h
    rwa [hEqual] at hr

theorem wrappedPhysical_avoids_projectedRoom {events side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outerMargin guard)
    (reverse : Bool) (z : ℤ) (widthMovie : ℕ) {held : Finset (Site 3)} (hHeld : held ⊆ G.machine.finsetCells) :
    Disjoint (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical)
      (extrudedRegion movie z widthMovie held) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx ht
  obtain ⟨p, hp, hp'⟩ := W.projected_member_of_wrappedPhysical reverse x hx
  exact Finset.disjoint_left.mp ((G.originalAvoid p hp).disjoint_finsetCells (Int.natCast_nonneg guard))
    (hHeld ((mem_extrudedRegion _ _ _ _ _).mp ht).2.2) hp'

theorem inward_birthMask_avoids_held
    {events side width depth margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) I
      (fun p => projectedLatticeBox (W.physicalBox p) movie) side width depth margin outerMargin guard)
    {face : ℤ} {upper countBound : ℕ} {reverse : Bool} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face upper countBound (!reverse) U)
    (birth : EventInterval) (physical : Finset (Site 4)) (held prior static : Finset (Site 3))
    (hHeld : held ⊆ G.machine.finsetCells)
    (hPrior : Disjoint prior held) (hStatic : Disjoint static held)
    (hSource : ∀ p, Disjoint (T.orientedParkingClip p).footprint.finsetCells held)
    (hPhysical : physical ∩ extrudedRegion movie birth.lower birth.width (projectedLatticeBox A movie).finsetCells =
      ((if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) ∩
        extrudedRegion movie birth.lower birth.width (projectedLatticeBox A movie).finsetCells) ∪
        extrudedRegion movie birth.lower birth.width static) :
    Disjoint (((physical ∩ extrudedRegion movie birth.lower birth.width (projectedLatticeBox A movie).finsetCells) ∪
      extrudedRegion movie birth.lower birth.width prior) ∪ (if !reverse then U else reflectRegion movie 0 U))
      (extrudedRegion movie birth.lower birth.width held) := by
  rw [hPhysical, Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
  exact ⟨⟨⟨(W.wrappedPhysical_avoids_projectedRoom G reverse birth.lower birth.width hHeld).mono_left Finset.inter_subset_left,
    extruded_disjoint_of_footprints hStatic⟩, extruded_disjoint_of_footprints hPrior⟩,
    T.disjoint_emitted_from_projected held hSource birth.lower birth.width⟩

theorem releasedRunFootprint_complement {c : Finset (PhysicalMovieEvent ι)} {native prior static : Finset (Site 3)}
    (hNative : Disjoint native (W.eventRunStationary c))
    (hPrior : Disjoint prior (W.eventRunStationary c)) (hStatic : Disjoint static (W.eventRunStationary c)) :
    W.eventRunStationary c ⊆ (projectedLatticeBox A movie).finsetCells \ ((native ∪ static) ∪ prior) := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨W.eventRunStationary_subset_projected_ambient c hx, ?_⟩
  rintro h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hNative h hx
    · exact Finset.disjoint_left.mp hStatic h hx
  · exact Finset.disjoint_left.mp hPrior h hx

end ScheduledMovieRealization
end ContinuousRectangleTilings
