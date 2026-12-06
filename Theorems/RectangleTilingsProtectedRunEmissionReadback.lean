import Theorems.RectangleTilingsProtectedRunBankReadback
import Theorems.RectangleTilingsEventRunRelease
import Theorems.RectangleTilingsOrdinarySourcePartition

/-! A protected run's input belongs to the same actual wrapper that is
released at recoding. Both the full clip and projected footprint retain
this ownership when the right chronology is reflected. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper bound forward U)

theorem orientedParkingClip_pos (p : Fin T.count) : 0 < (T.orientedParkingClip p).width :=
  (T.movieWidth_pos_le p).1

theorem orientedParkingClip_inside_of_cells (p : Fin T.count) (V : EventInterval) (base : Finset (Site 3))
    (hRegion : (T.orientedParkingClip p).movieCells ⊆ extrudedRegion movie V.lower V.width base) :
    (T.orientedParkingClip p).footprint.finsetCells ⊆ base := by
  intro u hu
  let X := T.orientedParkingClip p
  have hx : movie.insertNth X.start u ∈ X.movieCells := by
    rw [PeriodicMovieClip.movieCells, mem_extrudedRegion]
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    exact ⟨le_rfl, lt_add_of_pos_right X.start (Int.natCast_pos.mpr (T.orientedParkingClip_pos p)), hu⟩
  have h := ((mem_extrudedRegion _ _ _ _ _).mp (hRegion hx)).2.2
  rwa [Fin.removeNth_insertNth] at h

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))
  (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
  (hDis : Pairwise fun p q => Disjoint (Q p).packet.reserve.finsetCells (Q q).packet.reserve.finsetCells)
  (b : Finset (PhysicalMovieEvent ι))

theorem protectedRunBatch_emission_readback (W : ScheduledMovieRealization S)
    (hReserve : ∀ r, (W.packet r).reserve = (Q r).packet.reserve)
    (p : Fin (S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b).count) :
    let T := S.protectedRunSourceBatch_withBound direction Q ha upper hWidth hDis b
    let phys := if direction b then W.wrappedPhysical else reflectRegion movie 0 W.wrappedPhysical
    (T.orientedParkingClip p).movieCells ⊆ phys ∧
      (T.orientedParkingClip p).footprint.finsetCells ⊆ W.eventRunStationary b := by
  intro T phys
  let e := (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose
  let r := (e p).1.val
  have hIn : r ∈ physicalRunInventory I kind := mem_physicalRunInventory r
  have hOwn : S.assign r = b := (S.protectedRunSourceBatch_exact_index direction Q ha upper hWidth hDis b).choose_spec p |>.2.2
  have hNest := S.protectedRunBatch_nested_owner direction Q ha upper hWidth hDis b W hReserve p
  change (T.box p).IsNestedIn (W.physicalBox r.val) ∧
    (T.orientedParkingClip p).footprint.IsNestedIn (projectedLatticeBox (W.physicalBox r.val) movie) at hNest
  rw [W.physicalBox_eq_run r] at hNest
  refine ⟨?_, ?_⟩
  · have hBox : (T.box p).finsetCells ⊆ W.wrappedPhysical := by
      intro x hx
      rw [W.wrappedPhysical_eq_native_union_run]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hIn, hNest.1.finsetCells_subset hx⟩)
    rw [T.orientedParkingClip_region]
    by_cases h : direction b = true
    · simpa only [phys, if_pos h] using hBox
    · simpa only [phys, if_neg h] using reflectRegion_subset movie 0 hBox
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hIn, hOwn⟩, hNest.2.finsetCells_subset hx⟩

end ContinuousRectangleTilings.ScheduledDirectionalMovie
