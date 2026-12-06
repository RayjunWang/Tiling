import Theorems.RectangleTilingsExtendedOrdinaryBankCertificate
import Theorems.RectangleTilingsActualMovieBank
import Theorems.RectangleTilingsEventRunWallAtlas

/-! Full-normal bank envelopes are separated from every original physical
wrapper. All later retimings of an occupied lane use the same footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)
  {phase : Site 3} {keys : Finset τ} {room : HalfOpenLatticeBox 3} {side bankGap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
    (ScheduledMovieRealization.bankObstacleKeys I) (W.bankObstacle room) side bankGap margin)

theorem bankFootprint_separated_native {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (v, n))) (p : ι) (hp : p ∈ I)
    (hNative : (kind p).isBaseRun = false) :
    X.SeparatedBy (projectedLatticeBox (B p) movie) (bankGap : ℤ) := by
  have h := L.clears_obstacles (v, n) hv (.inl p) (Finset.inl_mem_disjSum.mpr hp)
  rw [show W.bankObstacle room (.inl p) = projectedLatticeBox (W.physicalBox p) movie from rfl,
    W.physicalBox_eq_native p hNative] at h
  exact h.mono_endpoints (fun j => ⟨(hX j).1, (hX j).2.2⟩)

theorem bankFootprint_separated_machine {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (v, n))) :
    room.SeparatedBy X (bankGap : ℤ) := by
  have hMem : Sum.inr () ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ())
  have h := L.clears_obstacles (v, n) hv (.inr ()) hMem
  exact (h.mono_endpoints (fun j => ⟨(hX j).1, (hX j).2.2⟩)).symm

theorem bankBridge_avoids_actualPhysical {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (Y : StraightMovieBridge M movie) (hY : Y.outgoing.footprint.IsNestedIn (L.box (v, n))) (reverse : Bool) :
    Disjoint Y.cells (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) := by
  have hFoot (u : Site 4) :
      u ∈ (if reverse then reflectRegion movie 0 W.wrappedPhysical else W.wrappedPhysical) →
      ∃ i ∈ I, movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
    have nested (s : Site 4) (hs : s ∈ W.wrappedPhysical) :
        ∃ i ∈ I, movie.removeNth s ∈ (projectedLatticeBox (W.physicalBox i) movie).finsetCells := by
      obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
      refine ⟨i, hi, ((projectedLatticeBox (W.physicalBox i) movie).mem_finsetCells_iff _).mpr ?_⟩
      intro j
      exact ((W.physicalBox i).mem_finsetCells_iff s).mp hsi (movie.succAbove j)
    cases reverse
    · exact nested u
    · intro h
      change u ∈ reflectRegion movie 0 W.wrappedPhysical at h
      obtain ⟨i, hi, hu⟩ := nested (reflectSite movie 0 u) ((mem_reflectRegion movie 0 _ _).mp h)
      have he : movie.removeNth (reflectSite movie 0 u) = movie.removeNth u := by
        funext j
        simp [reflectSite, Fin.removeNth]
      exact ⟨i, hi, he ▸ hu⟩
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨i, hi, hProj⟩ := hFoot u hx
  have hSep := L.clears_obstacles (v, n) hv (.inl i) (Finset.inl_mem_disjSum.mpr hi)
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg bankGap))
    (hY.finsetCells_subset ((Y.movieCells_mem u).mp hu).2.2) hProj

theorem eventRunStationary_subset_projected_ambient (b : Finset (PhysicalMovieEvent ι)) :
    W.eventRunStationary b ⊆ (projectedLatticeBox A movie).finsetCells := by
  intro u hu
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hu
  have hn : (projectedLatticeBox (W.runFootprint r).reserve movie).IsNestedIn (projectedLatticeBox A movie) :=
    fun j => (W.runFootprint r).geometry.in_ambient (movie.succAbove j)
  exact hn.finsetCells_subset hr

theorem eventRunStationary_avoids_bank (b : Finset (PhysicalMovieEvent ι))
    {v : τ} {n : Fin 3} (hv : v ∈ keys)
    (X : HalfOpenLatticeBox 3) (hX : X.IsNestedIn (L.box (v, n))) :
    Disjoint (W.eventRunStationary b) X.finsetCells := by
  refine Finset.disjoint_left.mpr ?_
  intro u hu hx
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hu
  have hrI : Sum.inl r.val ∈ ScheduledMovieRealization.bankObstacleKeys I :=
    Finset.inl_mem_disjSum.mpr r.property.1
  have hSep := L.clears_obstacles (v, n) hv (.inl r.val) hrI
  rw [show W.bankObstacle room (.inl r.val) = projectedLatticeBox (W.physicalBox r.val) movie from rfl,
    W.physicalBox_eq_run r] at hSep
  exact Finset.disjoint_left.mp (hSep.disjoint_finsetCells (Int.natCast_nonneg bankGap))
    (hX.finsetCells_subset hx) hr

end ContinuousRectangleTilings.ScheduledMovieRealization
