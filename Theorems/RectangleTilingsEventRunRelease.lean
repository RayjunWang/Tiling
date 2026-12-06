import Theorems.RectangleTilingsRealizedEventSubbandReadback
import Theorems.RectangleTilingsRecodingSourceClearance
import Theorems.RectangleTilingsForwardSuffixGapReadback
import Theorems.RectangleTilingsRecodingSourceClearance

/-! The core's last inward slice retains the run enclosures. The next
recoding interval releases those exact positively tiled projections. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

private theorem point_in_box {E : HalfOpenLatticeBox 4} (z : ℤ) (x : Site 3) :
    movie.insertNth z x ∈ E.finsetCells ↔
      (E.lower movie ≤ z ∧ z < E.upper movie) ∧ x ∈ (projectedLatticeBox E movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨by simpa only [Fin.insertNth_apply_same] using h movie,
      fun j => by simpa only [Fin.insertNth_apply_succAbove] using h (movie.succAbove j)⟩
  · rintro ⟨ht, hx⟩ j
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using ht
    · simpa only [Fin.insertNth_apply_succAbove] using hx i

theorem eventRun_release_positive (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters) :
    FiniteRegionTiling (deleteAxisPalette P movie) (W.eventRunStationary C) := by
  let runs := (physicalRunInventory I kind).filter fun r => S.assign r = C
  let E (r : PhysicalRunIndex I kind) := (W.runFootprint r).reserve
  let rod (r : PhysicalRunIndex I kind) := projectedLatticeBox (E r) movie
  have hEvent : C ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hC)
  have hInterior (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧ (S.band c).upper ≤ A.upper movie - (top : ℤ) := by
    have hs : c ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hc
    exact ⟨(S.band_bounds c hs).1, (S.band_bounds c hs).2.2.1⟩
  let z := (S.band C).lower
  have hTime (r : PhysicalRunIndex I kind) (hr : r ∈ runs) :
      (E r).lower movie ≤ z ∧ z < (E r).upper movie :=
    ((W.runFootprint r).geometry.movie_active_iff_assignedBand S.ordered S.band (S.assign r) C
      (S.assigned r) hEvent S.order_separated hInterior z ⟨le_rfl, (S.band_bounds C hC).2.1⟩).mpr
        (Finset.mem_filter.mp hr).2
  have hPair : (runs : Set (PhysicalRunIndex I kind)).PairwiseDisjoint (fun r => (rod r).finsetCells) := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (W.run_disjoint hne)
      ((point_in_box z x).mpr ⟨hTime r hr, hx⟩) ((point_in_box z x).mpr ⟨hTime s hs, hy⟩)
  obtain ⟨tile, ht, _, _⟩ := hP 0 1 (by decide) 2 2 Nat.prime_two Nat.prime_two
  let T : ↥(deleteAxisPalette P movie) := ⟨deleteAxisBox movie tile, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩
  apply FiniteRegionTiling.biUnion runs (fun r => (rod r).finsetCells) hPair
  intro r _
  obtain ⟨tiles, _, hDis, hCover⟩ := exists_multipleGridTiling (rod r) T
    (fun j => ((W.runFootprint r).geometry.in_ambient (movie.succAbove j)).2.1)
    (fun j => (Int.natCast_dvd_natCast.mpr (hM tile ht (movie.succAbove j))).trans
      ((W.runFootprint r).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)))
  exact ⟨tiles, hDis, hCover⟩

/-- At the emitter edge, the physical change into parking is exactly
the release of the assigned full run wrappers. Native columns are
identical on the two lattice levels adjacent to that face. -/
theorem recoding_seam_physical_readback (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.clusters)
    (hHeight : 0 < S.recodingHeight) {g0 B0 G : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind
      (S.recodingInterval C).lower S.recodingHeight) :
    let face := S.recodingEmitFace C
    let edge := if S.towardCollector C then face - 1 else face
    let base := (projectedLatticeBox A movie).finsetCells
    let native := V.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    maskedMovieSlice movie edge W.wrappedPhysical base = native ∪ W.eventRunStationary C ∧
      Disjoint native (W.eventRunStationary C) := by
  intro face edge base native
  let probe := if S.towardCollector C then face else face - 1
  have hBand := S.band_bounds C hC
  have hEdge : (S.band C).lower ≤ edge ∧ edge < (S.band C).upper := by
    by_cases hd : S.towardCollector C = true
    · simp only [edge, face, ScheduledDirectionalMovie.recodingEmitFace, if_pos hd]
      omega
    · simp only [edge, face, ScheduledDirectionalMovie.recodingEmitFace, if_neg hd]
      omega
  have hProbe : (S.recodingInterval C).lower ≤ probe ∧
      probe < (S.recodingInterval C).lower + (S.recodingHeight : ℤ) := by
    have hh := Int.natCast_pos.mpr hHeight
    by_cases hd : S.towardCollector C = true
    · simp only [probe, face, ScheduledDirectionalMovie.recodingEmitFace,
        ScheduledDirectionalMovie.recodingInterval, EventInterval.recodingWindow, if_pos hd]
      omega
    · simp only [probe, face, ScheduledDirectionalMovie.recodingEmitFace,
        ScheduledDirectionalMovie.recodingInterval, EventInterval.recodingWindow, if_neg hd]
      omega
  have hNative (p : ι) (hp : p ∈ I) (hk : (kind p).isBaseRun = false) :
      ((B p).lower movie ≤ edge ∧ edge < (B p).upper movie) ↔ p ∈ V.active := by
    have hl := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hp hk false
    have hu := S.regular_endpoint_ne_recodingEmitFace C hC hHeight p hp hk true
    change (B p).lower movie ≠ face at hl
    change (B p).upper movie ≠ face at hu
    refine Iff.trans ?_ (V.active_iff p hp probe hProbe.1 hProbe.2)
    by_cases hd : S.towardCollector C = true
    · simp only [edge, probe, if_pos hd]
      omega
    · simp only [edge, probe, if_neg hd]
      omega
  have hEvent : C ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hC)
  have hInterior (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.ordered) :
      A.lower movie + (bottom : ℤ) ≤ (S.band c).lower ∧ (S.band c).upper ≤ A.upper movie - (top : ℤ) := by
    have hs : c ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hc
    exact ⟨(S.band_bounds c hs).1, (S.band_bounds c hs).2.2.1⟩
  have hRun (r : PhysicalRunIndex I kind) :
      ((W.runFootprint r).reserve.lower movie ≤ edge ∧ edge < (W.runFootprint r).reserve.upper movie) ↔
        S.assign r = C :=
    (W.runFootprint r).geometry.movie_active_iff_assignedBand S.ordered S.band (S.assign r) C
      (S.assigned r) hEvent S.order_separated hInterior edge hEdge
  have hAt : ∀ x : Site 3, movie.insertNth edge x ∈ W.wrappedPhysical ↔
      x ∈ native ∪ W.eventRunStationary C := by
    intro x
    simp only [W.wrappedPhysical_eq_native_union_run, eventRunStationary, native,
      Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro (⟨p, ⟨hp, hk⟩, hx⟩ | ⟨r, hr, hx⟩)
      · obtain ⟨ht, hx⟩ := (point_in_box edge x).mp hx
        exact Or.inl ⟨p, (hNative p hp hk).mp ht, hx⟩
      · obtain ⟨ht, hx⟩ := (point_in_box edge x).mp hx
        exact Or.inr ⟨r, ⟨hr, (hRun r).mp ht⟩, hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨r, ⟨hr, hOwn⟩, hx⟩)
      · exact Or.inl ⟨p, ⟨V.subset hp, V.nonrun p hp⟩,
          (point_in_box edge x).mpr ⟨(hNative p (V.subset hp) (V.nonrun p hp)).mpr hp, hx⟩⟩
      · exact Or.inr ⟨r, hr, (point_in_box edge x).mpr ⟨(hRun r).mpr hOwn, hx⟩⟩
  have hInside : native ∪ W.eventRunStationary C ⊆ base :=
    Finset.union_subset (Finset.biUnion_subset.mpr (fun p hp => (V.nested p hp).finsetCells_subset))
      (W.eventRunStationary_fits C)
  refine ⟨?_, ?_⟩
  · ext x
    simp only [maskedMovieSlice, Finset.mem_inter, mem_projectedRegionSlice, hAt]
    exact and_iff_left_of_imp (fun h => hInside h)
  · apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hOwner, hr⟩ := Finset.mem_biUnion.mp hr
    have hDifferent : r.val ≠ p := W.native_owner_ne_run p (V.nonrun p hp) r |>.symm
    exact Finset.disjoint_left.mp (W.run_avoids_physical r p (V.subset hp) hDifferent)
      ((point_in_box edge x).mpr ⟨(hRun r).mpr (Finset.mem_filter.mp hOwner).2, hr⟩)
      ((point_in_box edge x).mpr ⟨(hNative p (V.subset hp) (V.nonrun p hp)).mpr hp, hx⟩)

end ContinuousRectangleTilings.ScheduledMovieRealization
