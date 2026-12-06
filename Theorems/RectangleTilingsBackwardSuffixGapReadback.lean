import Theorems.RectangleTilingsActualBackwardEventChronology
import Theorems.RectangleTilingsForwardSuffixGapReadback
import Theorems.RectangleTilingsReflectedActualUniformEventInputs

/-! Actual right-hand waiting masks, on the inward reflected clock.
Native physical columns come from the original scheduler's stationary
inventory on the literal physical interval.  Original source indices
are retained in the complete bridge union.
-/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem backwardSuffix_gap_inventory
    (F : S.BackwardEventChronology) (k : ℕ) (hk : k < F.timeline.count) (hGap : F.tag k = none)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    ∃ physical : Finset (Site 3), physical ⊆ (projectedLatticeBox A movie).finsetCells ∧
      maskedMovieSlice movie ((F.timeline.cell k).lower - 1) (reflectRegion movie 0 W.wrappedPhysical)
        (projectedLatticeBox A movie).finsetCells = physical ∧
      reflectRegion movie 0 W.wrappedPhysical ∩
          extrudedRegion movie (F.timeline.cell k).lower (F.timeline.cell k).width
            (projectedLatticeBox A movie).finsetCells =
        extrudedRegion movie (F.timeline.cell k).lower (F.timeline.cell k).width physical := by
  let C := F.timeline
  change k < C.count at hk
  have hPositive := C.cell_positive hk
  have hWidth := (C.cell k).width_cast
  have hBounds := C.cell_bounds hk
  obtain ⟨hkPos, _⟩ := F.gap_previous k hk hGap
  have hSlack : -(C.cell k).lower + 1 ≤ A.upper movie - (top : ℤ) := by
    have h0 := C.increasing 0 (hkPos.trans hk)
    have hm := C.cut_mono hkPos hk.le
    change C.cut (0 + 1) ≤ C.cut k at hm
    rw [C.origin] at h0
    have hc := C.cell_lower hk
    have hs := S.finalOutsideCut_bounds.2
    omega
  have hEvents (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.backwardEvents) :
      ∃ j < C.count, C.cell j = (S.eventParkingSpan c).reflectTime 0 := by
    obtain ⟨j, hj, ht⟩ := F.original_cells ⟨c, hc⟩
    exact ⟨j, hj, (F.tag_read j hj ⟨c, hc⟩).mp ht⟩
  have hClearBackward := C.non_event_cell_clear S.backwardEvents (fun c => (S.eventParkingSpan c).reflectTime 0)
    hEvents k hk ((F.gap_read k hk).mp hGap)
  have hClear : ∀ c ∈ S.clusters, (S.band c).upper ≤ -(C.cell k).upper ∨
      -(C.cell k).lower + 1 ≤ (S.band c).lower := by
    intro c hc
    cases hd : S.towardCollector c
    · have hcF : c ∈ S.backwardEvents := Finset.mem_filter.mpr ⟨hc, hd⟩
      rcases hClearBackward c hcF with h | h
      · have hr := S.eventParkingSpan_readback c
        simp only [hd, Bool.false_eq_true, if_false] at hr
        dsimp only [EventInterval.reflectTime] at h
        have hp := Int.natCast_pos.mpr hCollar
        exact Or.inr (by omega)
      · have hr : (S.band c).upper ≤ (S.eventParkingSpan c).upper := le_max_left _ _
        dsimp only [EventInterval.reflectTime] at h
        exact Or.inl (by omega)
    · have hp := S.eventParkingSpan_collectorPosition c hc
      simp only [if_pos hd] at hp
      have hu : (S.band c).upper ≤ (S.eventParkingSpan c).upper := le_max_left _ _
      have hn := Int.natCast_nonneg length
      exact Or.inl (by omega)
  have hEnd : -(C.cell k).upper + (((C.cell k).width + 1 : ℕ) : ℤ) = -(C.cell k).lower + 1 := by
    push_cast
    omega
  have hInside : A.lower movie + (bottom : ℤ) ≤ -(C.cell k).upper ∧
      -(C.cell k).upper + (((C.cell k).width + 1 : ℕ) : ℤ) ≤ A.upper movie - (top : ℤ) := by
    rw [hEnd]
    have hWithin := S.time.within.1
    have hn := Int.natCast_nonneg length
    exact ⟨by omega, hSlack⟩
  have hClear' : ∀ c ∈ S.clusters, (S.band c).upper ≤ -(C.cell k).upper ∨
      -(C.cell k).upper + (((C.cell k).width + 1 : ℕ) : ℤ) ≤ (S.band c).lower := by
    rw [hEnd]
    exact hClear
  obtain ⟨V⟩ := S.stationaryInventory_of_clearInterval (-(C.cell k).upper) ((C.cell k).width + 1)
    (Nat.succ_pos _) hInside hClear' minimum bound clearance hGeom hSep hZero
  let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
  let base := (projectedLatticeBox A movie).finsetCells
  have hPhysical : physical ⊆ base := Finset.biUnion_subset.mpr fun p hp => (V.nested p hp).finsetCells_subset
  have hReadOriginal := (W.wrappedPhysical_eventFreeGap_readback _ _ hInside hClear').trans V.reserve_readback.symm
  have hInter (U V : Finset (Site 4)) : reflectRegion movie 0 (U ∩ V) =
      reflectRegion movie 0 U ∩ reflectRegion movie 0 V := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hRead := congrArg (reflectRegion movie 0) hReadOriginal
  rw [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded] at hRead
  have hRefStart : 0 - (-(C.cell k).upper + (((C.cell k).width + 1 : ℕ) : ℤ)) = (C.cell k).lower - 1 := by
    rw [hEnd]
    omega
  rw [hRefStart] at hRead
  refine ⟨physical, hPhysical, ?_, ?_⟩
  · have hs := congrArg (projectedRegionSlice movie ((C.cell k).lower - 1)) hRead
    rw [projectedRegionSlice_clippedSlab movie ((C.cell k).lower - 1) _ _ _ _
      ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.succ_pos _))⟩] at hs
    exact hs.trans (by
      ext x
      exact (mem_projectedRegionSlice_extrudedRegion movie ((C.cell k).lower - 1) ((C.cell k).lower - 1)
        ((C.cell k).width + 1) physical x).trans
          (and_iff_right ⟨le_rfl, lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.succ_pos _))⟩))
  · ext u
    constructor
    · intro hu
      obtain ⟨hW, hu⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      change (C.cell k).lower ≤ u movie at hl
      change u movie < (C.cell k).lower + ((C.cell k).width : ℤ) at hh
      have he : u ∈ reflectRegion movie 0 W.wrappedPhysical ∩
          extrudedRegion movie ((C.cell k).lower - 1) ((C.cell k).width + 1) base :=
        Finset.mem_inter.mpr ⟨hW, (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, hb⟩⟩
      rw [hRead] at he
      exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, ((mem_extrudedRegion _ _ _ _ _).mp he).2.2⟩
    · intro hu
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      change (C.cell k).lower ≤ u movie at hl
      change u movie < (C.cell k).lower + ((C.cell k).width : ℤ) at hh
      have he : u ∈ extrudedRegion movie ((C.cell k).lower - 1) ((C.cell k).width + 1) physical :=
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨by omega, by omega, hp⟩
      rw [← hRead] at he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩⟩

theorem backwardSuffix_gap_world_readback
    (F : S.BackwardEventChronology) (k : ℕ) (hk : k < F.timeline.count) (hGap : F.tag k = none)
    (hLength : 0 < length) (hCollar : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {κ : Type} (J : Finset κ) (born : κ → Fin F.timeline.count) (X Y : κ → StraightMovieBridge M movie)
    (hBirth : ∀ p ∈ J, ∃ c, F.tag (born p).val = some c)
    (hInput : ∀ p ∈ J, (F.timeline.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) < (F.timeline.cell (born p).val).upper)
    (hPark : ∀ p ∈ J, (F.timeline.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).outgoing.start < (F.timeline.cell (born p).val).upper ∧
      (Y p).cut ≤ (F.timeline.cell (born p).val).upper ∧ (-(S.time.lo + (length : ℤ))) ≤ (Y p).arrival)
    (hLane : ∀ p ∈ J, (Y p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    let world := (reflectRegion movie 0 W.wrappedPhysical) ∪ J.biUnion (fun p => (X p).cells ∪ (Y p).cells)
    world ∩ extrudedRegion movie (F.timeline.cell k).lower (F.timeline.cell k).width
      (projectedLatticeBox A movie).finsetCells =
        extrudedRegion movie (F.timeline.cell k).lower (F.timeline.cell k).width
          (maskedMovieSlice movie ((F.timeline.cell k).lower - 1) world (projectedLatticeBox A movie).finsetCells) := by
  intro world
  let C := F.timeline
  change k < C.count at hk
  let chain := J.biUnion fun p => (X p).cells ∪ (Y p).cells
  let lanes := (J.filter fun p => (born p).val < k).biUnion fun p => (Y p).outgoing.footprint.finsetCells
  let base := (projectedLatticeBox A movie).finsetCells
  obtain ⟨physical, hNativeSub, hNativeAt, hNativeGap⟩ := W.backwardSuffix_gap_inventory F k hk hGap hLength hCollar
    minimum bound clearance hGeom hSep hZero
  obtain ⟨hkPos, _⟩ := F.gap_previous k hk hGap
  have hj : k - 1 < C.count := by omega
  have hNext : k - 1 + 1 = k := by omega
  have hNoBirth (p : κ) (hp : p ∈ J) : (born p).val ≠ k := by
    intro he
    obtain ⟨c, hc⟩ := hBirth p hp
    rw [he, hGap] at hc
    contradiction
  have hEnd : (C.cell k).lower + ((C.cell k).width : ℤ) = (C.cell k).upper := by
    have hw := (C.cell k).width_cast
    omega
  have hChain := StraightMovieBridge.online_parkedChain_waiting_cell_readback C J born X Y
    (fun p hp => ⟨(hInput p hp).1, (hInput p hp).2.le⟩)
    (fun p hp => ⟨(hPark p hp).1, (hPark p hp).2.2.1, (hPark p hp).2.2.2⟩) k hk hNoBirth
  have hLaneSub : lanes ⊆ base := Finset.biUnion_subset.mpr fun p hp => hLane p (Finset.mem_filter.mp hp).1
  have hChainGap : chain ∩ extrudedRegion movie (C.cell k).lower (C.cell k).width base =
      extrudedRegion movie (C.cell k).lower (C.cell k).width lanes := by
    ext u
    constructor
    · intro hu
      obtain ⟨hc, hs⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hs
      have he : u ∈ chain.filter (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) :=
        Finset.mem_filter.mpr ⟨hc, hl, by omega⟩
      rwa [hChain] at he
    · intro hu
      have he : u ∈ chain.filter (fun u => (C.cell k).lower ≤ u movie ∧ u movie < (C.cell k).upper) := by
        rw [hChain]
        exact hu
      obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).1,
        (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hLaneSub hp⟩⟩
  have hPreviousEnd : (C.cell (k - 1)).upper = (C.cell k).lower := by
    have h := C.cell_next (k := k - 1) (by omega)
    rwa [hNext] at h
  have hChainAt := StraightMovieBridge.online_parkedChain_rightEdge_readback C J born X Y hInput
    (fun p hp => ⟨(hPark p hp).1, (hPark p hp).2.1, (hPark p hp).2.2.2⟩) (k - 1) hj
  have hKeys : J.filter (fun p => (born p).val ≤ k - 1) = J.filter (fun p => (born p).val < k) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => Nat.le_sub_one_iff_lt hkPos)
  rw [hPreviousEnd, hKeys] at hChainAt
  have hMask : maskedMovieSlice movie ((C.cell k).lower - 1) world base = physical ∪ lanes := by
    unfold maskedMovieSlice
    have he : projectedRegionSlice movie ((C.cell k).lower - 1) world =
        projectedRegionSlice movie ((C.cell k).lower - 1) (reflectRegion movie 0 W.wrappedPhysical) ∪
          projectedRegionSlice movie ((C.cell k).lower - 1) chain := by
      ext x
      simp only [world, chain, mem_projectedRegionSlice, Finset.mem_union]
    rw [he, hChainAt, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hLaneSub]
    exact congrArg (fun U => U ∪ lanes) hNativeAt
  rw [hMask]
  change ((reflectRegion movie 0 W.wrappedPhysical) ∪ chain) ∩ _ = _
  rw [Finset.union_inter_distrib_right, hNativeGap, hChainGap]
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto


end ScheduledMovieRealization
end ContinuousRectangleTilings
