import Theorems.RectangleTilingsEventParkingChronology
import Theorems.RectangleTilingsRealizedMovieRestoration
import Theorems.RectangleTilingsScheduledMovieWaitingAdapter

/-! Actual oriented run wrappers are absent from event-free outside
intervals. An enlarged event-and-parking chronology therefore supplies
the original bounded stationary inventory without any wrapper geometry
assumption, and the literal current bridge reserve has its exact old
parked-prefix footprint on a waiting cell. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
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

theorem wrappedPhysical_eventFreeGap_readback (lo : ℤ) (height : ℕ)
    (hSpan : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (height : ℤ) ≤ A.upper movie - (top : ℤ))
    (hClear : ∀ c ∈ S.clusters, (S.band c).upper ≤ lo ∨ lo + (height : ℤ) ≤ (S.band c).lower) :
    W.wrappedPhysical ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells =
      W.rawPhysical ∩ extrudedRegion movie lo height (projectedLatticeBox A movie).finsetCells := by
  ext u
  constructor
  · intro hu
    obtain ⟨hPhysical, hSlab⟩ := Finset.mem_inter.mp hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hPhysical
    refine Finset.mem_inter.mpr ⟨?_, hSlab⟩
    cases hr : (kind p).isBaseRun
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa [physicalBox, hr] using hu⟩
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have hBox : W.physicalBox p = (W.packet r).reserve := dif_pos ⟨hp, hr⟩
      rw [hBox] at hu
      have hOwner : S.assign r ∈ S.clusters := by
        rw [← S.order_cover, List.mem_toFinset]
        exact S.assigned r
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hSlab
      exact ((W.packet r).geometry.not_active_in_waiting_gap lo height hSpan
        (hClear _ hOwner) (u movie) ⟨hl, hh⟩ (((W.packet r).reserve.mem_finsetCells_iff u).mp hu movie)).elim
  · intro hu
    exact Finset.mem_inter.mpr ⟨W.raw_subset_wrapped (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩

theorem waiting_cell_of_eventParkingChronology
    (T : LiteralMovieChronology (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M)
    (hEvents : ∀ c ∈ S.clusters, ∃ j < T.count, T.cell j = S.eventParkingSpan c)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (k : ℕ) (hk : k < T.count) (hNot : ∀ c ∈ S.clusters, T.cell k ≠ S.eventParkingSpan c) :
    0 < (T.cell k).width ∧ (M : ℕ) ∣ (T.cell k).width ∧
    ∃ V : ScheduledWaitingInventory P A I B movie minimum bound clearance kind (T.cell k).lower (T.cell k).width,
      W.wrappedPhysical ∩ extrudedRegion movie (T.cell k).lower (T.cell k).width (projectedLatticeBox A movie).finsetCells =
        extrudedRegion movie (T.cell k).lower (T.cell k).width
          (V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells) := by
  have hWidth : (T.cell k).lower + ((T.cell k).width : ℤ) = (T.cell k).upper := by
    have h := (T.cell k).width_cast
    omega
  have hPositive : 0 < (T.cell k).width := by
    have h := T.cell_positive hk
    have hw := (T.cell k).width_cast
    omega
  have hBounds := T.cell_bounds hk
  have hClearSpan := T.non_event_cell_clear S.clusters S.eventParkingSpan hEvents k hk hNot
  have hClear (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
      (S.band c).upper ≤ (T.cell k).lower ∨ (T.cell k).lower + ((T.cell k).width : ℤ) ≤ (S.band c).lower := by
    rcases hClearSpan c hc with h | h
    · exact Or.inl ((le_max_left _ _).trans h)
    · exact Or.inr (hWidth.trans_le (h.trans (min_le_left _ _)))
  obtain ⟨V⟩ := exists_scheduledWaitingInventory A I B movie M minimum bound clearance kind S.clusters S.band
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) (T.cell k).lower (T.cell k).width S.padding
    hPositive ⟨by omega, hBounds.1, by rw [hWidth]; exact hBounds.2, by omega⟩ hClear hGeom hSep hZero
    (fun p hp hr => by
      obtain ⟨c, hc, _, hl, hu⟩ := S.run_events p hp hr
      exact ⟨c, hc, hl, hu⟩)
    (fun p hp hr => by
      constructor
      · intro he
        obtain ⟨c, hc, _, hl, hu⟩ := (S.regular_events p hp hr).1 he
        exact ⟨c, hc, by omega, by omega⟩
      · intro he
        obtain ⟨c, hc, _, hl, hu⟩ := (S.regular_events p hp hr).2 he
        exact ⟨c, hc, by omega, by omega⟩)
  refine ⟨hPositive, T.cell_width_dvd hk, V, ?_⟩
  exact (W.wrappedPhysical_eventFreeGap_readback (T.cell k).lower (T.cell k).width
    ⟨hBounds.1, by rw [hWidth]; exact hBounds.2⟩ hClear).trans V.reserve_readback.symm

end ScheduledMovieRealization

theorem StraightMovieBridge.online_parkedChain_waiting_cell_readback {ι : Type} {M : ℕ+} {movie : Fin 4}
    {start finish : ℤ} (T : LiteralMovieChronology start finish M)
    (I : Finset ι) (born : ι → Fin T.count) (X Y : ι → StraightMovieBridge M movie)
    (hInput : ∀ p ∈ I, (T.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (T.cell (born p).val).upper)
    (hPark : ∀ p ∈ I, (T.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).cut ≤ (T.cell (born p).val).upper ∧ finish ≤ (Y p).arrival)
    (k : ℕ) (hk : k < T.count) (hNotBorn : ∀ p ∈ I, (born p).val ≠ k) :
    ((I.biUnion fun p => (X p).cells ∪ (Y p).cells).filter
      (fun u => (T.cell k).lower ≤ u movie ∧ u movie < (T.cell k).upper)) =
    extrudedRegion movie (T.cell k).lower (T.cell k).width
      ((I.filter fun p => (born p).val < k).biUnion fun p => (Y p).outgoing.footprint.finsetCells) := by
  have h := StraightMovieBridge.online_parkedChain_cell_readback T I born X Y hInput hPark k hk
  have hEmpty : I.filter (fun p => (born p).val = k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hNotBorn p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  simpa only [hEmpty, Finset.biUnion_empty, Finset.union_empty] using h

end ContinuousRectangleTilings
