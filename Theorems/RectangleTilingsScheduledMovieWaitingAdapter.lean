import Theorems.RectangleTilingsScheduledMovieRestore
import Theorems.RectangleTilingsScheduledWaitingCells
import Theorems.RectangleTilingsActualArrayBirthSlots

/-! Consume the actual jointly chosen schedule in waiting inventories,
birth-slot histories, and canonical wrapped-physical keeps. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

open scoped Classical
open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {ambient : HalfOpenLatticeBox 4}
  {I : Finset ι} {hole : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P ambient I hole movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_arrayBirthSlots :
    ∃ slot : Fin S.ordered.length ↪o Fin S.time.chronology.count,
      ∀ e, S.time.chronology.cell (slot e).val = S.band (S.ordered.get e) := by
  apply exists_actualArrayBirthSlots_of_eventList S.time.chronology S.ordered S.band S.order_separated
  intro e he
  exact S.time.event_cells e (by rw [← S.order_cover]; exact List.mem_toFinset.mpr he)

theorem waiting_inventory (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (hole p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (k : ℕ) (hk : k < S.time.chronology.count)
    (hNot : ∀ b ∈ S.clusters, S.time.chronology.cell k ≠ S.band b) :
    0 < (S.time.chronology.cell k).width ∧ (M : ℕ) ∣ (S.time.chronology.cell k).width ∧
      Nonempty (ScheduledWaitingInventory P ambient I hole movie minimum bound clearance kind
        (S.time.chronology.cell k).lower (S.time.chronology.cell k).width) := by
  apply S.time.chronology.scheduledWaitingInventory ambient I hole movie minimum bound clearance kind
    S.clusters S.band S.padding (by constructor <;> omega) S.time.event_cells hGeom hSep hZero
    (fun p hp hr => by
      obtain ⟨b, hb, _, hl, hu⟩ := S.run_events p hp hr
      exact ⟨b, hb, hl, hu⟩)
    (fun p hp hr => by
      constructor
      · intro he
        obtain ⟨b, hb, _, hl, hu⟩ := (S.regular_events p hp hr).1 he
        exact ⟨b, hb, by omega, by omega⟩
      · intro he
        obtain ⟨b, hb, _, hl, hu⟩ := (S.regular_events p hp hr).2 he
        exact ⟨b, hb, by omega, by omega⟩)
    k hk hNot

/-- Actual complete run wrappers have no cells in this non-event gap.
Thus the provisional canonical physical keep agrees literally with the
original physical keep on every waiting cell. -/
theorem wrappedPhysical_waiting_readback (k : ℕ) (hk : k < S.time.chronology.count)
    (hNot : ∀ b ∈ S.clusters, S.time.chronology.cell k ≠ S.band b) :
    S.wrappedPhysical ∩ extrudedRegion movie (S.time.chronology.cell k).lower
      (S.time.chronology.cell k).width (projectedLatticeBox ambient movie).finsetCells =
    S.rawPhysical ∩ extrudedRegion movie (S.time.chronology.cell k).lower
      (S.time.chronology.cell k).width (projectedLatticeBox ambient movie).finsetCells := by
  have hClear := S.time.chronology.non_event_cell_clear S.clusters S.band S.time.event_cells k hk hNot
  have hw := (S.time.chronology.cell k).width_cast
  have hBounds := S.time.chronology.cell_bounds hk
  ext x
  constructor
  · rintro hx
    obtain ⟨hPhys, hSlab⟩ := Finset.mem_inter.mp hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hPhys
    refine Finset.mem_inter.mpr ⟨?_, hSlab⟩
    cases hr : (kind p).isBaseRun
    · exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa [scheduledMoviePhysicalBox, hr] using hx⟩
    · let r : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : scheduledMoviePhysicalBox S.packet p = (S.packet r).reserve := dif_pos ⟨hp, hr⟩
      rw [he] at hx
      have ht := ((S.packet r).reserve.mem_finsetCells_iff _).mp hx movie
      obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ _).mp hSlab
      have hOwner : S.assign r ∈ S.clusters := by
        rw [← S.order_cover]
        exact List.mem_toFinset.mpr (S.assigned r)
      exact ((S.packet r).geometry.not_active_in_waiting_gap (S.time.chronology.cell k).lower
        (S.time.chronology.cell k).width ⟨hBounds.1, by omega⟩
        (by simpa only [show (S.time.chronology.cell k).lower + ((S.time.chronology.cell k).width : ℤ) =
          (S.time.chronology.cell k).upper by omega] using hClear _ hOwner)
        (x movie) ⟨hl, hu⟩ ht).elim
  · exact fun hx => Finset.mem_inter.mpr ⟨S.raw_subset_wrapped (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

theorem waiting_keep_readback (channels : Finset (Site 4))
    (k : ℕ) (hk : k < S.time.chronology.count)
    (hNot : ∀ b ∈ S.clusters, S.time.chronology.cell k ≠ S.band b) :
    (S.wrappedPhysical ∪ channels) ∩ extrudedRegion movie (S.time.chronology.cell k).lower
      (S.time.chronology.cell k).width (projectedLatticeBox ambient movie).finsetCells =
    (S.rawPhysical ∪ channels) ∩ extrudedRegion movie (S.time.chronology.cell k).lower
      (S.time.chronology.cell k).width (projectedLatticeBox ambient movie).finsetCells := by
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, S.wrappedPhysical_waiting_readback k hk hNot]

end ContinuousRectangleTilings.ScheduledDirectionalMovie
