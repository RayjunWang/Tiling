import Theorems.RectangleTilingsScheduledDirectionalMovie
import Theorems.RectangleTilingsScheduledCapWrapReadback

/-! Restore each complete long run after the array chronology is joined,
including its pieces on both sides of a cap cut. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def physicalRunInventory {ι : Type} {movie : Fin 4} (I : Finset ι)
    (kind : ι → DirectionalHoleKind movie) : Finset (PhysicalRunIndex I kind) := by
  classical
  exact I.subtype (fun p => p ∈ I ∧ (kind p).isBaseRun = true)

theorem mem_physicalRunInventory {ι : Type} {movie : Fin 4} {I : Finset ι}
    {kind : ι → DirectionalHoleKind movie} (p : PhysicalRunIndex I kind) :
    p ∈ physicalRunInventory I kind := by
  classical
  unfold physicalRunInventory
  exact Finset.mem_subtype.mpr p.property.1

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def rawPhysical
    (_ : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) :
    Finset (Site 4) := I.biUnion fun p => (B p).finsetCells

def wrappedPhysical : Finset (Site 4) := I.biUnion fun p => (scheduledMoviePhysicalBox S.packet p).finsetCells

def runChannels : Finset (Site 4) :=
  (physicalRunInventory I kind).biUnion fun p => (S.packet p).ports

theorem raw_subset_wrapped : S.rawPhysical ⊆ S.wrappedPhysical := by
  classical
  intro u hu
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  apply Finset.mem_biUnion.mpr
  refine ⟨p, hp, ?_⟩
  cases hr : (kind p).isBaseRun
  · simpa [scheduledMoviePhysicalBox, hr] using hu
  · have he : scheduledMoviePhysicalBox S.packet p = (S.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
    rw [he]
    exact (S.packet ⟨p, hp, hr⟩).geometry.contains_hole.finsetCells_subset hu

/-- Exact readback of the provisional reserve before restoring any run. -/
theorem wrappedPhysical_eq_native_union :
    S.wrappedPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (S.packet p).reserve.finsetCells) := by
  classical
  ext u
  simp only [wrappedPhysical, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases hr : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, hr⟩, by simpa [scheduledMoviePhysicalBox, hr] using hu⟩
    · have he : scheduledMoviePhysicalBox S.packet p = (S.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      exact Or.inr ⟨⟨p, hp, hr⟩, mem_physicalRunInventory _, he ▸ hu⟩
  · rintro (⟨p, ⟨hp, hr⟩, hu⟩ | ⟨p, _, hu⟩)
    · exact ⟨p, hp, by simpa [scheduledMoviePhysicalBox, hr] using hu⟩
    · have he : scheduledMoviePhysicalBox S.packet p.val = (S.packet p).reserve := dif_pos p.property
      exact ⟨p.val, p.property.1, he.symm ▸ hu⟩

theorem rawPhysical_eq_native_union :
    S.rawPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (B p.val).finsetCells) := by
  classical
  ext u
  simp only [rawPhysical, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hu⟩
    cases hr : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, hr⟩, hu⟩
    · exact Or.inr ⟨⟨p, hp, hr⟩, mem_physicalRunInventory _, hu⟩
  · rintro (⟨p, ⟨hp, _⟩, hu⟩ | ⟨p, _, hu⟩)
    · exact ⟨p, hp, hu⟩
    · exact ⟨p.val, p.property.1, hu⟩

theorem runChannels_disjoint_rawPhysical : Disjoint S.rawPhysical S.runChannels := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
  by_cases he : q.val = p
  · subst p
    exact Finset.disjoint_left.mp (S.packet q).avoids_hole hu hv
  · exact Finset.disjoint_left.mp (S.run_avoids_physical q p hp he)
      ((S.packet q).footprint (Finset.mem_union_right _ hv)) hu

/-- Output retains only the original holes and the original outlet cells
of the individually restored runs. -/
theorem restore_originalPhysical {scale : ℕ} {base : Finset (Site 3)}
    {input output : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    (channels : Finset (Site 4))
    (hStage : PositiveArrayStage base input output (S.wrappedPhysical ∪ channels) start height)
    (hDisjoint : Disjoint S.wrappedPhysical channels) :
    PositiveArrayStage base input output (S.rawPhysical ∪ (channels ∪ S.runChannels)) start height ∧
      Disjoint S.rawPhysical (channels ∪ S.runChannels) := by
  classical
  let native := (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells)
  let run := physicalRunInventory I kind
  let reserves := run.biUnion (fun p => (S.packet p).reserve.finsetCells)
  let runs := run.biUnion (fun p => (B p.val).finsetCells)
  have hWrapped : S.wrappedPhysical = native ∪ reserves := S.wrappedPhysical_eq_native_union
  have hRaw : S.rawPhysical = native ∪ runs := S.rawPhysical_eq_native_union
  have hPort : S.runChannels = run.biUnion (fun p => (S.packet p).ports) := rfl
  have hSep : Disjoint native reserves := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
    have hn : q.val ≠ p := by
      intro he
      have hq := q.property.2
      rw [he, hr] at hq
      contradiction
    exact Finset.disjoint_left.mp (S.run_avoids_physical q p hp hn) hv hu
  have hKeep : Disjoint (native ∪ channels) reserves := by
    refine Finset.disjoint_union_left.mpr ⟨hSep, ?_⟩
    have hSub : reserves ⊆ S.wrappedPhysical := hWrapped.symm ▸ Finset.subset_union_right
    exact hDisjoint.symm.mono_right hSub
  have hStage' : PositiveArrayStage base input output ((native ∪ channels) ∪ reserves) start height := by
    rw [hWrapped] at hStage
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hStage
  have hOut := PositiveArrayStage.restoreScheduledRuns run S.assign S.band (fun p => B p.val)
    (fun p => (physicalRunAxis p).val) S.packet hStage' hKeep (fun _ _ _ _ hn => S.run_disjoint hn)
  refine ⟨?_, Finset.disjoint_union_right.mpr
    ⟨hDisjoint.mono_left S.raw_subset_wrapped, S.runChannels_disjoint_rawPhysical⟩⟩
  rw [hRaw, hPort]
  simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hOut

end ScheduledDirectionalMovie

end ContinuousRectangleTilings
