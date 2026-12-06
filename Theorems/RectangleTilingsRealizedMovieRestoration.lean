import Theorems.RectangleTilingsScheduledMovieRealization

/-! Exact wrapped/raw readback and whole-run restoration for the actual
realization, including arbitrarily oriented interior packets. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical
open ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)

theorem raw_subset_wrapped : R.rawPhysical ⊆ R.wrappedPhysical := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
  cases hr : (kind p).isBaseRun
  · simpa [physicalBox, hr] using hx
  · have he : R.physicalBox p = (R.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
    rw [he]
    exact (R.packet ⟨p, hp, hr⟩).geometry.contains_hole.finsetCells_subset hx

theorem wrappedPhysical_eq_native_union :
    R.wrappedPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (R.packet p).reserve.finsetCells) := by
  ext x
  simp only [wrappedPhysical, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, hx⟩
    cases hr : (kind p).isBaseRun
    · exact Or.inl ⟨p, ⟨hp, hr⟩, by simpa [physicalBox, hr] using hx⟩
    · have he : R.physicalBox p = (R.packet ⟨p, hp, hr⟩).reserve := dif_pos ⟨hp, hr⟩
      exact Or.inr ⟨⟨p, hp, hr⟩, mem_physicalRunInventory _, he ▸ hx⟩
  · rintro (⟨p, ⟨hp, hr⟩, hx⟩ | ⟨p, _, hx⟩)
    · exact ⟨p, hp, by simpa [physicalBox, hr] using hx⟩
    · have he : R.physicalBox p.val = (R.packet p).reserve := dif_pos p.property
      exact ⟨p.val, p.property.1, he.symm ▸ hx⟩

theorem rawPhysical_eq_native_union :
    R.rawPhysical =
      (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells) ∪
      (physicalRunInventory I kind).biUnion (fun p => (B p.val).finsetCells) :=
  S.rawPhysical_eq_native_union

theorem runChannels_disjoint_rawPhysical : Disjoint R.rawPhysical R.runChannels := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hy
  by_cases he : r.val = p
  · subst p
    exact Finset.disjoint_left.mp (R.packet r).avoids_hole hx hy
  · exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp he)
      ((R.packet r).footprint (Finset.mem_union_right _ hy)) hx

/-- Restore complete actual wrappers after chronological assembly.
No cap-cut restriction of a positive wrapper tiling is used. -/
theorem restore_originalPhysical {scale : ℕ} {base : Finset (Site 3)}
    {input output : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ}
    (channels : Finset (Site 4))
    (hStage : PositiveArrayStage base input output (R.wrappedPhysical ∪ channels) start height)
    (hDisjoint : Disjoint R.wrappedPhysical channels) :
    PositiveArrayStage base input output (R.rawPhysical ∪ (channels ∪ R.runChannels)) start height ∧
      Disjoint R.rawPhysical (channels ∪ R.runChannels) := by
  let native := (I.filter fun p => (kind p).isBaseRun = false).biUnion (fun p => (B p).finsetCells)
  let run := physicalRunInventory I kind
  let reserves := run.biUnion fun p => (R.packet p).reserve.finsetCells
  let rawRuns := run.biUnion fun p => (B p.val).finsetCells
  have hWrapped : R.wrappedPhysical = native ∪ reserves := R.wrappedPhysical_eq_native_union
  have hRaw : R.rawPhysical = native ∪ rawRuns := R.rawPhysical_eq_native_union
  have hPort : R.runChannels = run.biUnion (fun p => (R.packet p).ports) := rfl
  have hSep : Disjoint native reserves := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
    have hne : r.val ≠ p := by
      intro he
      have hh := r.property.2
      rw [he, hr] at hh
      contradiction
    exact Finset.disjoint_left.mp (R.run_avoids_physical r p hp hne) hy hx
  have hKeep : Disjoint (native ∪ channels) reserves := by
    apply Finset.disjoint_union_left.mpr
    refine ⟨hSep, ?_⟩
    have hSub : reserves ⊆ R.wrappedPhysical := hWrapped.symm ▸ Finset.subset_union_right
    exact hDisjoint.symm.mono_right hSub
  have hStage' : PositiveArrayStage base input output ((native ∪ channels) ∪ reserves) start height := by
    rw [hWrapped] at hStage
    simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hStage
  have hOut := hStage'.refineReserve_family run (fun p => (R.packet p).reserve.finsetCells)
    (fun p => (B p.val).finsetCells) (fun p => (R.packet p).ports) hKeep
    (fun _ _ _ _ hn => R.run_disjoint hn) (fun p _ => (R.packet p).footprint) (fun p _ => (R.packet p).positive)
  refine ⟨?_, Finset.disjoint_union_right.mpr
    ⟨hDisjoint.mono_left R.raw_subset_wrapped, R.runChannels_disjoint_rawPhysical⟩⟩
  rw [hRaw, hPort]
  simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hOut

end ContinuousRectangleTilings.ScheduledMovieRealization
