import Theorems.RectangleTilingsScheduledMovieRealization

/-! Mixed native holes and actual complete run wrappers retain the
original owner labels and form a disjoint family. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}
    (R : ScheduledMovieRealization S)

theorem physicalBox_eq_native (p : ι) (h : (kind p).isBaseRun = false) :
    R.physicalBox p = B p := by
  simp only [physicalBox, h, Bool.false_eq_true, and_false, dite_false]

theorem physicalBox_eq_outside (p : ι) (h : p ∉ I) : R.physicalBox p = B p := by
  simp only [physicalBox, h, false_and, dite_false]

theorem physicalBox_eq_run (r : PhysicalRunIndex I kind) :
    R.physicalBox r.val = (R.packet r).reserve := dif_pos r.property

theorem original_nested_physicalBox (p : ι) (hWidth : ∀ j, (B p).lower j ≤ (B p).upper j) :
    (B p).IsNestedIn (R.physicalBox p) := by
  unfold physicalBox
  split_ifs with h
  · exact (R.packet ⟨p, h⟩).geometry.contains_hole
  · intro j
    exact ⟨le_rfl, hWidth j, le_rfl⟩

theorem physicalBox_nested (hNest : ∀ p ∈ I, (B p).IsNestedIn A) (p : ι) (hp : p ∈ I) :
    (R.physicalBox p).IsNestedIn A := by
  unfold physicalBox
  split_ifs with h
  · exact (R.packet ⟨p, h⟩).geometry.in_ambient
  · exact hNest p hp

/-- Raw owner disjointness suffices: no assumption about a separately
supplied mixed family is needed. -/
theorem physicalBox_pairwise
    (hRaw : (I : Set ι).PairwiseDisjoint (fun p => (B p).finsetCells)) :
    (I : Set ι).PairwiseDisjoint (fun p => (R.physicalBox p).finsetCells) := by
  intro p hp q hq hpq
  change Disjoint (R.physicalBox p).finsetCells (R.physicalBox q).finsetCells
  cases hrp : (kind p).isBaseRun <;> cases hrq : (kind q).isBaseRun
  · rw [R.physicalBox_eq_native p hrp, R.physicalBox_eq_native q hrq]
    exact hRaw hp hq hpq
  · rw [R.physicalBox_eq_native p hrp, R.physicalBox_eq_run ⟨q, hq, hrq⟩]
    exact (R.run_avoids_physical ⟨q, hq, hrq⟩ p hp (Ne.symm hpq)).symm
  · rw [R.physicalBox_eq_run ⟨p, hp, hrp⟩, R.physicalBox_eq_native q hrq]
    exact R.run_avoids_physical ⟨p, hp, hrp⟩ q hq hpq
  · rw [R.physicalBox_eq_run ⟨p, hp, hrp⟩, R.physicalBox_eq_run ⟨q, hq, hrq⟩]
    exact R.run_disjoint (fun h => hpq (congrArg Subtype.val h))

theorem native_owner_ne_run (_R : ScheduledMovieRealization S) (p : ι) (hNative : (kind p).isBaseRun = false)
    (r : PhysicalRunIndex I kind) : p ≠ r.val := by
  intro he
  have h := r.property.2
  rw [← he, hNative] at h
  contradiction

theorem native_disjoint_runReserve (p : ι) (hp : p ∈ I)
    (hNative : (kind p).isBaseRun = false) (r : PhysicalRunIndex I kind) :
    Disjoint (B p).finsetCells (R.packet r).reserve.finsetCells :=
  (R.run_avoids_physical r p hp (Ne.symm (R.native_owner_ne_run p hNative r))).symm

theorem native_disjoint_runReserves :
    Disjoint
      ((I.filter fun p => (kind p).isBaseRun = false).biUnion fun p => (B p).finsetCells)
      ((physicalRunInventory I kind).biUnion fun r => (R.packet r).reserve.finsetCells) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨r, _, hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hp, hNative⟩ := Finset.mem_filter.mp hp
  exact Finset.disjoint_left.mp (R.native_disjoint_runReserve p hp hNative r) hx hy

end ContinuousRectangleTilings.ScheduledMovieRealization
