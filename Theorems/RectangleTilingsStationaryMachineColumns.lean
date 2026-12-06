import Theorems.RectangleTilingsRealizedMovieShellCharge
import Theorems.RectangleTilingsDirectionalStationarySlab

/-! Read the literal stationary columns of every subwindow of the machine. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

private theorem mem_box_of_slice (Q : HalfOpenLatticeBox 4) (movie : Fin 4) (v : Site 4) :
    v ∈ Q.finsetCells ↔
      (Q.lower movie ≤ v movie ∧ v movie < Q.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox Q movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

theorem stationary_machine_columns (W : ScheduledMovieRealization S) (hLen : 0 < length)
    (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.time.active.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 ∧
    ∀ t : ℤ, ∀ H : ℕ, S.time.lo ≤ t → t + (H : ℤ) ≤ S.time.lo + (length : ℤ) →
      W.wrappedPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
  intro base physical
  have hBounds := S.time.within
  obtain ⟨_, _, hNeutral⟩ := stationaryMovieInterval_exact A I B movie S.time.lo length S.time.active
    S.time.active_subset hLen ⟨by omega, by omega⟩ S.time.active_exact hZero
  refine ⟨hNeutral, ?_⟩
  intro t H ht hH
  ext u
  have hEq : W.rawPhysical ∩ extrudedRegion movie t H base = extrudedRegion movie t H physical := by
    ext v
    simp only [rawPhysical, physical, Finset.mem_biUnion, Finset.mem_inter, mem_extrudedRegion]
    constructor
    · rintro ⟨⟨p, hp, hbox⟩, hl, hu, _⟩
      obtain ⟨hv, hq⟩ := (mem_box_of_slice (B p) movie v).mp hbox
      exact ⟨hl, hu, p, (S.time.active_exact p hp _ (ht.trans hl) (hu.trans_le hH)).mp hv, hq⟩
    · rintro ⟨hl, hu, p, hp, hq⟩
      have hi := S.time.active_subset hp
      have hb : movie.removeNth v ∈ base :=
        (show (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) from
          fun j => hRaw p hi (movie.succAbove j)).finsetCells_subset hq
      exact ⟨⟨p, hi, (mem_box_of_slice (B p) movie v).mpr
        ⟨(S.time.active_exact p hi _ (ht.trans hl) (hu.trans_le hH)).mpr hp, hq⟩⟩, hl, hu, hb⟩
  rw [← hEq, Finset.mem_inter, Finset.mem_inter]
  refine ⟨?_, fun ⟨hR, hS⟩ => ⟨W.raw_subset_wrapped hR, hS⟩⟩
  rintro ⟨hW, hS⟩
  refine ⟨?_, hS⟩
  by_contra hR
  have hOut := W.reserveDifference_subset_outside (Finset.mem_sdiff.mpr ⟨hW, hR⟩)
  obtain ⟨hl, hu, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hS
  rcases Finset.mem_union.mp hOut with h | h
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).2.1
    have he := S.leftHeight_end
    omega
  · have hp := ((mem_extrudedRegion _ _ _ _ u).mp h).1
    change S.time.lo + (length : ℤ) ≤ u movie at hp
    omega

/-- The original active machine inventory inherits the late transverse
wall and pair clearance, even though the latter was given in four axes. -/
theorem stationary_machine_geometry {g0 B0 G : ℕ}
    (hLen : 0 < length)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) :
    let K := S.time.active
    let base := projectedLatticeBox A movie
    let boxes := fun p => projectedLatticeBox (B p) movie
    (∀ p ∈ K, (boxes p).IsNestedIn base) ∧
    (∀ p ∈ K, ∀ j, (g0 : ℤ) ≤ (boxes p).upper j - (boxes p).lower j ∧
      (boxes p).upper j - (boxes p).lower j ≤ (B0 : ℤ)) ∧
    (∀ p ∈ K, ∀ j, ((boxes p).lower j = base.lower j ∨ (G : ℤ) ≤ (boxes p).lower j - base.lower j) ∧
      ((boxes p).upper j = base.upper j ∨ (G : ℤ) ≤ base.upper j - (boxes p).upper j)) ∧
    ((K : Set ι).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) (G : ℤ)) := by
  intro K base boxes
  have hActive (p : ι) (hp : p ∈ K) :
      (B p).lower movie ≤ S.time.lo ∧ S.time.lo < (B p).upper movie :=
    (S.time.active_exact p (S.time.active_subset hp) S.time.lo le_rfl
      (lt_add_of_pos_right _ (Int.ofNat_lt.mpr hLen))).mpr hp
  refine ⟨fun p hp j => (hGeom p (S.time.active_subset hp)).nested (movie.succAbove j), ?_, ?_, ?_⟩
  · intro p hp j
    let h := hGeom p (S.time.active_subset hp)
    exact ⟨h.minimum_width (movie.succAbove j), h.projected_width_bound (S.time.active_nonrun p hp) j⟩
  · intro p hp j
    have h := (hGeom p (S.time.active_subset hp)).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (S.time.active_nonrun p hp) g0 G j] at h
    exact h
  · intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep (S.time.active_subset hp) (S.time.active_subset hq) hn
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hP := hActive p hp
      have hQ := hActive q hq
      have hG : 0 ≤ (G : ℤ) := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩

end ContinuousRectangleTilings.ScheduledMovieRealization
