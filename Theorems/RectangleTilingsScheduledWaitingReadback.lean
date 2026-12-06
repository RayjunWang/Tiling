import Theorems.RectangleTilingsScheduledWaitingInventory
import Theorems.RectangleTilingsLiteralMovieChronology

/-! Continuing source lanes preserve their literal cells and charge in
an actual scheduled waiting gap. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem LiteralMovieChronology.distinct_cells_apart
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    {i j : ℕ} (hi : i < C.count) (hj : j < C.count) (hne : i ≠ j) :
    (C.cell i).upper ≤ (C.cell j).lower ∨ (C.cell j).upper ≤ (C.cell i).lower := by
  rw [C.cell_lower hi, C.cell_upper hi, C.cell_lower hj, C.cell_upper hj]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (C.cut_mono (Nat.succ_le_of_lt h) (Nat.le_of_lt hj))
  · exact Or.inr (C.cut_mono (Nat.succ_le_of_lt h) (Nat.le_of_lt hi))

/-- A chronology cell that is not an actual event cell is automatically
clear of every retained physical band. -/
theorem LiteralMovieChronology.non_event_cell_clear {β : Type}
    {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)
    (bands : Finset β) (band : β → EventInterval)
    (hEvents : ∀ b ∈ bands, ∃ j < C.count, C.cell j = band b)
    (k : ℕ) (hk : k < C.count) (hNot : ∀ b ∈ bands, C.cell k ≠ band b) :
    ∀ b ∈ bands, (band b).upper ≤ (C.cell k).lower ∨ (C.cell k).upper ≤ (band b).lower := by
  intro b hb
  obtain ⟨j, hj, he⟩ := hEvents b hb
  have hne : j ≠ k := by intro h; subst j; exact hNot b hb he
  simpa only [he] using C.distinct_cells_apart hj hk hne

/-- Continuing a straight source lane through a gap does not choose a
new carrier: its exact original cells, clipped to the gap, are read back. -/
theorem PeriodicMovieClip.waiting_interval_readback {ι : Type} {M : ℕ+} {movie : Fin 4}
    (I : Finset ι) (source : ι → PeriodicMovieClip M movie)
    (base : Finset (Site 3)) (lo : ℤ) (length : ℕ)
    (hInside : ∀ p ∈ I, (source p).footprint.finsetCells ⊆ base)
    (hContinues : ∀ p ∈ I, (source p).start ≤ lo ∧ lo + (length : ℤ) ≤ (source p).start + (source p).width) :
    extrudedRegion movie lo length (I.biUnion fun p => (source p).footprint.finsetCells) =
      (I.biUnion fun p => (source p).box.finsetCells) ∩ extrudedRegion movie lo length base := by
  have hBox (p : ι) : (source p).box.finsetCells =
      extrudedRegion movie (source p).start (source p).width (source p).footprint.finsetCells :=
    (extrudedRegion_box movie (source p).start (source p).width (source p).footprint).symm
  ext x
  simp only [mem_extrudedRegion, Finset.mem_biUnion, Finset.mem_inter, hBox]
  constructor
  · rintro ⟨hl, hu, p, hp, hx⟩
    exact ⟨⟨p, hp, (hContinues p hp).1.trans hl, hu.trans_le (hContinues p hp).2, hx⟩,
      hl, hu, hInside p hp hx⟩
  · rintro ⟨⟨p, hp, _, _, hx⟩, hl, hu, _⟩
    exact ⟨hl, hu, p, hp, hx⟩

/-- The whole original physical union and the continuing original lane
cells are retained literally. Projected neutrality follows from the
unchanged full physical slice and one periodic side per lane. -/
theorem ScheduledWaitingInventory.with_unchanged_source_lanes
    {P : Finset (Box 4)} {ι κ : Type} {ambient : HalfOpenLatticeBox 4}
    {I : Finset ι} {hole : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
    {minimum bound gap : ℕ} {kind : ι → DirectionalHoleKind movie} {lo : ℤ} {length : ℕ}
    (W : ScheduledWaitingInventory P ambient I hole movie minimum bound gap kind lo length)
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (J : Finset κ) (source : κ → PeriodicMovieClip M movie)
    (hInside : ∀ q ∈ J, (source q).footprint.finsetCells ⊆
      (projectedLatticeBox ambient movie).finsetCells \
        W.active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells))
    (hPair : (J : Set κ).PairwiseDisjoint fun q => (source q).footprint.finsetCells)
    (hContinues : ∀ q ∈ J, (source q).start ≤ lo ∧ lo + (length : ℤ) ≤ (source q).start + (source q).width) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := W.active.biUnion fun p => (projectedLatticeBox (hole p) movie).finsetCells
    let lanes := J.biUnion fun q => (source q).footprint.finsetCells
    let actual := (I.biUnion fun p => (hole p).finsetCells) ∪ J.biUnion fun q => (source q).box.finsetCells
    extrudedRegion movie lo length (physical ∪ lanes) = actual ∩ extrudedRegion movie lo length base ∧
      extrudedRegion movie lo length (base \ (physical ∪ lanes)) =
        (ambient.finsetCells \ actual) ∩ extrudedRegion movie lo length base ∧
      finiteRegionCharge (deleteAxisPalette P movie) (base \ (physical ∪ lanes)) = 0 := by
  intro base physical lanes actual
  have hSource := PeriodicMovieClip.waiting_interval_readback J source base lo length
    (fun q hq => (hInside q hq).trans Finset.sdiff_subset) hContinues
  have hUnion : extrudedRegion movie lo length (physical ∪ lanes) =
      extrudedRegion movie lo length physical ∪ extrudedRegion movie lo length lanes := by
    ext x
    simp only [mem_extrudedRegion, Finset.mem_union]
    tauto
  have hDifference : extrudedRegion movie lo length (base \ (physical ∪ lanes)) =
      extrudedRegion movie lo length (base \ physical) \ extrudedRegion movie lo length lanes := by
    ext x
    simp only [mem_extrudedRegion, Finset.mem_sdiff, Finset.mem_union]
    tauto
  refine ⟨?_, ?_, ?_⟩
  · rw [hUnion, W.reserve_readback, hSource]
    ext x
    simp only [actual, Finset.mem_inter, Finset.mem_union]
    tauto
  · rw [hDifference, W.residual_readback, hSource]
    ext x
    simp only [actual, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  · have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
        (R j : ℕ) ∣ (M : ℕ) := by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
      exact hM Q hQ (movie.succAbove j)
    have hZero (q : κ) (_ : q ∈ J) :
        finiteRegionCharge (deleteAxisPalette P movie) (source q).footprint.finsetCells = 0 :=
      (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
        (source q).footprint (source q).ordered (source q).normal (source q).periodic
    have hRemove := finiteRegionCharge_sdiff_neutral_reserves (base \ physical) J
      (fun q => (source q).footprint.finsetCells) hInside hPair hZero
    have hRegion : (base \ physical) \ lanes = base \ (physical ∪ lanes) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hRegion, W.projected_neutral] at hRemove
    exact hRemove

end ContinuousRectangleTilings
