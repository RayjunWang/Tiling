import Theorems.RectangleTilingsPhysicalMovieEvents
import Theorems.RectangleTilingsDirectionalStationarySlab
import Theorems.RectangleTilingsRawParkedWaitingStage

/-! Exact bounded stationary inventory in any genuine gap of the
physical event schedule. Original physical labels are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

private theorem waiting_mem_box_slice (B : HalfOpenLatticeBox 4) (movie : Fin 4) (x : Site 4) :
    x ∈ B.finsetCells ↔ (B.lower movie ≤ x movie ∧ x movie < B.upper movie) ∧
      movie.removeNth x ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hm, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact hm
    · exact ht k

/-- Exact clipping of the full original physical union, including the
inactive source labels, to a stationary interval. -/
theorem stationaryMovieInterval_reserve_exact {ι : Type}
    (ambient : HalfOpenLatticeBox 4) (I J : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ)
    (hJ : J ⊆ I) (hNest : ∀ p ∈ I, (hole p).IsNestedIn ambient)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J)) :
    extrudedRegion movie lo length
      (J.biUnion fun p => (projectedLatticeBox (hole p) movie).finsetCells) =
      (I.biUnion fun p => (hole p).finsetCells) ∩
        extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells := by
  ext x
  simp only [mem_extrudedRegion, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨hl, hu, p, hp, hx⟩
    have hTime := (hFixed p (hJ hp) (x movie) hl hu).mpr hp
    have hBase : movie.removeNth x ∈ (projectedLatticeBox ambient movie).finsetCells := by
      apply ((projectedLatticeBox ambient movie).mem_finsetCells_iff _).mpr
      intro j
      have hn := hNest p (hJ hp) (movie.succAbove j)
      have hh := ((projectedLatticeBox (hole p) movie).mem_finsetCells_iff _).mp hx j
      exact ⟨hn.1.trans hh.1, hh.2.trans_le hn.2.2⟩
    exact ⟨⟨p, hJ hp, (waiting_mem_box_slice (hole p) movie x).mpr ⟨hTime, hx⟩⟩, hl, hu, hBase⟩
  · rintro ⟨⟨p, hp, hx⟩, hl, hu, _⟩
    obtain ⟨hTime, hx⟩ := (waiting_mem_box_slice (hole p) movie x).mp hx
    exact ⟨hl, hu, p, (hFixed p hp (x movie) hl hu).mp hTime, hx⟩

structure ScheduledWaitingInventory {ι : Type} (P : Finset (Box 4))
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (minimum bound gap : ℕ) (kind : ι → DirectionalHoleKind movie)
    (lo : ℤ) (length : ℕ) where
  active : Finset ι
  subset : active ⊆ I
  count_le : active.card ≤ I.card
  nonrun : ∀ p ∈ active, (kind p).isBaseRun = false
  active_iff : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
    (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ active)
  nested : ∀ p ∈ active, (projectedLatticeBox (hole p) movie).IsNestedIn (projectedLatticeBox ambient movie)
  width : ∀ p ∈ active, ∀ j, (minimum : ℤ) ≤
    (projectedLatticeBox (hole p) movie).upper j - (projectedLatticeBox (hole p) movie).lower j ∧
    (projectedLatticeBox (hole p) movie).upper j - (projectedLatticeBox (hole p) movie).lower j ≤ (bound : ℤ)
  lower : ∀ p ∈ active, ∀ j,
    (projectedLatticeBox (hole p) movie).lower j = (projectedLatticeBox ambient movie).lower j ∨
      (gap : ℤ) ≤ (projectedLatticeBox (hole p) movie).lower j - (projectedLatticeBox ambient movie).lower j
  upper : ∀ p ∈ active, ∀ j,
    (projectedLatticeBox (hole p) movie).upper j = (projectedLatticeBox ambient movie).upper j ∨
      (gap : ℤ) ≤ (projectedLatticeBox ambient movie).upper j - (projectedLatticeBox (hole p) movie).upper j
  separated : (active : Set ι).Pairwise fun p q =>
    (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (gap : ℤ)
  reserve_readback : extrudedRegion movie lo length
    (active.biUnion fun p => (projectedLatticeBox (hole p) movie).finsetCells) =
    (I.biUnion fun p => (hole p).finsetCells) ∩
      extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells
  residual_readback : extrudedRegion movie lo length
    ((projectedLatticeBox ambient movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) =
    (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) ∩
      extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells
  projected_neutral : finiteRegionCharge (deleteAxisPalette P movie)
    ((projectedLatticeBox ambient movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) = 0

/-- Any positive event-free gap has a canonical actual bounded inventory.
The proof derives the projected width, late boundary gaps, separation,
literal full physical reserve, and zero slice charge from the original
admissible source family and its physical event assignments. -/
theorem exists_scheduledWaitingInventory {P : Finset (Box 4)} {ι β : Type}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M minimum bound gap : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval)
    (start finish lo : ℤ) (length padding : ℕ)
    (hLength : 0 < length)
    (hSpan : ambient.lower movie ≤ start ∧ start ≤ lo ∧ lo + (length : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie)
    (hClear : ∀ C ∈ bands, (band C).upper ≤ lo ∨ lo + (length : ℤ) ≤ (band C).lower)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (hole p) movie M minimum bound gap (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (gap : ℤ))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hRuns : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = ambient.lower movie then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = ambient.upper movie then (band C).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ ambient.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ ambient.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) :
    Nonempty (ScheduledWaitingInventory P ambient I hole movie minimum bound gap kind lo length) := by
  classical
  let active := I.filter fun p => (kind p).isBaseRun = false ∧
    (hole p).lower movie ≤ lo ∧ lo < (hole p).upper movie
  have hSubset : active ⊆ I := Finset.filter_subset _ _
  have hKind (p : ι) (hp : p ∈ active) : (kind p).isBaseRun = false :=
    (Finset.mem_filter.mp hp).2.1
  let time (p : ι) := if hp : p ∈ I then (hole p).movieInterval movie ((hGeom p hp).nested movie).2.1
    else EventInterval.point 0
  have hTime (p : ι) (hp : p ∈ I) :
      (time p).lower = (hole p).lower movie ∧ (time p).upper = (hole p).upper movie := by
    simp [time, hp, HalfOpenLatticeBox.movieInterval]
  have hPositive : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (Int.natCast_pos.mpr hLength)
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z) (hz' : z < lo + (length : ℤ)) :
      ((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ active := by
    have h := active_iff_of_clearMovieInterval I (fun p => (kind p).isBaseRun) time bands band
      (ambient.lower movie) (ambient.upper movie) start finish lo (lo + (length : ℤ)) padding
      ⟨hSpan.1, hSpan.2.1, hPositive, hSpan.2.2.1, hSpan.2.2.2⟩ hClear
      (fun p hp hr => by simpa only [(hTime p hp).1, (hTime p hp).2] using hRuns p hp hr)
      (fun p hp hr => by simpa only [(hTime p hp).1, (hTime p hp).2] using hEnds p hp hr)
      p hp z ⟨hz, hz'⟩
    simpa only [(hTime p hp).1, (hTime p hp).2, active, Finset.mem_filter, hp, true_and] using h
  obtain ⟨hResidual, _, hNeutral⟩ := stationaryMovieInterval_exact ambient I hole movie lo length active
    hSubset hLength ⟨hSpan.1.trans hSpan.2.1, hSpan.2.2.1.trans hSpan.2.2.2⟩ hFixed hZero
  refine ⟨{
    active := active
    subset := hSubset
    count_le := Finset.card_le_card hSubset
    nonrun := hKind
    active_iff := hFixed
    nested := fun p hp j => (hGeom p (hSubset hp)).nested (movie.succAbove j)
    width := fun p hp j => ⟨(hGeom p (hSubset hp)).minimum_width (movie.succAbove j),
      (hGeom p (hSubset hp)).projected_width_bound (hKind p hp) j⟩
    lower := ?_
    upper := ?_
    separated := ?_
    reserve_readback := stationaryMovieInterval_reserve_exact ambient I active hole movie lo length hSubset
      (fun p hp => (hGeom p hp).nested) hFixed
    residual_readback := hResidual
    projected_neutral := hNeutral }⟩
  · intro p hp j
    have h := ((hGeom p (hSubset hp)).boundary_gaps (movie.succAbove j)).1
    rw [(kind p).base_gap_of_not_run (hKind p hp) minimum gap j] at h
    exact h
  · intro p hp j
    have h := ((hGeom p (hSubset hp)).boundary_gaps (movie.succAbove j)).2
    rw [(kind p).base_gap_of_not_run (hKind p hp) minimum gap j] at h
    exact h
  · intro p hp q hq hpq
    obtain ⟨j, hj⟩ := hSep (hSubset hp) (hSubset hq) hpq
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have ht₁ := (hFixed p (hSubset hp) lo le_rfl hPositive).mpr hp
      have ht₂ := (hFixed q (hSubset hq) lo le_rfl hPositive).mpr hq
      have hg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩

end ContinuousRectangleTilings
