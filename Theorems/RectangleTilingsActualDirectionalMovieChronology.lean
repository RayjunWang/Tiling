import Theorems.RectangleTilingsLiteralMovieParameters

/-! A bounded literal chronology selected from the original physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure ActualDirectionalMovieChronology {ι β : Type*} (P : Finset (Box 4))
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval) (bottom top length gap countBound : ℕ) where
  lo : ℤ
  active : Finset ι
  chronology : LiteralMovieChronology (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M
  count_le : chronology.count ≤ 6 * countBound + 3
  collector : Fin chronology.count
  collector_lower : (chronology.cell collector).lower = lo
  collector_upper : (chronology.cell collector).upper = lo + (length : ℤ)
  event_cells : ∀ p ∈ bands, ∃ k < chronology.count, chronology.cell k = band p
  within : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (length : ℤ) ≤ A.upper movie - (top : ℤ)
  collector_right_margin : lo + (length : ℤ) + (gap : ℤ) ≤ A.upper movie - (top : ℤ)
  lower_phase : lo ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)]
  upper_phase : lo + (length : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)]
  run_clear : ∀ p ∈ bands,
    lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band p) ∨
      runBandUpper A movie top (band p) + (gap : ℤ) ≤ lo
  active_subset : active ⊆ I
  active_nonrun : ∀ p ∈ active, (kind p).isBaseRun = false
  active_exact : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
    (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ active)
  physical_readback :
    extrudedRegion movie lo length ((projectedLatticeBox A movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) =
      (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) ∩
        extrudedRegion movie lo length (projectedLatticeBox A movie).finsetCells
  projected_neutral :
    finiteRegionCharge (deleteAxisPalette P movie) ((projectedLatticeBox A movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) = 0

/-- The count and time budget are fixed from the physical event count,
collector length and band-width catalogue before using the spatial
clearance. The free interval and its full chronology are then selected
from the original admissible physical holes. -/
theorem exists_actualDirectionalMovieChronology {P : Finset (Box 4)} {ι β : Type*}
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M : ℕ+) (minimum bound clearance : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval)
    (bottom top padding maxWidth length gap countBound : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length) (hGap : 0 < gap)
    (hCount : bands.card ≤ 3 * countBound)
    (hWide : ((bottom + top + collectorMiddleBudget countBound length maxWidth gap M : ℕ) : ℤ) ≤
      A.upper movie - A.lower movie)
    (hFinish : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)])
    (hBands : ∀ p ∈ bands,
      A.lower movie + (bottom : ℤ) ≤ (band p).lower ∧ (band p).lower < (band p).upper ∧
        (band p).upper ≤ A.upper movie - (top : ℤ) ∧ (band p).width ≤ maxWidth)
    (hPhase : ∀ p ∈ bands,
      (band p).lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
        (band p).upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)])
    (hApart : (bands : Set β).Pairwise fun p q => (band p).Separated (band q))
    (hRuns : ∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = A.lower movie then (band C).lower = A.lower movie + (bottom : ℤ)
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = A.upper movie then (band C).upper = A.upper movie - (top : ℤ)
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ A.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ A.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) :
    Nonempty (ActualDirectionalMovieChronology P A I hole movie M kind bands band bottom top length gap countBound) := by
  have hMovieWide := collectorMiddleBudget_of_ambient_width bands countBound length maxWidth gap M bottom top
    (A.lower movie) (A.upper movie) hCount hWide
  obtain ⟨lo, J, hLo, hRightSlack, hPL, hPU, hClear, hJ, hKind, hFixed, _, hExact, hNeutral⟩ :=
    exists_directionalCollectorInterval_with_rightSlack A I hole movie M minimum bound clearance kind bands band
      bottom top padding maxWidth length gap hGeom hSep hZero hLength hPeriod
      (fun p hp => ⟨(hBands p hp).1, (hBands p hp).2.2.1, (hBands p hp).2.2.2⟩)
      hRuns hEnds hMovieWide
  have hHi : lo + (length : ℤ) ≤ A.upper movie - (top : ℤ) := by omega
  let collector : EventInterval := ⟨lo, lo + (length : ℤ), le_add_of_nonneg_right (Int.natCast_nonneg _)⟩
  have hRawClear (p : β) (hp : p ∈ bands) : collector.Separated (band p) := by
    have hL : runBandLower A movie bottom (band p) ≤ (band p).lower := by
      unfold runBandLower
      split_ifs <;> have h := (hBands p hp).1 <;> omega
    have hU : (band p).upper ≤ runBandUpper A movie top (band p) := by
      unfold runBandUpper
      split_ifs <;> have h := (hBands p hp).2.2.1 <;> omega
    change lo + (length : ℤ) < (band p).lower ∨ (band p).upper < lo
    rcases hClear p hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hSpan : A.lower movie + (bottom : ℤ) ≤ A.upper movie - (top : ℤ) :=
    hLo.trans ((le_add_of_nonneg_right (Int.natCast_nonneg _)).trans hHi)
  have hCollectorPositive : lo < lo + (length : ℤ) :=
    lt_add_of_pos_right _ (by exact_mod_cast hLength)
  obtain ⟨C, hN, hEvents, k, hk, hCollector⟩ := exists_literalMovieChronology_with_collector bands band collector
    (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M hSpan hFinish
    (fun p hp => ⟨(hBands p hp).1, (hBands p hp).2.1, (hBands p hp).2.2.1⟩)
    hPhase hApart ⟨hLo, hCollectorPositive, hHi⟩ ⟨hPL, hPU⟩ hRawClear
  exact ⟨{
    lo := lo
    active := J
    chronology := C
    count_le := literalMovie_count_of_physical_schedule C bands.card countBound hCount hN
    collector := ⟨k, hk⟩
    collector_lower := congrArg EventInterval.lower hCollector
    collector_upper := congrArg EventInterval.upper hCollector
    event_cells := hEvents
    within := ⟨hLo, hHi⟩
    collector_right_margin := hRightSlack
    lower_phase := hPL
    upper_phase := hPU
    run_clear := hClear
    active_subset := hJ
    active_nonrun := hKind
    active_exact := hFixed
    physical_readback := hExact
    projected_neutral := hNeutral }⟩

end ContinuousRectangleTilings
