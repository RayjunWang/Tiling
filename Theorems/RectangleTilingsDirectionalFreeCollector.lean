import Theorems.RectangleTilingsScheduledRunReserves

/-! Reserve the actual processor interval among the bounded physical events. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

/-- A sufficiently long middle admits a periodic collector band with
only stationary bounded footprints. Its projected balance follows
from the exact original charge, and the band is clear of run windows. -/
theorem exists_directionalCollectorInterval_with_rightSlack {P : Finset (Box 4)} {ι β : Type*}
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M : ℕ+) (minimum bound clearance : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval) (bottom top padding maxWidth length gap : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length) :
    let start := A.lower movie + (bottom : ℤ)
    let finish := A.upper movie - (top : ℤ)
    (∀ C ∈ bands, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧ (band C).width ≤ maxWidth) →
    (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = A.lower movie then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = A.upper movie then (band C).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper)) →
    (∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ A.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ A.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) →
    ((((bands.card + 1) * ((length + maxWidth + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ lo : ℤ, ∃ J : Finset ι,
      start ≤ lo ∧ lo + (length : ℤ) + (gap : ℤ) ≤ finish ∧
      lo ≡ start [ZMOD (M : ℤ)] ∧ lo + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      (∀ C ∈ bands, lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band C) ∨
        runBandUpper A movie top (band C) + (gap : ℤ) ≤ lo) ∧
      J ⊆ I ∧ (∀ p ∈ J, (kind p).isBaseRun = false) ∧
      (∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
        (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J)) ∧
      ((J : Set ι).Pairwise fun p q =>
        (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (clearance : ℤ)) ∧
      (let base := (projectedLatticeBox A movie).finsetCells
       let physical := J.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)
       let whole := A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)
       extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
       finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0) := by
  classical
  intro start finish hBands hRuns hEnds hWide
  obtain ⟨lo, hLo, hRightSlack, hPL, hPU, hClear⟩ := exists_freePeriodicMovieInterval_with_rightSlack M bands band
    start finish length maxWidth gap hPeriod (fun C hC => (hBands C hC).2.2) hWide
  have hHi : lo + (length : ℤ) ≤ finish := by omega
  have hPos : lo < lo + (length : ℤ) := by exact lt_add_of_pos_right _ (by exact_mod_cast hLength)
  have hLow : A.lower movie ≤ start := by dsimp only [start]; omega
  have hUp : finish ≤ A.upper movie := by dsimp only [finish]; omega
  have hExtend (C : β) (hC : C ∈ bands) :
      lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band C) ∨
      runBandUpper A movie top (band C) + (gap : ℤ) ≤ lo := by
    rcases hClear C hC with h | h
    · have hn : (band C).lower ≠ A.lower movie + (bottom : ℤ) := by
        change (band C).lower ≠ start
        omega
      exact Or.inl (by simpa only [runBandLower, if_neg hn] using h)
    · have hn : (band C).upper ≠ A.upper movie - (top : ℤ) := by
        change (band C).upper ≠ finish
        omega
      exact Or.inr (by simpa only [runBandUpper, if_neg hn] using h)
  let time (p : ι) : EventInterval :=
    if hp : p ∈ I then (hole p).movieInterval movie ((hGeom p hp).nested movie).2.1 else EventInterval.point 0
  have hTime (p : ι) (hp : p ∈ I) : (time p).lower = (hole p).lower movie ∧
      (time p).upper = (hole p).upper movie := by simp [time, hp, HalfOpenLatticeBox.movieInterval]
  let J := I.filter fun p => (kind p).isBaseRun = false ∧ (hole p).lower movie ≤ lo ∧ lo < (hole p).upper movie
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hKind (p : ι) (hp : p ∈ J) : (kind p).isBaseRun = false := (Finset.mem_filter.mp hp).2.1
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z) (hz' : z < lo + (length : ℤ)) :
      ((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J := by
    have h1 (q : ι) (hq : q ∈ I) (hRun : (kind q).isBaseRun = true) := hRuns q hq hRun
    have hr := active_iff_of_clearMovieInterval I (fun p => (kind p).isBaseRun) time bands band
      (A.lower movie) (A.upper movie) start finish lo (lo + (length : ℤ)) padding
      ⟨hLow, hLo, hPos, hHi, hUp⟩
      (fun C hC => (hClear C hC).elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (fun q hq hr => by simpa only [(hTime q hq).1, (hTime q hq).2] using h1 q hq hr)
      (fun q hq hr => by simpa only [(hTime q hq).1, (hTime q hq).2] using hEnds q hq hr) p hp z ⟨hz, hz'⟩
    simpa only [(hTime p hp).1, (hTime p hp).2, J, Finset.mem_filter, hp, true_and] using hr
  have hPair : (J : Set ι).Pairwise fun p q =>
      (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (clearance : ℤ) := by
    intro p hp q hq hn
    obtain ⟨j, hj⟩ := hSep (hJ hp) (hJ hq) hn
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have h₁ := (hFixed p (hJ hp) lo le_rfl hPos).mpr hp
      have h₂ := (hFixed q (hJ hq) lo le_rfl hPos).mpr hq
      have hg : (0 : ℤ) ≤ clearance := Int.natCast_nonneg _
      rcases hj with h | h <;> omega
    · exact ⟨j, hj⟩
  obtain ⟨hExact, _, hNeutral⟩ := stationaryMovieInterval_exact A I hole movie lo length J hJ hLength
    ⟨hLow.trans hLo, hHi.trans hUp⟩ hFixed hZero
  exact ⟨lo, J, hLo, hRightSlack, hPL, hPU, hExtend, hJ, hKind, hFixed, hPair, hExact, hNeutral⟩

theorem exists_directionalCollectorInterval {P : Finset (Box 4)} {ι β : Type*}
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M : ℕ+) (minimum bound clearance : ℕ) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval) (bottom top padding maxWidth length gap : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0)
    (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length) :
    let start := A.lower movie + (bottom : ℤ)
    let finish := A.upper movie - (top : ℤ)
    (∀ C ∈ bands, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧ (band C).width ≤ maxWidth) →
    (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ bands,
      (if (hole p).lower movie = A.lower movie then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (hole p).lower movie) ∧
      (if (hole p).upper movie = A.upper movie then (band C).upper = finish
        else (hole p).upper movie + (padding : ℤ) ≤ (band C).upper)) →
    (∀ p ∈ I, (kind p).isBaseRun = false →
      ((hole p).lower movie ≠ A.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ A.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie ≤ (band C).upper)) →
    ((((bands.card + 1) * ((length + maxWidth + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ lo : ℤ, ∃ J : Finset ι,
      start ≤ lo ∧ lo + (length : ℤ) ≤ finish ∧
      lo ≡ start [ZMOD (M : ℤ)] ∧ lo + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      (∀ C ∈ bands, lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band C) ∨
        runBandUpper A movie top (band C) + (gap : ℤ) ≤ lo) ∧
      J ⊆ I ∧ (∀ p ∈ J, (kind p).isBaseRun = false) ∧
      (∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
        (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J)) ∧
      ((J : Set ι).Pairwise fun p q =>
        (projectedLatticeBox (hole p) movie).SeparatedBy (projectedLatticeBox (hole q) movie) (clearance : ℤ)) ∧
      (let base := (projectedLatticeBox A movie).finsetCells
       let physical := J.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)
       let whole := A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)
       extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
       finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0) := by
  intro start finish hBands hRuns hEnds hWide
  obtain ⟨lo, J, hLo, hHi, hPL, hPU, hGap, hJ, hKind, hActive, hPair, hCharge⟩ :=
    exists_directionalCollectorInterval_with_rightSlack A I hole movie M minimum bound clearance kind
      bands band bottom top padding maxWidth length gap hGeom hSep hZero hLength hPeriod
      hBands hRuns hEnds hWide
  exact ⟨lo, J, hLo, by omega, hPL, hPU, hGap, hJ, hKind, hActive, hPair, hCharge⟩

end ContinuousRectangleTilings

