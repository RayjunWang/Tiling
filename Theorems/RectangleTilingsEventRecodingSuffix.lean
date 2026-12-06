import Theorems.RectangleTilingsActualDirectionalMovieChronology
import Theorems.RectangleTilingsPhysicalMovieEvents

/-! Periodic recoding tails inside actual padded event bands. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace EventInterval

/-- Carve inside the given band, without using or enlarging the gap
to the next band. The initial may have zero width; the recoding suffix
has the prescribed positive periodic width. -/
theorem carve_periodic_suffix (B : EventInterval) (M : ℕ+) (length : ℕ)
    (hLength : 0 < length) (hPeriod : (M : ℕ) ∣ length) (hFits : length ≤ B.width)
    (hPhase : B.upper ≡ B.lower [ZMOD (M : ℤ)]) :
    ∃ initial suffix : EventInterval,
      initial.lower = B.lower ∧ initial.upper = B.upper - (length : ℤ) ∧
      suffix.lower = initial.upper ∧ suffix.upper = B.upper ∧ suffix.width = length ∧
      initial.width = B.width - length ∧ (M : ℕ) ∣ initial.width ∧
      suffix.lower ≡ B.lower [ZMOD (M : ℤ)] ∧
      ∀ (movie : Fin 4) (base : Finset (Site 3)),
        Disjoint (extrudedRegion movie initial.lower initial.width base)
          (extrudedRegion movie suffix.lower suffix.width base) ∧
        extrudedRegion movie initial.lower initial.width base ∪
          extrudedRegion movie suffix.lower suffix.width base = extrudedRegion movie B.lower B.width base := by
  have hWidth := B.width_cast
  have hFit : (length : ℤ) ≤ B.upper - B.lower := by
    rw [← B.width_cast]
    exact Int.ofNat_le.mpr hFits
  let initial : EventInterval := ⟨B.lower, B.upper - (length : ℤ), by omega⟩
  let suffix : EventInterval := ⟨B.upper - (length : ℤ), B.upper, by omega⟩
  have hSuffix : suffix.width = length := by
    apply Int.ofNat_inj.mp
    rw [suffix.width_cast]
    dsimp only [suffix]
    omega
  have hInitial : initial.width = B.width - length := by
    apply Int.ofNat_inj.mp
    rw [initial.width_cast, Nat.cast_sub hFits, B.width_cast]
    dsimp only [initial]
    omega
  have hPeriodZ : (M : ℤ) ∣ (length : ℤ) := by exact_mod_cast hPeriod
  have hInitialPeriod : (M : ℕ) ∣ initial.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [initial.width_cast]
    change (M : ℤ) ∣ B.upper - (length : ℤ) - B.lower
    rw [show B.upper - (length : ℤ) - B.lower = (B.upper - B.lower) - (length : ℤ) by ring]
    exact dvd_sub (Int.modEq_iff_dvd.mp hPhase.symm) hPeriodZ
  have hCutPhase : suffix.lower ≡ B.lower [ZMOD (M : ℤ)] := by
    have hh := hPhase.sub (Int.modEq_zero_iff_dvd.mpr hPeriodZ)
    simpa only [sub_zero] using hh
  refine ⟨initial, suffix, rfl, rfl, rfl, rfl, hSuffix, hInitial, hInitialPeriod, hCutPhase, ?_⟩
  intro movie base
  have hJoin := extrudedRegion_append movie base B.lower initial.width suffix.width
  have hCut : B.lower + (initial.width : ℤ) = suffix.lower := by
    have hi := initial.width_cast
    dsimp only [initial, suffix] at hi ⊢
    omega
  have hTotal : initial.width + suffix.width = B.width := by omega
  simpa only [hCut, hTotal] using hJoin

theorem activity_before_recoding_suffix (B : EventInterval) (activityEnd : ℤ)
    (length padding : ℕ) (hLength : length ≤ padding)
    (hActivity : activityEnd + (padding : ℤ) ≤ B.upper) :
    activityEnd ≤ B.upper - (length : ℤ) := by
  have h := Int.ofNat_le.mpr hLength
  omega

end EventInterval

/-- The requested periodic length is fixed from a local recoding
minimum. Its use in an event still requires the explicit padding and
activity-completion inequality; those are not consequences of a gap
between neighboring event bands. -/
theorem exists_fixed_eventRecodingLength (M : ℕ+) (minimum : ℕ) :
    ∃ length : ℕ, minimum ≤ length ∧ 0 < length ∧ (M : ℕ) ∣ length ∧
      ∀ (B : EventInterval) (padding : ℕ) (activityEnd : ℤ), length ≤ padding →
        B.lower ≤ activityEnd → activityEnd + (padding : ℤ) ≤ B.upper →
        length ≤ B.width ∧ activityEnd ≤ B.upper - (length : ℤ) := by
  let length := (minimum + 1) * (M : ℕ)
  have hLower : minimum + 1 ≤ length := by
    simpa only [length, Nat.mul_one] using Nat.mul_le_mul_left (minimum + 1) M.pos
  refine ⟨length, by omega, Nat.mul_pos (by omega) M.pos, dvd_mul_left _ _, ?_⟩
  intro B padding activityEnd hLen hStart hEnd
  have hFinish := B.activity_before_recoding_suffix activityEnd length padding hLen hEnd
  have hWidth := B.width_cast
  exact ⟨by omega, hFinish⟩

namespace LiteralMovieChronology

theorem cell_suffix_phase {start finish : ℤ} {M : ℕ+}
    (C : LiteralMovieChronology start finish M) (k : ℕ) (hk : k < C.count)
    (length : ℕ) (hPeriod : (M : ℕ) ∣ length) (hFits : length ≤ (C.cell k).width) :
    let lo := (C.cell k).upper - (length : ℤ)
    start ≤ lo ∧ lo + (length : ℤ) ≤ finish ∧
      lo ≡ start [ZMOD (M : ℤ)] ∧
      (M : ℕ) ∣ (lo - (C.cell k).lower).toNat := by
  intro lo
  have hWidth := (C.cell k).width_cast
  have hFit := Int.ofNat_le.mpr hFits
  have hb := C.cell_bounds hk
  have hCut : (C.cell k).lower ≤ lo := by dsimp only [lo]; omega
  have hHi : lo + (length : ℤ) = (C.cell k).upper := by dsimp only [lo]; ring
  have hPeriodZ : (M : ℤ) ∣ (length : ℤ) := by exact_mod_cast hPeriod
  have hUpperPhase : (C.cell k).upper ≡ start [ZMOD (M : ℤ)] := by
    rw [C.cell_upper hk]
    exact C.phase (k + 1) (by omega)
  have hLoPhase : lo ≡ start [ZMOD (M : ℤ)] := by
    exact (by simpa only [sub_zero] using hUpperPhase.sub (Int.modEq_zero_iff_dvd.mpr hPeriodZ))
  refine ⟨hb.1.trans hCut, hHi ▸ hb.2, hLoPhase, ?_⟩
  apply Int.natCast_dvd_natCast.mp
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hCut)]
  apply Int.modEq_iff_dvd.mp
  have hLowerPhase : (C.cell k).lower ≡ start [ZMOD (M : ℤ)] := by
    rw [C.cell_lower hk]
    exact C.phase k hk.le
  exact hLowerPhase.trans hLoPhase.symm

end LiteralMovieChronology

/-- Extract the common padded-endpoint interface from the actual
physical schedule. Boundary-touching runs use the original reach
bounds; no padding beyond the cap cut is asserted. -/
theorem padded_endpoint_allocations_of_physical_schedule {ι β : Type*}
    (I : Finset ι) (isRun : ι → Bool) (time : ι → EventInterval)
    (bands : Finset β) (band : β → EventInterval)
    (outerStart outerFinish start finish : ℤ) (padding : ℕ)
    (hReach : ∀ p ∈ I, start + (padding : ℤ) ≤ (time p).upper ∧
      (time p).lower + (padding : ℤ) ≤ finish)
    (hRuns : ∀ p ∈ I, isRun p = true → ∃ C ∈ bands,
      (if (time p).lower = outerStart then (band C).lower = start
        else (band C).lower + (padding : ℤ) ≤ (time p).lower) ∧
      (if (time p).upper = outerFinish then (band C).upper = finish
        else (time p).upper + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, isRun p = false →
      ((time p).lower ≠ outerStart → ∃ C ∈ bands, (band C).lower ≤ (time p).lower ∧
        (time p).lower + (padding : ℤ) ≤ (band C).upper) ∧
      ((time p).upper ≠ outerFinish → ∃ C ∈ bands, (band C).lower ≤ (time p).upper ∧
        (time p).upper + (padding : ℤ) ≤ (band C).upper)) :
    ∀ p ∈ I,
      ((time p).lower ≠ outerStart → ∃ C ∈ bands, (band C).lower ≤ (time p).lower ∧
        (time p).lower + (padding : ℤ) ≤ (band C).upper) ∧
      ((time p).upper ≠ outerFinish → ∃ C ∈ bands, (band C).lower ≤ (time p).upper ∧
        (time p).upper + (padding : ℤ) ≤ (band C).upper) := by
  intro p hp
  have hPad := Int.natCast_nonneg padding
  have ho := (time p).ordered
  cases hr : isRun p
  · exact hEnds p hp hr
  · obtain ⟨C, hC, hLo, hHi⟩ := hRuns p hp hr
    have hR := hReach p hp
    constructor
    · intro hn
      refine ⟨C, hC, ?_, ?_⟩
      · rw [if_neg hn] at hLo
        omega
      · by_cases hu : (time p).upper = outerFinish
        · rw [if_pos hu] at hHi
          omega
        · rw [if_neg hu] at hHi
          omega
    · intro hn
      refine ⟨C, hC, ?_, ?_⟩
      · by_cases hl : (time p).lower = outerStart
        · rw [if_pos hl] at hLo
          omega
        · rw [if_neg hl] at hLo
          omega
      · rw [if_neg hn] at hHi
        exact hHi

/-- Any endpoint assigned to a padded, separated band is outside the
open recoding suffix of every band. This uses the band's own padding,
and makes no lower bound on the inter-band gap. -/
theorem padded_endpoint_suffix_dichotomy {β : Type*} (bands : Finset β) (band : β → EventInterval)
    (q : β) (hq : q ∈ bands) (length padding : ℕ) (hLength : length ≤ padding)
    (hFits : length ≤ (band q).width)
    (hApart : (bands : Set β).Pairwise fun p q => (band p).Separated (band q))
    (z : ℤ) (hAssigned : ∃ C ∈ bands, (band C).lower ≤ z ∧ z + (padding : ℤ) ≤ (band C).upper) :
    z ≤ (band q).upper - (length : ℤ) ∨ (band q).upper ≤ z := by
  obtain ⟨C, hC, hl, hu⟩ := hAssigned
  have hp := Int.ofNat_le.mpr hLength
  have hw := (band q).width_cast
  have hf := Int.ofNat_le.mpr hFits
  by_cases he : C = q
  · subst C
    exact Or.inl (by omega)
  · rcases hApart hC hq he with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Actual holes have constant literal footprints on the suffix.
The active set includes boundary-touching base runs when present;
they are retained rather than excluded as in a free collector. -/
theorem stationary_event_recoding_suffix {P : Finset (Box 4)} {ι β : Type*}
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (bands : Finset β) (band : β → EventInterval) (q : β) (hq : q ∈ bands)
    (length padding : ℕ) (hLength : 0 < length) (hPad : length ≤ padding)
    (hFits : length ≤ (band q).width)
    (hBand : A.lower movie ≤ (band q).lower ∧ (band q).upper ≤ A.upper movie)
    (hApart : (bands : Set β).Pairwise fun p q => (band p).Separated (band q))
    (hEndpoints : ∀ p ∈ I,
      ((hole p).lower movie ≠ A.lower movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).lower movie ∧ (hole p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
      ((hole p).upper movie ≠ A.upper movie → ∃ C ∈ bands,
        (band C).lower ≤ (hole p).upper movie ∧ (hole p).upper movie + (padding : ℤ) ≤ (band C).upper))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0) :
    let lo := (band q).upper - (length : ℤ)
    ∃ J : Finset ι, J ⊆ I ∧
      (∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
        (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J)) ∧
      extrudedRegion movie lo length ((projectedLatticeBox A movie).finsetCells \
        J.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) =
        (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) ∩
          extrudedRegion movie lo length (projectedLatticeBox A movie).finsetCells ∧
      finiteRegionCharge (deleteAxisPalette P movie) ((projectedLatticeBox A movie).finsetCells \
        J.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) = 0 := by
  intro lo
  have hWidth := (band q).width_cast
  have hFit := Int.ofNat_le.mpr hFits
  have hLo : A.lower movie ≤ lo := by dsimp only [lo]; omega
  have hHi : lo + (length : ℤ) = (band q).upper := by dsimp only [lo]; ring
  let J := I.filter fun p => (hole p).lower movie ≤ lo ∧ lo < (hole p).upper movie
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z) (hz' : z < lo + (length : ℤ)) :
      ((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J := by
    have hLower : (hole p).lower movie ≤ lo ∨ (band q).upper ≤ (hole p).lower movie := by
      by_cases he : (hole p).lower movie = A.lower movie
      · exact Or.inl (he.trans_le hLo)
      · exact padded_endpoint_suffix_dichotomy bands band q hq length padding hPad hFits hApart _
          ((hEndpoints p hp).1 he)
    have hUpper : (hole p).upper movie ≤ lo ∨ (band q).upper ≤ (hole p).upper movie := by
      by_cases he : (hole p).upper movie = A.upper movie
      · exact Or.inr (hBand.2.trans_eq he.symm)
      · exact padded_endpoint_suffix_dichotomy bands band q hq length padding hPad hFits hApart _
          ((hEndpoints p hp).2 he)
    simp only [J, Finset.mem_filter, hp, true_and]
    omega
  obtain ⟨hExact, _, hNeutral⟩ := stationaryMovieInterval_exact A I hole movie lo length J hJ hLength
    ⟨hLo, hHi ▸ hBand.2⟩ hFixed hZero
  exact ⟨J, hJ, hFixed, hExact, hNeutral⟩

theorem HalfOpenLatticeBox.stationary_movie_readback (W : HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ)
    (hLow : W.lower movie ≤ lo) (hHigh : lo + (length : ℤ) ≤ W.upper movie) :
    W.finsetCells.filter (fun u => lo ≤ u movie ∧ u movie < lo + (length : ℤ)) =
      extrudedRegion movie lo length (projectedLatticeBox W movie).finsetCells := by
  ext u
  constructor
  · intro hu
    obtain ⟨hw, hl, hh⟩ := Finset.mem_filter.mp hu
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hl, hh, ((projectedLatticeBox W movie).mem_finsetCells_iff _).mpr
      (fun j => (W.mem_finsetCells_iff u).mp hw (movie.succAbove j))⟩
  · intro hu
    obtain ⟨hl, hh, hf⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    refine Finset.mem_filter.mpr ⟨(W.mem_finsetCells_iff u).mpr ?_, hl, hh⟩
    intro j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact ⟨hLow.trans hl, hh.trans_le hHigh⟩
    · exact ((projectedLatticeBox W movie).mem_finsetCells_iff _).mp hf k

/-- The actual expanded run wrapper occupies its fixed projection on
the whole band suffix, including when its window extends to either
outer cap. Its footprint must remain reserved during recoding. -/
theorem ScheduledRunReserve.recoding_suffix_readback {A B W : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {bottom top expansion : ℕ} {band : EventInterval}
    (R : ScheduledRunReserve A B W movie normal bottom top expansion band)
    (length : ℕ) (hFits : length ≤ band.width)
    (hBand : A.lower movie ≤ band.lower ∧ band.upper ≤ A.upper movie) :
    W.finsetCells.filter (fun u => band.upper - (length : ℤ) ≤ u movie ∧ u movie < band.upper) =
      extrudedRegion movie (band.upper - (length : ℤ)) length
        (projectedLatticeBox W movie).finsetCells := by
  have hWidth := band.width_cast
  have hFit := Int.ofNat_le.mpr hFits
  have hLow : W.lower movie ≤ band.lower := by
    rw [R.movie_window.1, directionalRunWindowLower]
    split_ifs
    · exact hBand.1
    · exact le_rfl
  have hHigh : band.upper ≤ W.upper movie := by
    rw [R.movie_window.2, directionalRunWindowUpper]
    split_ifs
    · exact hBand.2
    · exact le_rfl
  have hLo : W.lower movie ≤ band.upper - (length : ℤ) := by omega
  have hHi : band.upper - (length : ℤ) + (length : ℤ) ≤ W.upper movie := by omega
  have he : band.upper - (length : ℤ) + (length : ℤ) = band.upper := by ring
  simpa only [he] using W.stationary_movie_readback movie (band.upper - (length : ℤ)) length hLo hHi

end ContinuousRectangleTilings
