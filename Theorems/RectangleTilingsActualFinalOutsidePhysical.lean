import Theorems.RectangleTilingsActualBackwardEventChronology

/-! A genuine gap between the last original event and the upper cap
contains precisely the original upper-wall stationary columns.  The
same literal inventory extends through the whole cap; oriented run
wrappers cannot occur in this gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace ScheduledDirectionalMovie
variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem finalOutsideWidth_dvd : (M : ℕ) ∣ S.finalOutsideWidth := by
  apply Int.natCast_dvd_natCast.mp
  rw [S.finalOutsideWidth_cast]
  have hAmbient : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] :=
    S.time.chronology.final ▸ S.time.chronology.phase S.time.chronology.count le_rfl
  exact Int.modEq_iff_dvd.mp (S.finalOutsideCut_phase.trans hAmbient.symm)

def finalPhysicalKeys
    (_S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) : Finset ι :=
  I.filter fun p => (kind p).isBaseRun = false ∧ (B p).upper movie = A.upper movie

def finalPhysicalBase : Finset (Site 3) :=
  S.finalPhysicalKeys.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells

end ScheduledDirectionalMovie

namespace ScheduledMovieRealization
variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem finalPhysical_reserve_exact
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hGap : S.finalOutsideCut < A.upper movie - (top : ℤ)) :
    extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) S.finalPhysicalBase =
      W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top)
        (projectedLatticeBox A movie).finsetCells := by
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  have hRun (p : PhysicalRunIndex I kind) : (W.packet p).reserve.upper movie ≤ S.finalOutsideCut := by
    have hc : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have hBand : (S.band (S.assign p)).upper ≤ S.finalOutsideCut :=
      (le_max_left _ _).trans (S.eventParkingSpan_le_finalOutsideCut _ hc)
    have hNe : (S.band (S.assign p)).upper ≠ A.upper movie - (top : ℤ) := by omega
    have h := (W.packet p).geometry.in_band.2
    rw [runBandUpper, if_neg hNe] at h
    exact h.trans hBand
  have hBandUpper (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
      (S.band c).upper ≤ S.finalOutsideCut :=
    (le_max_left _ _).trans (S.eventParkingSpan_le_finalOutsideCut _ hc)
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ)
      (hl : S.finalOutsideCut ≤ z) (hu : z < S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ)) :
      ((W.physicalBox p).lower movie ≤ z ∧ z < (W.physicalBox p).upper movie) ↔
        p ∈ S.finalPhysicalKeys := by
    rw [hEnd] at hu
    cases hr : (kind p).isBaseRun
    · have he : W.physicalBox p = B p := by simp [physicalBox, hr]
      rw [he]
      simp only [ScheduledDirectionalMovie.finalPhysicalKeys, Finset.mem_filter, hp, hr, true_and]
      constructor
      · intro hz
        by_contra hn
        obtain ⟨c, hc, _, _, hcHi⟩ := (S.regular_events p hp hr).2 hn
        have hcLast := hBandUpper c hc
        have hPad := Int.natCast_nonneg S.padding
        omega
      · intro hUpper
        refine ⟨?_, hUpper.symm ▸ hu⟩
        by_cases hLower : (B p).lower movie = A.lower movie
        · have hb := S.finalOutsideCut_bounds.1
          have hn := Int.natCast_nonneg bottom
          omega
        · obtain ⟨c, hc, _, _, hcHi⟩ := (S.regular_events p hp hr).1 hLower
          have hcLast := hBandUpper c hc
          have hPad := Int.natCast_nonneg S.padding
          omega
    · let p' : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : W.physicalBox p = (W.packet p').reserve := dif_pos ⟨hp, hr⟩
      rw [he]
      have h := hRun p'
      simp only [ScheduledDirectionalMovie.finalPhysicalKeys, Finset.mem_filter, hr,
        Bool.true_eq_false, false_and, and_false, iff_false]
      omega
  have h := stationaryMovieInterval_reserve_exact A I S.finalPhysicalKeys W.physicalBox movie
    S.finalOutsideCut (S.finalOutsideWidth + top) (Finset.filter_subset _ _)
    (W.physicalBox_nested hNest) hFixed
  have hBases : S.finalPhysicalKeys.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) =
      S.finalPhysicalBase := by
    apply Finset.biUnion_congr rfl
    intro p hp
    have hr := (Finset.mem_filter.mp hp).2.1
    simp [ScheduledMovieRealization.physicalBox, hr]
  rw [hBases] at h
  exact h

end ScheduledMovieRealization
end ContinuousRectangleTilings
