import Theorems.RectangleTilingsRealizedOutsideWaitingReadback
import Theorems.RectangleTilingsRealizedPhysicalGeometry

/-! The actual first outside cut is the first original core or the
literal collector.  A positive gap before it has no complete run
wrappers, including in the lower cap, and has one exact stationary
physical inventory all the way from the ambient lower face.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

def initialOutsideCut : ℤ :=
  (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)).min' (by simp)

theorem initialOutsideCut_le_collector : S.initialOutsideCut ≤ S.time.lo :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem initialOutsideCut_le_band (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
    S.initialOutsideCut ≤ (S.band c).lower :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

theorem initialOutsideCut_bounds :
    A.lower movie + (bottom : ℤ) ≤ S.initialOutsideCut ∧ S.initialOutsideCut ≤ A.upper movie - (top : ℤ) := by
  constructor
  · apply Finset.le_min'
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact S.time.within.1
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      exact (S.band_bounds c hc).1
  · exact S.initialOutsideCut_le_collector.trans (by have h := S.time.within.2; omega)

theorem initialOutsideCut_phase : S.initialOutsideCut ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hm := Finset.min'_mem (insert S.time.lo (S.clusters.image fun c => (S.band c).lower)) (by simp)
  change S.initialOutsideCut ∈ insert S.time.lo (S.clusters.image fun c => (S.band c).lower) at hm
  rcases Finset.mem_insert.mp hm with h | hm
  · rw [h]
    exact S.time.lower_phase
  · obtain ⟨c, hc, h⟩ := Finset.mem_image.mp hm
    rw [← h]
    exact (S.event_phases c hc).1

def initialOutsideWidth : ℕ := (S.initialOutsideCut - (A.lower movie + (bottom : ℤ))).toNat

theorem initialOutsideWidth_cast : (S.initialOutsideWidth : ℤ) =
    S.initialOutsideCut - (A.lower movie + (bottom : ℤ)) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr S.initialOutsideCut_bounds.1)

theorem initialOutsideWidth_dvd : (M : ℕ) ∣ S.initialOutsideWidth := by
  apply Int.natCast_dvd_natCast.mp
  rw [S.initialOutsideWidth_cast]
  exact Int.modEq_iff_dvd.mp S.initialOutsideCut_phase.symm

theorem initialOutsideCut_of_no_events (h : S.clusters = ∅) : S.initialOutsideCut = S.time.lo := by
  simp [initialOutsideCut, h]

def initialPhysicalKeys
    (_S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K) : Finset ι :=
  I.filter fun p => (kind p).isBaseRun = false ∧ (B p).lower movie = A.lower movie

def initialPhysicalBase : Finset (Site 3) :=
  S.initialPhysicalKeys.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells

end ScheduledDirectionalMovie

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem initialPhysical_reserve_exact
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hGap : A.lower movie + (bottom : ℤ) < S.initialOutsideCut) :
    extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth) S.initialPhysicalBase =
      W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) (bottom + S.initialOutsideWidth)
        (projectedLatticeBox A movie).finsetCells := by
  have hEnd : A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ) = S.initialOutsideCut := by
    rw [Nat.cast_add, S.initialOutsideWidth_cast]
    ring
  have hRun (p : PhysicalRunIndex I kind) : S.initialOutsideCut ≤ (W.packet p).reserve.lower movie := by
    have hc : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have hBand := S.initialOutsideCut_le_band (S.assign p) hc
    have hNe : (S.band (S.assign p)).lower ≠ A.lower movie + (bottom : ℤ) := by omega
    have h := (W.packet p).geometry.in_band.1
    rw [runBandLower, if_neg hNe] at h
    exact hBand.trans h
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ)
      (hl : A.lower movie ≤ z) (hu : z < A.lower movie + ((bottom + S.initialOutsideWidth : ℕ) : ℤ)) :
      ((W.physicalBox p).lower movie ≤ z ∧ z < (W.physicalBox p).upper movie) ↔
        p ∈ S.initialPhysicalKeys := by
    rw [hEnd] at hu
    cases hr : (kind p).isBaseRun
    · have he : W.physicalBox p = B p := by simp [physicalBox, hr]
      rw [he]
      simp only [ScheduledDirectionalMovie.initialPhysicalKeys, Finset.mem_filter, hp, hr, true_and]
      constructor
      · intro hz
        by_contra hn
        obtain ⟨c, hc, _, hcLo, _⟩ := (S.regular_events p hp hr).1 hn
        have hcFirst := S.initialOutsideCut_le_band c hc
        have hPad := Int.natCast_nonneg S.padding
        omega
      · intro hLower
        refine ⟨hLower.symm ▸ hl, ?_⟩
        by_cases hUpper : (B p).upper movie = A.upper movie
        · have hb := S.initialOutsideCut_bounds.2
          have hn := Int.natCast_nonneg top
          omega
        · obtain ⟨c, hc, _, hcLo, _⟩ := (S.regular_events p hp hr).2 hUpper
          have hcFirst := S.initialOutsideCut_le_band c hc
          have hPad := Int.natCast_nonneg S.padding
          omega
    · let p' : PhysicalRunIndex I kind := ⟨p, hp, hr⟩
      have he : W.physicalBox p = (W.packet p').reserve := dif_pos ⟨hp, hr⟩
      rw [he]
      have h := hRun p'
      simp only [ScheduledDirectionalMovie.initialPhysicalKeys, Finset.mem_filter, hr,
        Bool.true_eq_false, false_and, and_false, iff_false]
      omega
  have h := stationaryMovieInterval_reserve_exact A I S.initialPhysicalKeys W.physicalBox movie
    (A.lower movie) (bottom + S.initialOutsideWidth) (Finset.filter_subset _ _)
    (W.physicalBox_nested hNest) hFixed
  have hBases : S.initialPhysicalKeys.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) =
      S.initialPhysicalBase := by
    apply Finset.biUnion_congr rfl
    intro p hp
    have hr := (Finset.mem_filter.mp hp).2.1
    simp [ScheduledMovieRealization.physicalBox, hr]
  rw [hBases] at h
  exact h

end ScheduledMovieRealization

end ContinuousRectangleTilings
