import Theorems.RectangleTilingsDirectionalStationarySlab
import Theorems.RectangleTilingsCollectorPhaseChronology

/-! Exact bottom periodic caps with empty literal array interfaces. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical
open ProjectedArray

theorem DirectionalHoleAdmissible.weaken_minimum_and_gap
    {A B : HalfOpenLatticeBox 4} {movie : Fin 4} {M small large B₀ gapSmall gapLarge : ℕ}
    {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M large B₀ gapLarge kind)
    (hMinimum : small ≤ large) (hGap : gapSmall ≤ gapLarge) :
    DirectionalHoleAdmissible A B movie M small B₀ gapSmall kind := by
  have hRequired (j : Fin 4) : kind.requiredGap small gapSmall j ≤ kind.requiredGap large gapLarge j := by
    unfold DirectionalHoleKind.requiredGap
    split
    · exact hMinimum
    · cases kind with
      | bounded => exact hGap
      | movieLong => exact hGap
      | baseRun normal hn =>
        by_cases hj : j = normal
        · simp only [if_pos hj]
          exact hMinimum
        · simp only [if_neg hj]
          exact hGap
  exact ⟨h.nested, fun j => (Int.ofNat_le.mpr hMinimum).trans (h.minimum_width j), h.side_condition,
    fun j => ⟨(h.boundary_gaps j).1.imp id (fun hh => (Int.ofNat_le.mpr (hRequired j)).trans hh),
      (h.boundary_gaps j).2.imp id (fun hh => (Int.ofNat_le.mpr (hRequired j)).trans hh)⟩⟩

theorem HalfOpenLatticeBox.movie_slab_subset (A : HalfOpenLatticeBox 4) (movie : Fin 4)
    (lo : ℤ) (length : ℕ) (hLow : A.lower movie ≤ lo) (hHigh : lo + (length : ℤ) ≤ A.upper movie) :
    extrudedRegion movie lo length (projectedLatticeBox A movie).finsetCells ⊆ A.finsetCells := by
  intro u hu
  obtain ⟨hl, hh, hb⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
  apply (A.mem_finsetCells_iff u).mpr
  intro j
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
  · exact ⟨hLow.trans hl, hh.trans_le hHigh⟩
  · exact ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp hb k

namespace ProjectedArray.PositiveArrayStage

theorem empty_of_projected_tiling {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base physical : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hPhysical : physical ⊆ base)
    (hPeriod : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hTile : FiniteRegionTiling (deleteAxisPalette P movie) (base \ physical)) :
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (extrudedRegion movie start height physical) start height := by
  apply of_closedCell
  · intro u hu
    obtain ⟨hl, hh, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hl, hh, hPhysical hp⟩
  · have hPositive := hTile.extruded movie start height hPeriod
    have he : extrudedRegion movie start height (base \ physical) =
        extrudedRegion movie start height base \ extrudedRegion movie start height physical := by
      ext u
      simp only [Finset.mem_sdiff, mem_extrudedRegion]
      tauto
    exact he ▸ hPositive

/-- The reserve is the original raw physical union clipped to the
literal slab, including its half-open endpoints. -/
theorem empty_of_raw_intersection {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (ambient physical : Finset (Site 4)) (base : Finset (Site 3)) (start : ℤ) (height : ℕ)
    (hSlab : extrudedRegion movie start height base ⊆ ambient)
    (hTile : FiniteRegionTiling P ((ambient \ physical) ∩ extrudedRegion movie start height base)) :
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (physical ∩ extrudedRegion movie start height base) start height := by
  apply of_closedCell
  · exact Finset.inter_subset_right
  · have he : extrudedRegion movie start height base \ (physical ∩ extrudedRegion movie start height base) =
        (ambient \ physical) ∩ extrudedRegion movie start height base := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hu, hp⟩
        exact ⟨⟨hSlab hu, fun h => hp ⟨h, hu⟩⟩, hu⟩
      · rintro ⟨⟨_, hp⟩, hu⟩
        exact ⟨hu, fun h => hp h.1⟩
    exact he.symm ▸ hTile

end ProjectedArray.PositiveArrayStage

/-- The cap height is selected before the hole count. Increase the
fixed physical minimum once so that this actual bottom cap lies below
every interior endpoint. Only its genuinely bounded active footprints
are passed to the checked stationary-slab filler. -/
theorem TwoAxisCondition.exists_uniform_periodicBottomArrayStage_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (bottom : ℕ), 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g₀ : ℕ, 0 < g₀ ∧ bottom < g₀ ∧ ∀ countBound bound : ℕ,
    ∃ G L : ℕ, g₀ ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] (A : HalfOpenLatticeBox 4) (I : Finset ι)
      (hole : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
      I.card ≤ countBound →
      (∀ j ≠ movie, (L : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (hole p) movie (M : ℕ) g₀ bound G (kind p)) →
      ((I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (G : ℤ)) →
      finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) = 0 →
      A.lower movie + (bottom : ℤ) ≤ A.upper movie →
      (∀ p ∈ I, (hole p).lower movie = A.lower movie → (kind p).isBaseRun = false) →
      ∀ scale : ℕ, PositiveArrayStage (projectedLatticeBox A movie).finsetCells
        (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
        ((I.biUnion fun p => (hole p).finsetCells) ∩
          extrudedRegion movie (A.lower movie) bottom (projectedLatticeBox A movie).finsetCells)
        (A.lower movie) bottom := by
  obtain ⟨D, hD, fill⟩ := hP.exists_uniform_stationaryDirectionalSlab_four movie
  refine ⟨D, hD, fun M hM hDM bottom hBottom hPeriod => ?_⟩
  obtain ⟨native, hNative, fill⟩ := fill M hM hDM
  let g₀ := max native (bottom + 1)
  have hBottomMin : bottom < g₀ := (Nat.lt_succ_self bottom).trans_le (le_max_right _ _)
  refine ⟨g₀, hNative.trans_le (le_max_left _ _), hBottomMin, ?_⟩
  intro countBound bound
  obtain ⟨nativeGap, L, _, hL, fill⟩ := fill countBound bound
  let G := max g₀ nativeGap
  refine ⟨G, L, le_max_left _ _, hL, ?_⟩
  intro ι inst A I hole kind hCount hSize hGeom hSep hZero hSpan hNonrun scale
  let J := I.filter fun p => (hole p).lower movie = A.lower movie
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hFixed (p : ι) (hp : p ∈ I) (z : ℤ) (hz : A.lower movie ≤ z)
      (hz' : z < A.lower movie + (bottom : ℤ)) :
      ((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ J := by
    have hh := (hGeom p hp).cap_active_iff false bottom hBottomMin z ⟨hz, hz'⟩
    simpa only [J, Finset.mem_filter, hp, true_and, Bool.false_eq_true, if_false] using hh
  have hNativeGeom (p : ι) (hp : p ∈ I) :
      DirectionalHoleAdmissible A (hole p) movie (M : ℕ) native bound nativeGap (kind p) :=
    (hGeom p hp).weaken_minimum_and_gap (le_max_left _ _) (le_max_right _ _)
  have hNativeSep : (I : Set ι).Pairwise fun p q => (hole p).SeparatedBy (hole q) (nativeGap : ℤ) :=
    fun p hp q hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr (le_max_right _ _))
  have hTile := fill A I J hole kind hCount hJ hSize hNativeGeom hNativeSep hZero
    (A.lower movie) bottom hBottom hPeriod le_rfl hSpan
    (fun p hp => hNonrun p (hJ hp) (Finset.mem_filter.mp hp).2) hFixed
  exact PositiveArrayStage.empty_of_raw_intersection A.finsetCells
    (I.biUnion fun p => (hole p).finsetCells) (projectedLatticeBox A movie).finsetCells
    (A.lower movie) bottom (A.movie_slab_subset movie _ _ le_rfl hSpan) hTile

end ContinuousRectangleTilings
