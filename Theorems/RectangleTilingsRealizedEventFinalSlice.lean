import Theorems.RectangleTilingsRealizedProjectedSliceCharge
import Theorems.RectangleTilingsCohortPhysicalOverlay

/-! A complete realized wrapper has the literal final projected slice of its event band. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- At the last lattice height, the clipped event holes are exactly
the stationary footprints and the literal parked native footprint
family. This handles top-contact originals without trimming a tiling. -/
theorem finalBandResidual_slice_eq {ι : Type}
    (movie : Fin 4) (A : HalfOpenLatticeBox 4) (wrapped : Finset (Site 4))
    (S : Finset ι) (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3))
    (stationary : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let top := start + (height : ℤ)
    A.lower movie ≤ top - 1 ∧ top - 1 < A.upper movie →
    wrapped ∩ extrudedRegion movie start height base =
      physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary →
    projectedRegionSlice movie (top - 1) (A.finsetCells \ wrapped) =
      base \ ((parkedBandPorts S start height level len).biUnion F ∪ stationary) := by
  classical
  intro base top hA hClip
  let z := top - 1
  let inside (x : Site 3) : Site 4 := movie.insertNth z x
  have hTime : start ≤ z ∧ z < start + (height : ℤ) := by
    have hPos := Int.natCast_pos.mpr hHeight
    dsimp [z, top]
    omega
  have hPhysical (x : Site 3) :
      inside x ∈ physicalBandPunctures S movie start height level len F ↔
        x ∈ (parkedBandPorts S start height level len).biUnion F := by
    simp only [physicalBandPunctures, Finset.mem_biUnion, Finset.mem_inter, mem_extrudedRegion, inside,
      Fin.insertNth_apply_same, Fin.removeNth_insertNth, parkedBandPorts, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, ⟨hl, hu, hx⟩, _⟩
      have hh : (0 : ℤ) ≤ (len p : ℤ) := Int.natCast_nonneg _
      change level p ≤ start + (height : ℤ) - 1 at hl
      change start + (height : ℤ) - 1 < level p + (len p : ℤ) at hu
      exact ⟨p, ⟨hp, by omega, by omega, by omega⟩, hx⟩
    · rintro ⟨p, ⟨hp, hpL, hl, hu⟩, hx⟩
      refine ⟨p, hp, ⟨?_, ?_, hx⟩, hTime.1, hTime.2, hx⟩
      · change level p ≤ start + (height : ℤ) - 1
        omega
      · change start + (height : ℤ) - 1 < level p + (len p : ℤ)
        omega
  have hAmbient (x : Site 3) : inside x ∈ A.finsetCells ↔ x ∈ base := by
    rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · intro h j
      simpa only [inside, Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
    · intro h j
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · simpa only [inside, Fin.insertNth_apply_same] using hA
      · simpa only [inside, Fin.insertNth_apply_succAbove] using h k
  have hWrapped (x : Site 3) (hx : x ∈ base) :
      inside x ∈ wrapped ↔ x ∈ (parkedBandPorts S start height level len).biUnion F ∪ stationary := by
    have hBand : inside x ∈ extrudedRegion movie start height base := by
      simpa only [mem_extrudedRegion, inside, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using
        And.intro hTime.1 (And.intro hTime.2 hx)
    have hh := congrArg (fun U : Finset (Site 4) => inside x ∈ U) hClip
    simpa only [Finset.mem_inter, hBand, and_true, Finset.mem_union, hPhysical, mem_extrudedRegion, inside,
      Fin.insertNth_apply_same, Fin.removeNth_insertNth, hTime.1, hTime.2, true_and] using Iff.of_eq hh
  ext x
  rw [mem_projectedRegionSlice, Finset.mem_sdiff, Finset.mem_sdiff]
  change (inside x ∈ A.finsetCells ∧ inside x ∉ wrapped) ↔ _
  rw [hAmbient]
  exact and_congr_right fun hx => not_congr (hWrapped x hx)

end ContinuousRectangleTilings.LiteralCohortTags

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

/-- Original global neutrality and the exact clipped wrapper geometry
give the available charge used by the actual event compiler. -/
theorem finalBandAvailable_projectedCharge_zero
    (R : ScheduledMovieRealization S) (hP : TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    {κ : Type} (J : Finset κ) (start : ℤ) (height : ℕ) (hHeight : 0 < height)
    (level : κ → ℤ) (len : κ → ℕ) (F : κ → Finset (Site 3))
    (stationary : Finset (Site 3)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let z := start + (height : ℤ) - 1
    A.lower movie ≤ z ∧ z < A.upper movie →
    R.wrappedPhysical ∩ extrudedRegion movie start height base =
      physicalBandPunctures J movie start height level len F ∪ extrudedRegion movie start height stationary →
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((parkedBandPorts J start height level len).biUnion F ∪ stationary)) = 0 := by
  intro base z hz hc
  have hSlice := finalBandResidual_slice_eq movie A R.wrappedPhysical J start height hHeight level len F stationary
    hz hc
  rw [← hSlice]
  exact R.projectedSlice_wrappedResidual_charge_zero hP hM hRaw hNest hZero z

end ContinuousRectangleTilings.ScheduledMovieRealization
