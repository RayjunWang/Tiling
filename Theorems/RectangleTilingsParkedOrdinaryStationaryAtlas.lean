import Theorems.RectangleTilingsOrdinaryHeldStationaryRegistry
import Theorems.RectangleTilingsFixedRunParkingWaitingData

/-! Construct the ordinary event atlas from the literal globally parked prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open LiteralCohortTags
open scoped Classical

/-- Earlier parked lanes need no supplied coarse enclosure or positive shell.
Their actual periods make each raw lane neutral; the globally fixed parking
margins and pair gaps give the real simultaneous stationary atlas. -/
theorem exists_ordinaryStationaryAtlas_of_parked_prefix
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ cutoff : ℕ, 0 < cutoff ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      (ambient : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat shortWidth : ℕ) (clear : ℤ),
      cutoff ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
    ∀ {ι κ ν : Type} (I : Finset ι) (source : ι → PeriodicMovieClip M movie)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (gap margin : ℕ)
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (processed : Finset ι) (_hProcessed : processed ⊆ I) (native : ν → HalfOpenLatticeBox 3),
      4 * mesh ≤ margin → 1 + 8 * mesh ≤ gap → clear + 4 * (mesh : ℤ) ≤ (gap : ℤ) →
      (∀ j, (shortWidth : ℤ) + 8 * (mesh : ℤ) < ambient.upper j - ambient.lower j) →
      (∀ p ∈ I, ∀ j, (cutoff : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
      (∀ p ∈ I, ∀ j ≠ (source p).normal,
        (source p).footprint.upper j - (source p).footprint.lower j ≤ (shortWidth : ℤ)) →
      (∀ p ∈ I,
        ((source p).footprint.lower (source p).normal = ambient.lower (source p).normal ∨
          (cutoff : ℤ) ≤ (source p).footprint.lower (source p).normal - ambient.lower (source p).normal) ∧
        ((source p).footprint.upper (source p).normal = ambient.upper (source p).normal ∨
          (cutoff : ℤ) ≤ ambient.upper (source p).normal - (source p).footprint.upper (source p).normal)) →
      (∀ v, ∃ q ∈ J, (native v).IsNestedIn (obstacle q)) →
      ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) ambient phase mesh fat
          (shortWidth + 8 * mesh + 2)
          (fun p : ↥processed => (R.parked p.val).footprint.finsetCells)
          (fun p => (source p.val).normal),
        ∀ v p, (native v).SeparatedBy (atlas.box p) clear := by
  obtain ⟨cutoff, hCutoff, enclose⟩ :=
    (hP.deleteAxisPalette movie).exists_positiveOrdinaryStationaryFamily_three
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM ambient phase mesh fat shortWidth clear hCutMesh hFat hMeshPeriod
    ι κ ν I source J obstacle gap margin R processed hProcessed native
    hMargin hGap hNativeGap hAmbient hMinimum hShort hNormalWall hCovered
  have hSides (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (movie.succAbove j)
  let raw (p : ↥processed) := (R.parked p.val).footprint
  let own (p : ↥processed) := (source p.val).normal
  let helper (p : ↥processed) := (own p).succAbove (0 : Fin 2)
  have hMinMargin : cutoff ≤ margin := by omega
  have hNormal (p : ↥processed) :
      ((raw p).lower (own p) = ambient.lower (own p) ∨
        (cutoff : ℤ) ≤ (raw p).lower (own p) - ambient.lower (own p)) ∧
      ((raw p).upper (own p) = ambient.upper (own p) ∨
        (cutoff : ℤ) ≤ ambient.upper (own p) - (raw p).upper (own p)) := by
    have hShift := R.normal_fixed p.val (hProcessed p.property)
    simpa only [raw, own, parked, PeriodicMovieClip.translateFootprint,
      HalfOpenLatticeBox.translate, Pi.add_apply, hShift, zero_add] using
      hNormalWall p.val (hProcessed p.property)
  have hWall (p : ↥processed) (j : Fin 3) :
      ((raw p).lower j = ambient.lower j ∨ (cutoff : ℤ) ≤ (raw p).lower j - ambient.lower j) ∧
      ((raw p).upper j = ambient.upper j ∨ (cutoff : ℤ) ≤ ambient.upper j - (raw p).upper j) := by
    by_cases hj : j = own p
    · subst j
      exact hNormal p
    · obtain ⟨hl, hu⟩ := R.transverse_margin p.val (hProcessed p.property) j hj
      have hm := Int.ofNat_le.mpr hMinMargin
      exact ⟨Or.inr (by change ambient.lower j + (margin : ℤ) ≤ (raw p).lower j at hl; omega),
        Or.inr (by change (raw p).upper j + (margin : ℤ) ≤ ambient.upper j at hu; omega)⟩
  have hHelper (p : ↥processed) :
      4 * (mesh : ℤ) ≤ (raw p).lower (helper p) - ambient.lower (helper p) ∧
      4 * (mesh : ℤ) ≤ ambient.upper (helper p) - (raw p).upper (helper p) := by
    have hj : helper p ≠ own p := Fin.succAbove_ne _ _
    obtain ⟨hl, hu⟩ := R.transverse_margin p.val (hProcessed p.property) (helper p) hj
    have hm : 4 * (mesh : ℤ) ≤ (margin : ℤ) := by exact_mod_cast hMargin
    exact ⟨by change ambient.lower (helper p) + (margin : ℤ) ≤ (raw p).lower (helper p) at hl; omega,
      by change (raw p).upper (helper p) + (margin : ℤ) ≤ ambient.upper (helper p) at hu; omega⟩
  have hNative (v : ν) (p : ↥processed) :
      (native v).SeparatedBy (raw p) (clear + 4 * (mesh : ℤ)) := by
    obtain ⟨q, hq, hn⟩ := hCovered v
    obtain ⟨j, hj⟩ := (R.clears_obstacles p.val (hProcessed p.property) q hq).lower_gap hNativeGap
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · exact Or.inr (hj.trans (hn j).1)
    · have hh := (hn j).2.2
      exact Or.inl (by change (obstacle q).upper j + (clear + 4 * (mesh : ℤ)) ≤ (raw p).lower j at hj; omega)
  obtain ⟨E, hNest, hCuts, _, hWidth, hPair, hClear, hTile⟩ :=
    enclose M hSides ambient phase mesh fat shortWidth clear hCutMesh hFat hMeshPeriod
      raw own helper native
      (fun p => R.nested p.val (hProcessed p.property))
      (fun p j => R.parked_minimum cutoff hMinimum p.val (hProcessed p.property) j)
      (fun p j => (hWall p j).1) (fun p j => (hWall p j).2)
      (by intro p j hj; rw [R.parked_width]; exact hShort p.val (hProcessed p.property) j hj)
      hAmbient (fun p => (hHelper p).1) (fun p => (hHelper p).2)
      (fun p => (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides
        (raw p) (R.parked p.val).ordered (R.parked p.val).normal (R.parked p.val).periodic)
      (fun p q hn => (R.separated (hProcessed p.property) (hProcessed q.property)
        (fun he => hn (Subtype.ext he))).lower_gap (by exact_mod_cast hGap)) hNative
  refine ⟨{
    box := E
    contains := fun p => (hNest p).1.finsetCells_subset
    nested := fun p => (hNest p).2.1
    positive := ?_
    nonspanning := fun p => (hNest p).2.2
    cuts := hCuts
    short := ?_
    separated := hPair
    tiling := hTile }, hClear⟩
  · intro p j
    have h := R.parked_minimum cutoff hMinimum p.val (hProcessed p.property) j
    have hp := Int.natCast_pos.mpr hCutoff
    have hn := (hNest p).1 j
    change (E p).lower j < (E p).upper j
    change (cutoff : ℤ) ≤ (raw p).upper j - (raw p).lower j at h
    omega
  · intro p j hj
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hWidth p j hj

end ContinuousRectangleTilings.FixedRunParking
