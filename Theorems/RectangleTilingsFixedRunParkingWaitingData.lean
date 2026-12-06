import Theorems.RectangleTilingsFixedRunParkingReadiness
import Theorems.RectangleTilingsPeriodicRawParkedWaitingStage

/-! Persistent global targets provide the literal lane hypotheses for
periodic waiting stages, including exact projected residual neutrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)

theorem prefix_count_le (birth : ι → ℕ) (n : ℕ) : (processedKeys I birth n).card ≤ I.card :=
  Finset.card_filter_le _ _

theorem parked_minimum (minimum : ℕ)
    (hMin : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j)
    (p : ι) (hp : p ∈ I) (j : Fin 3) :
    (minimum : ℤ) ≤ (R.parked p).footprint.upper j - (R.parked p).footprint.lower j := by
  rw [R.parked_width]
  exact hMin p hp j

theorem waiting_walls (cutoff C : ℕ)
    (hMargin : cutoff + (M : ℕ) + waitingLanePad M cutoff C + 4 * C ≤ margin)
    (hNormalWall : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = ambient.lower (source p).normal ∨
        (cutoff : ℤ) ≤ (source p).footprint.lower (source p).normal - ambient.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = ambient.upper (source p).normal ∨
        (cutoff : ℤ) ≤ ambient.upper (source p).normal - (source p).footprint.upper (source p).normal))
    (p : ι) (hp : p ∈ I) (j : Fin 3) :
    let need : ℕ := if j = (R.parked p).normal then cutoff
      else cutoff + (M : ℕ) + waitingLanePad M cutoff C + 4 * C
    ((R.parked p).footprint.lower j = ambient.lower j ∨
      (need : ℤ) ≤ (R.parked p).footprint.lower j - ambient.lower j) ∧
    ((R.parked p).footprint.upper j = ambient.upper j ∨
      (need : ℤ) ≤ ambient.upper j - (R.parked p).footprint.upper j) := by
  dsimp only
  have hNormal : (R.parked p).normal = (source p).normal := rfl
  rw [hNormal]
  by_cases hj : j = (source p).normal
  · subst j
    simp only [if_true]
    have hShift := R.normal_fixed p hp
    simpa only [parked, PeriodicMovieClip.translateFootprint, HalfOpenLatticeBox.translate,
      Pi.add_apply, hShift, zero_add] using hNormalWall p hp
  · simp only [if_neg hj]
    have hm := Int.ofNat_le.mpr hMargin
    obtain ⟨hl, hu⟩ := R.transverse_margin p hp j hj
    change ambient.lower j + (margin : ℤ) ≤ (R.parked p).footprint.lower j at hl
    change (R.parked p).footprint.upper j + (margin : ℤ) ≤ ambient.upper j at hu
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem clears_nested_obstacle (need : ℕ) (hNeed : need ≤ gap)
    {τ : Type} (H : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ q ∈ H, ∃ r ∈ J, (native q).IsNestedIn (obstacle r)) :
    ∀ p ∈ I, ∀ q ∈ H, (R.parked p).footprint.SeparatedBy (native q) (need : ℤ) := by
  intro p hp q hq
  obtain ⟨r, hr, hn⟩ := hCovered q hq
  obtain ⟨j, hj⟩ := (R.clears_obstacles p hp r hr).lower_gap (Int.ofNat_le.mpr hNeed)
  refine ⟨j, ?_⟩
  rcases hj with h | h
  · exact Or.inl (h.trans (hn j).1)
  · have hh := (hn j).2.2
    change (obstacle r).upper j + (need : ℤ) ≤ (R.parked p).footprint.lower j at h
    exact Or.inr (by omega)

theorem prefix_projected_residual_zero {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (hM : ∀ X ∈ P, ∀ j, (X j : ℕ) ∣ (M : ℕ))
    {τ : Type} (H : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ q ∈ H, ∃ r ∈ J, (native q).IsNestedIn (obstacle r))
    (hZero : finiteRegionCharge (deleteAxisPalette P movie)
      (ambient.finsetCells \ H.biUnion (fun q => (native q).finsetCells)) = 0)
    (birth : ι → ℕ) (n : ℕ) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (ambient.finsetCells \ ((H.biUnion fun q => (native q).finsetCells) ∪
        (processedKeys I birth n).biUnion fun p => (R.parked p).footprint.finsetCells)) = 0 := by
  let physical := H.biUnion fun q => (native q).finsetCells
  let lanes := processedKeys I birth n
  have hClear := R.clears_nested_obstacle 0 (Nat.zero_le gap) H native hCovered
  have hSub (p : ι) (hp : p ∈ lanes) : (R.parked p).footprint.finsetCells ⊆ ambient.finsetCells \ physical := by
    have hpI := (Finset.mem_filter.mp hp).1
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(R.nested p hpI).finsetCells_subset hx, ?_⟩
    intro hy
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hClear p hpI q hq).disjoint_finsetCells le_rfl) hx hy
  have hPair : (lanes : Set ι).PairwiseDisjoint fun p => (R.parked p).footprint.finsetCells := by
    intro p hp q hq hpq
    exact (R.separated (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq).disjoint_finsetCells
      (Int.natCast_nonneg gap)
  have hSides (X : Box 3) (hX : X ∈ deleteAxisPalette P movie) (j : Fin 3) : (X j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    exact hM Y hY (movie.succAbove j)
  have hCharge (p : ι) (_hp : p ∈ lanes) :
      finiteRegionCharge (deleteAxisPalette P movie) (R.parked p).footprint.finsetCells = 0 :=
    (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides
      (R.parked p).footprint (R.parked p).ordered (R.parked p).normal (R.parked p).periodic
  have hRead := finiteRegionCharge_sdiff_neutral_reserves (ambient.finsetCells \ physical) lanes
    (fun p => (R.parked p).footprint.finsetCells) hSub hPair hCharge
  have hRegion : (ambient.finsetCells \ physical) \ lanes.biUnion (fun p => (R.parked p).footprint.finsetCells) =
      ambient.finsetCells \ (physical ∪ lanes.biUnion (fun p => (R.parked p).footprint.finsetCells)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRegion, hZero] at hRead
  exact hRead

end ContinuousRectangleTilings.FixedRunParking
