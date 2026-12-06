import Theorems.RectangleTilingsConstructedWaitingStage
import Theorems.RectangleTilingsWaitingLaneEnclosures

/-! Waiting stages constructed directly from raw stationary boxes,
exact arrays, and original one-period parked lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

/-- Actual slice neutrality already suffices before installing the
neutral parked lanes: one original periodic side per lane is enough. -/
theorem rawWaiting_projected_charge_zero {ι : Type} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (movie : Fin 4)
    (base physical : Finset (Site 3)) (I : Finset ι) (raw : ι → PeriodicMovieClip M movie)
    (hSub : ∀ p ∈ I, (raw p).footprint.finsetCells ⊆ base \ physical)
    (hPair : (I : Set ι).PairwiseDisjoint fun p => (raw p).footprint.finsetCells)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie)
      (base \ (physical ∪ I.biUnion (fun p => (raw p).footprint.finsetCells))) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  have hCharge (p : ι) (_ : p ∈ I) :
      finiteRegionCharge (deleteAxisPalette P movie) (raw p).footprint.finsetCells = 0 :=
    (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
      (raw p).footprint (raw p).ordered (raw p).normal (raw p).periodic
  have hRemove := finiteRegionCharge_sdiff_neutral_reserves (base \ physical) I
    (fun p => (raw p).footprint.finsetCells) hSub hPair hCharge
  have hRegion : (base \ physical) \ I.biUnion (fun p => (raw p).footprint.finsetCells) =
      base \ (physical ∪ I.biUnion (fun p => (raw p).footprint.finsetCells)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRegion, hZero] at hRemove
  exact hRemove.symm

/-- Neither a chart, owner map, lane enclosure, nor a positive shell
tiling is supplied. They are constructed from the actual raw geometry.
All count-dependent scales are selected before the physical locations.
The final reserved set is precisely the original physical and lane
union, and the original array boundary is retained at both ends. -/
theorem exists_uniform_rawParkedWaiting_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum laneMinimum : ℕ, 0 < minimum ∧ 0 < laneMinimum ∧
    ∀ nativeCount laneCount oldBound laneBound : ℕ, 0 < laneBound →
    ∃ C : ℕ, 0 < C ∧
    ∀ {ι κ : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι)
      (physicalBox : ι → HalfOpenLatticeBox 3) (J : Finset κ)
      (rawLane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    let physical := I.biUnion fun p => (physicalBox p).finsetCells
    let lanes := J.biUnion fun q => (rawLane q).footprint.finsetCells
    let index := I.disjSum A.carriers
    let box := Sum.elim physicalBox (fun p => arrayFootprint movie (A.atom p) scale)
    let pad := waitingLanePad M laneMinimum C
    let reach := waitingLaneReach M laneMinimum C laneBound
    I.card + A.carriers.card ≤ nativeCount → J.card ≤ laneCount →
    (∀ j, ((oldBound + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, ((laneBound + 2 * laneMinimum + (M : ℕ) + 2 * (pad + 4 * C) + 1 : ℕ) : ℤ) ≤
      B.upper j - B.lower j) →
    (∀ p ∈ index, (box p).IsNestedIn B) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, ∀ j, (box p).lower j = B.lower j ∨ (C : ℤ) ≤ (box p).lower j - B.lower j) →
    (∀ p ∈ index, ∀ j, (box p).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (box p).upper j) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) (6 * (C : ℤ) + 1)) →
    (∀ q ∈ J, (rawLane q).footprint.IsNestedIn B) →
    (∀ q ∈ J, ∀ j, (laneMinimum : ℤ) ≤ (rawLane q).footprint.upper j - (rawLane q).footprint.lower j) →
    (∀ q ∈ J, ∀ j ≠ (rawLane q).normal,
      (rawLane q).footprint.upper j - (rawLane q).footprint.lower j ≤ (laneBound : ℤ)) →
    (∀ q ∈ J, ∀ j,
      let need : ℕ := if j = (rawLane q).normal then laneMinimum
        else laneMinimum + (M : ℕ) + pad + 4 * C
      ((rawLane q).footprint.lower j = B.lower j ∨ (need : ℤ) ≤ (rawLane q).footprint.lower j - B.lower j) ∧
      ((rawLane q).footprint.upper j = B.upper j ∨ (need : ℤ) ≤ B.upper j - (rawLane q).footprint.upper j)) →
    ((J : Set κ).Pairwise fun q r => (rawLane q).footprint.SeparatedBy (rawLane r).footprint
      (((6 * C + 1 + 2 * reach : ℕ) : ℤ))) →
    (∀ q ∈ J, ∀ p ∈ index, (rawLane q).footprint.SeparatedBy (box p)
      (((6 * C + 1 + reach : ℕ) : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ (physical ∪ lanes)) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height → laneMinimum ≤ height →
      (∀ p ∈ A.carriers, A.height p ≤ height) →
      PositiveArrayStage B.finsetCells A A
        (extrudedRegion movie start height (physical ∪ lanes)) start height := by
  obtain ⟨D, hD, fill⟩ := exists_uniform_constructedMixedWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hDM
  obtain ⟨laneMinimum, hLaneMinimum, enclose⟩ := hP.exists_waitingLaneEnclosures_four M hM movie
  refine ⟨minimum, laneMinimum, hMinimum, hLaneMinimum, fun nativeCount laneCount oldBound laneBound hLaneBound => ?_⟩
  obtain ⟨C, hC, fill⟩ := fill nativeCount laneCount oldBound
  refine ⟨C, hC, ?_⟩
  intro ι κ B I physicalBox J rawLane scale A physical lanes index box pad reach
    hCount hJ hB hLaneRoom hNest hWidth hLower hUpper hSep hLaneNest hLaneMin hLaneWidth
    hLaneWall hLanePair hLaneClear hZero start height hPeriod hHeight hHeights
  obtain ⟨outer, hOuterNest, hOuterWidth, hOuterWall, hOuterNonspan, hOuterPair,
      hOuterGrowth, _, hAnnulus⟩ := enclose C laneBound hC hLaneBound J B rawLane
        hLaneRoom hLaneNest hLaneMin hLaneWidth hLaneWall hLanePair
  have hOuterClear (q : κ) (hq : q ∈ J) (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) :
      (outer q).footprint.SeparatedBy (box p) (6 * (C : ℤ) + 1) := by
    apply HalfOpenLatticeBox.SeparatedBy.after_waiting_enclosure
      (raw := (rawLane q).footprint) (reach := (reach : ℤ))
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hLaneClear q hq p hp
    · exact hOuterGrowth q hq
  have hFixed : Disjoint physical (J.biUnion fun q => (outer q).footprint.finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    have hi : Sum.inl p ∈ index := Finset.inl_mem_disjSum.mpr hp
    exact Finset.disjoint_left.mp ((hOuterClear q hq (Sum.inl p) hi).disjoint_finsetCells (by omega)) hy hx
  have hRawSub (q : κ) (hq : q ∈ J) : (rawLane q).footprint.finsetCells ⊆ B.finsetCells \ physical := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(hLaneNest q hq).finsetCells_subset hx,
      fun hp => Finset.disjoint_left.mp hFixed hp (Finset.mem_biUnion.mpr
        ⟨q, hq, (hOuterNest q hq).1.finsetCells_subset hx⟩)⟩
  have hRawPair : (J : Set κ).PairwiseDisjoint fun q => (rawLane q).footprint.finsetCells := by
    intro q hq r hr hqr
    exact (hLanePair hq hr hqr).disjoint_finsetCells (by positivity)
  have hBefore := rawWaiting_projected_charge_zero hP M hM movie B.finsetCells physical J rawLane
    hRawSub hRawPair hZero
  have hStage := fill B I physicalBox J outer scale A hCount hJ hB hNest hWidth hLower hUpper hSep
    (fun q hq => (hOuterNest q hq).2) hOuterWidth hOuterNonspan
    (fun q hq j => (hOuterWall q hq j).1) (fun q hq j => (hOuterWall q hq j).2)
    hOuterPair hOuterClear hBefore start height hPeriod hHeights
  exact PositiveArrayStage.restore_foreign_annulus_union J
    (fun q => (rawLane q).footprint) (fun q => (outer q).footprint) B.finsetCells physical A A start height
    (fun q hq => (hOuterNest q hq).1)
    (fun q hq r hr hqr => (hOuterPair hq hr hqr).disjoint_finsetCells (by omega))
    hFixed hStage (hAnnulus start height hPeriod hHeight)

end ContinuousRectangleTilings.ProjectedArray
