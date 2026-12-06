import Theorems.RectangleTilingsMixedStationaryWaiting
import Theorems.RectangleTilingsRunCapPlan

/-! Restore actual parked-lane collars after the mixed waiting stage. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}

theorem exists_uniform_parkedWaitingAssembly_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ : Type} (base : Finset (Site 3)) (I : Finset ι) (physicalBox : ι → HalfOpenLatticeBox 3)
      (J : Finset κ) (lane rawLane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    let physical := I.biUnion fun p => (physicalBox p).finsetCells
    let lanes := J.biUnion fun q => (lane q).footprint.finsetCells
    ∀ chart : ExteriorFatChart fat (base \ lanes),
    ∀ (physicalOwner : ι → Fin chart.count) (arrayOwner : ArrayCarrier P → Fin chart.count),
    let index := I.disjSum A.carriers
    let box := Sum.elim physicalBox (fun p => arrayFootprint movie (A.atom p) scale)
    let owner := Sum.elim physicalOwner arrayOwner
    chart.count ≤ N → I.card + A.carriers.card ≤ oldCount →
    (∀ q ∈ J, (lane q).footprint.finsetCells ⊆ base) →
    ((J : Set κ).PairwiseDisjoint fun q => (lane q).footprint.finsetCells) →
    (∀ q ∈ J, (rawLane q).footprint.IsNestedIn (lane q).footprint) →
    (∀ p ∈ index, (box p).IsNestedIn (chart.cell (owner p))) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, chart.HoleClear clearance (owner p) (box p)) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height → (∀ p ∈ A.carriers, A.height p ≤ height) →
      FiniteRegionTiling P (extrudedRegion movie start height
        (J.biUnion fun q => (lane q).footprint.finsetCells \ (rawLane q).footprint.finsetCells)) →
      PositiveArrayStage base A A (extrudedRegion movie start height
        (physical ∪ J.biUnion (fun q => (rawLane q).footprint.finsetCells))) start height := by
  obtain ⟨D, hD, compile⟩ := exists_uniform_mixedStationaryWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, compile⟩ := compile M hM hDM
  refine ⟨minimum, hMinimum, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, compile⟩ := compile N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ base I physicalBox J lane rawLane scale A physical lanes chart physicalOwner arrayOwner index box owner
    hN hCount hLaneInside hLanePair hRawNested hNest hWidth hClear hSep hZero start height hPeriod hHeights hAnnulus
  have hStage := compile base I physicalBox J lane scale A chart physicalOwner arrayOwner hN hCount
    hLaneInside hLanePair hNest hWidth hClear hSep hZero start height hPeriod hHeights
  have hFixed : Disjoint physical (J.biUnion fun q => (lane q).footprint.finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    have hi : Sum.inl p ∈ index := Finset.inl_mem_disjSum.mpr hp
    have hInside := (hNest (Sum.inl p) hi).finsetCells_subset.trans (chart.cell_subset (physicalOwner p))
    exact (Finset.mem_sdiff.mp (hInside hu)).2 hv
  exact PositiveArrayStage.restore_foreign_annulus_union J
    (fun q => (rawLane q).footprint) (fun q => (lane q).footprint) base physical A A start height
    hRawNested hLanePair hFixed hStage hAnnulus

end ContinuousRectangleTilings.ProjectedArray
