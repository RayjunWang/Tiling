import Theorems.RectangleTilingsOwnedChartHoleFamilies
import Theorems.RectangleTilingsStationaryArrayHold
import Theorems.RectangleTilingsCollectorBridgeNeutrality
import Theorems.RectangleTilingsRunReserveNeutrality

/-! Actual bounded physical columns and fixed arrays around parked straight lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem stationaryWaiting_projected_charge_zero {κ : Type*} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (base physical : Finset (Site 3)) (J : Finset κ) (lane : κ → PeriodicMovieClip M movie)
    (A : ArrayBoundary P movie scale) (height : ℕ)
    (hLaneSub : ∀ q ∈ J, (lane q).footprint.finsetCells ⊆ base \ physical)
    (hLanePair : (J : Set κ).PairwiseDisjoint fun q => (lane q).footprint.finsetCells)
    (hA : A.Fits (base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells))) height)
    (hZero : finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) ∪ A.footprintSupport)) = 0 := by
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  have hLaneZero (q : κ) (hq : q ∈ J) :
      finiteRegionCharge (deleteAxisPalette P movie) (lane q).footprint.finsetCells = 0 :=
    (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
      (lane q).footprint (lane q).ordered (lane q).normal (lane q).periodic
  have hLanes := finiteRegionCharge_sdiff_neutral_reserves (base \ physical) J
    (fun q => (lane q).footprint.finsetCells) hLaneSub hLanePair hLaneZero
  have hRegions : (base \ physical) \ J.biUnion (fun q => (lane q).footprint.finsetCells) =
      base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hRegions, hZero] at hLanes
  have hSupportSub : A.footprintSupport ⊆ base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hA p hp).2 hu
  have hSupportTile : FiniteRegionTiling (deleteAxisPalette P movie) A.footprintSupport :=
    FiniteRegionTiling.biUnion A.carriers _ A.disjoint (fun p _ => arrayFootprint_positive movie (A.atom p) scale)
  have hArrayZero := finiteRegionCharge_sdiff_of_subset (deleteAxisPalette P movie)
    (base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells))) A.footprintSupport hSupportSub
  rw [hLanes, hSupportTile.charge_eq_zero, sub_zero] at hArrayZero
  have hFinal : (base \ (physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells))) \ A.footprintSupport =
      base \ ((physical ∪ J.biUnion (fun q => (lane q).footprint.finsetCells)) ∪ A.footprintSupport) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  exact hFinal ▸ hArrayZero

/-- The checked chart filler consumes one actual mixed finite index
set: original physical columns and literal array carriers. Their owners
need not be distinct. Parked lanes retain arbitrary normal lengths and
are kept outside the bounded native inventory. -/
theorem exists_uniform_mixedStationaryWaiting_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ N oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ : Type} (base : Finset (Site 3)) (I : Finset ι) (physicalBox : ι → HalfOpenLatticeBox 3)
      (J : Finset κ) (lane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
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
    (∀ p ∈ index, (box p).IsNestedIn (chart.cell (owner p))) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, chart.HoleClear clearance (owner p) (box p)) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (clearance : ℤ)) →
    finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height → (∀ p ∈ A.carriers, A.height p ≤ height) →
      PositiveArrayStage base A A (extrudedRegion movie start height (physical ∪ lanes)) start height := by
  obtain ⟨D, hD, fill⟩ := (hP.deleteAxisPalette movie).exists_positiveOwnedChartHoleFamilies_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hProjected (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
    exact hM Q hQ (movie.succAbove j)
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hProjected hDM
  refine ⟨minimum, hMinimum, fun N oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, fill⟩ := fill N oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ base I physicalBox J lane scale A physical lanes chart physicalOwner arrayOwner index box owner
    hN hCount hLaneInside hLanePair hNest hWidth hClear hSep hZero start height hPeriod hHeights
  have hPhysIndex (p : ι) (hp : p ∈ I) : Sum.inl p ∈ index := Finset.inl_mem_disjSum.mpr hp
  have hArrayIndex (p : ArrayCarrier P) (hp : p ∈ A.carriers) : Sum.inr p ∈ index := Finset.inr_mem_disjSum.mpr hp
  have hNativeInside (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) : (box p).finsetCells ⊆ base \ lanes :=
    (hNest p hp).finsetCells_subset.trans (chart.cell_subset _)
  have hPhysicalInside : physical ⊆ base \ lanes := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    exact hNativeInside (Sum.inl p) (hPhysIndex p hp)
  have hLaneSub (q : κ) (hq : q ∈ J) : (lane q).footprint.finsetCells ⊆ base \ physical := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hLaneInside q hq hu, ?_⟩
    intro hp
    exact (Finset.mem_sdiff.mp (hPhysicalInside hp)).2 (Finset.mem_biUnion.mpr ⟨q, hq, hu⟩)
  have hArrayInside (p : ArrayCarrier P) (hp : p ∈ A.carriers) :
      (arrayFootprint movie (A.atom p) scale).finsetCells ⊆ base \ (physical ∪ lanes) := by
    intro u hu
    have hb := Finset.mem_sdiff.mp (hNativeInside (Sum.inr p) (hArrayIndex p hp) hu)
    refine Finset.mem_sdiff.mpr ⟨hb.1, ?_⟩
    intro hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
      have hd := (hSep (hArrayIndex p hp) (hPhysIndex q hq) (by simp)).disjoint_finsetCells
        (Int.natCast_nonneg clearance)
      exact Finset.disjoint_left.mp hd hu hv
    · exact hb.2 hv
  have hA : A.Fits (base \ (physical ∪ lanes)) height := fun p hp => ⟨hHeights p hp, hArrayInside p hp⟩
  have hCharge := stationaryWaiting_projected_charge_zero hP M hM base physical J lane A height
    hLaneSub hLanePair hA hZero
  have hLiteral : index.biUnion (fun p => (box p).finsetCells) = physical ∪ A.footprintSupport := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      cases p with
      | inl p => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩)
      | inr p => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, hPhysIndex p hp, hu⟩
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨Sum.inr p, hArrayIndex p hp, hu⟩
  have hRegion : (base \ lanes) \ index.biUnion (fun p => (box p).finsetCells) =
      base \ ((physical ∪ lanes) ∪ A.footprintSupport) := by
    rw [hLiteral]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hNativeCount : index.card ≤ oldCount := by
    simpa only [index, Finset.card_disjSum] using hCount
  have hTile := fill chart index box owner hN hNativeCount hNest hWidth hClear hSep (hRegion.symm ▸ hCharge)
  rw [hRegion] at hTile
  have hReserved : physical ∪ lanes ⊆ base := Finset.union_subset
    (hPhysicalInside.trans Finset.sdiff_subset) (Finset.biUnion_subset.mpr hLaneInside)
  exact PositiveArrayStage.constantInventory_of_projected_tiling M A base (physical ∪ lanes) start height
    (fun R hR => hM R hR movie) hPeriod hReserved hA hTile

end ContinuousRectangleTilings.ProjectedArray
