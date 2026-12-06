import Theorems.RectangleTilingsWaitingChartOwnership
import Theorems.RectangleTilingsParkedWaitingAssembly

/-! Positive waiting with chart ownership constructed from actual boxes
and the literal fixed array boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical
open ProjectedRodExterior

variable {P : Finset (Box 4)}

/-- Select all numerical room thresholds before positions, and construct
the actual chart and every owner from the bounded physical/array boxes.
The stage keeps the original array keys at both boundaries. The parked
lanes may have arbitrarily long normal sides. -/
theorem exists_uniform_constructedMixedWaiting_four (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ nativeCount laneCount oldBound : ℕ,
    ∃ C : ℕ, 0 < C ∧
    ∀ {ι κ : Type} (B : HalfOpenLatticeBox 3) (I : Finset ι)
      (physicalBox : ι → HalfOpenLatticeBox 3) (J : Finset κ)
      (lane : κ → PeriodicMovieClip M movie) (scale : ℕ) (A : ArrayBoundary P movie scale),
    let physical := I.biUnion fun p => (physicalBox p).finsetCells
    let lanes := J.biUnion fun q => (lane q).footprint.finsetCells
    let index := I.disjSum A.carriers
    let box := Sum.elim physicalBox (fun p => arrayFootprint movie (A.atom p) scale)
    I.card + A.carriers.card ≤ nativeCount → J.card ≤ laneCount →
    (∀ j, ((oldBound + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ index, (box p).IsNestedIn B) →
    (∀ p ∈ index, ∀ j, (minimum : ℤ) ≤ (box p).upper j - (box p).lower j ∧
      (box p).upper j - (box p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ index, ∀ j, (box p).lower j = B.lower j ∨ (C : ℤ) ≤ (box p).lower j - B.lower j) →
    (∀ p ∈ index, ∀ j, (box p).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (box p).upper j) →
    ((index : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) (6 * (C : ℤ) + 1)) →
    (∀ q ∈ J, (lane q).footprint.IsNestedIn B) →
    (∀ q ∈ J, ∀ j, (C : ℤ) ≤ (lane q).footprint.upper j - (lane q).footprint.lower j) →
    (∀ q ∈ J, NonspanningTwo B (lane q).footprint) →
    (∀ q ∈ J, ∀ j, (lane q).footprint.lower j = B.lower j ∨
      4 * (C : ℤ) ≤ (lane q).footprint.lower j - B.lower j) →
    (∀ q ∈ J, ∀ j, (lane q).footprint.upper j = B.upper j ∨
      4 * (C : ℤ) ≤ B.upper j - (lane q).footprint.upper j) →
    ((J : Set κ).Pairwise fun q r => (lane q).footprint.SeparatedBy (lane r).footprint (6 * (C : ℤ) + 1)) →
    (∀ q ∈ J, ∀ p ∈ index, (lane q).footprint.SeparatedBy (box p) (6 * (C : ℤ) + 1)) →
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (start : ℤ) (height : ℕ), (M : ℕ) ∣ height → (∀ p ∈ A.carriers, A.height p ≤ height) →
      PositiveArrayStage B.finsetCells A A
        (extrudedRegion movie start height (physical ∪ lanes)) start height := by
  obtain ⟨D, hD, fill⟩ := exists_uniform_mixedStationaryWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMinimum, fun nativeCount laneCount oldBound => ?_⟩
  let N := waitingExteriorCount nativeCount laneCount + nativeCount
  obtain ⟨fat, clearance, hFat, hClearance, fill⟩ := fill N nativeCount oldBound
  let C := waitingRoomScale nativeCount laneCount fat clearance
  have hCB := waitingRoomScale_bounds nativeCount laneCount fat clearance
  refine ⟨C, hCB.1, ?_⟩
  intro ι κ B I physicalBox J lane scale A physical lanes index box hCount hJ hB hNest hWidth
    hLower hUpper hSep hLaneNest hLaneWidth hLaneNonspan hLaneLower hLaneUpper hLaneSep hLaneClear
    hZero start height hPeriod hHeights
  let native : Type := ↥index
  let port (p : native) := box p.val
  have hNC : Fintype.card native ≤ nativeCount := by
    simpa only [native, Fintype.card_coe, index, Finset.card_disjSum] using hCount
  have hCountBound : waitingExteriorCount (Fintype.card native) J.card ≤
      waitingExteriorCount nativeCount laneCount := waitingExteriorCount_mono hNC hJ
  have hRoomWide : waitingExteriorCount (Fintype.card native) J.card * fat < C :=
    (Nat.mul_le_mul_right fat hCountBound).trans_lt hCB.2.2.1
  obtain ⟨room, G, chart, hChartCount, selectedOwner, _, hCell, hOwnerNest, hOwnerClear⟩ :=
    exists_waitingChart_owners_of_raw_boxes fat clearance C oldBound hFat hCB.1 hCB.2.1
      B port J (fun q => (lane q).footprint) hRoomWide hCB.2.2.2 hB
      (fun p => hNest p.val p.property)
      (fun p j => by
        change (box p.val).lower j < (box p.val).upper j
        have h := (hWidth p.val p.property j).1
        have hm : (0 : ℤ) < minimum := Int.natCast_pos.mpr hMinimum
        omega)
      (fun p j => (hWidth p.val p.property j).2)
      (fun p j => hLower p.val p.property j) (fun p j => hUpper p.val p.property j)
      (fun p q hpq => hSep p.property q.property (fun he => hpq (Subtype.ext he)))
      hLaneNest hLaneWidth hLaneNonspan hLaneLower hLaneUpper hLaneSep
      (fun q hq p => hLaneClear q hq p.val p.property)
  let totalOwner (p : ι ⊕ ArrayCarrier P) : Fin chart.count :=
    if hp : p ∈ index then selectedOwner ⟨p, hp⟩ else chart.root
  let physicalOwner (p : ι) := totalOwner (Sum.inl p)
  let arrayOwner (p : ArrayCarrier P) := totalOwner (Sum.inr p)
  have hOwnerEq (p : ι ⊕ ArrayCarrier P) (hp : p ∈ index) :
      Sum.elim physicalOwner arrayOwner p = selectedOwner ⟨p, hp⟩ := by
    cases p <;> simp only [physicalOwner, arrayOwner, Sum.elim_inl, Sum.elim_inr,
      totalOwner, dif_pos hp]
  have hChartN : chart.count ≤ N := hChartCount.trans (Nat.add_le_add hCountBound hNC)
  apply fill B.finsetCells I physicalBox J lane scale A chart physicalOwner arrayOwner
    hChartN hCount (fun q hq => (hLaneNest q hq).finsetCells_subset)
    (fun q hq r hr hqr => (hLaneSep hq hr hqr).disjoint_finsetCells (by omega))
    (fun p hp => by rw [hOwnerEq p hp]; exact hOwnerNest ⟨p, hp⟩)
    hWidth
    (fun p hp => by rw [hOwnerEq p hp]; exact hOwnerClear ⟨p, hp⟩)
    (fun p hp q hq hpq => ?_) hZero start height hPeriod hHeights
  change (box p).SeparatedBy (box q) (clearance : ℤ)
  obtain ⟨j, hs | hs⟩ := hSep hp hq hpq
  · exact ⟨j, Or.inl (by
      have hc' : (clearance : ℤ) ≤ C := Int.ofNat_le.mpr hCB.2.2.2
      omega)⟩
  · exact ⟨j, Or.inr (by
      have hc' : (clearance : ℤ) ≤ C := Int.ofNat_le.mpr hCB.2.2.2
      omega)⟩

end ContinuousRectangleTilings.ProjectedArray
