import Theorems.RectangleTilingsConstructedUnaryParkingSlot
import Theorems.RectangleTilingsReservedContinuingSingleMove
import Theorems.RectangleTilingsUnaryPaddedCapGuards

/-! Select the continuing rods before building the native wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧
    ∀ bound rawBound minWidth pad : ℕ, minimum ≤ minWidth → minWidth + (M : ℕ) ≤ bound →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ axis, 0 < mesh axis) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ axis, mesh axis ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth axis) ≤ gridMesh) ∧
    let growth := C + 2 * gridMesh
    let rim := 3 * gridMesh + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C gridMesh pad depth) (rim + growth)
    let separation := 1 + growth + growth
    ∀ {ι κ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (chronology : LiteralMovieChronology start finish M) (hCount : chronology.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chronology hCount arrival minWidth)
      (p : ↥I) (residue : Site 3)
      (active : Finset κ) (physical : Finset (Site 3)),
    let slot := chronology.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let live := I.erase p.val
    let rawRod := fun q => (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    clearance ≤ margin → separation ≤ gap →
    (∀ j, ambient.lower j ≤ ambient.upper j) →
    (∀ q ∈ I, (source q).footprint.IsNestedIn ambient) →
    (∀ q ∈ I, ∀ j, ((max C (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      (minimum : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (bound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal,
      ambient.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ ambient.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = ambient.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - ambient.lower n) ∧
      ((source q).footprint.upper n = ambient.upper n ∨ (clearance : ℤ) ≤ ambient.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      ambient.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < ambient.upper n) →
    (I : Set ι).Pairwise (fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis)) ≤ slot.width →
    2 * ((pad : ℤ) + (M : ℤ)) < ambient.upper axis - ambient.lower axis →
    (∀ j ≠ axis, (gridMesh : ℤ) ≤ ambient.upper j - ambient.lower j) →
    active ⊆ J →
    (∀ q ∈ I, ∀ j ∈ active, (source q).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    physical ⊆ active.biUnion (fun j => (obstacle j).finsetCells) →
    ∃ window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad,
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (phaseLateralEquiv movie axis (phaseMovieFirstEquiv movie axis)
      (phaseMovieFirstEquiv_spec movie axis) j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh →
      cut ≤ (if b then (R.parked p.val).footprint else (source p.val).footprint).lower j - (depth axis : ℤ) ∨
      (if b then (R.parked p.val).footprint else (source p.val).footprint).upper j + (depth axis : ℤ) ≤ cut) ∧
    ∃ E : ι → HalfOpenLatticeBox 3,
      (∀ q ∈ live, (rawRod q).IsNestedIn (E q) ∧ (E q).IsNestedIn ambient) ∧
      (∀ q ∈ live, ∀ j, (rawRod q).lower j - (E q).lower j < (growth : ℤ) ∧
        (E q).upper j - (rawRod q).upper j < (growth : ℤ)) ∧
      (∀ q ∈ live, ∀ j ≠ axis,
        (E q).lower j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh ∧
        (E q).upper j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh) ∧
      (∀ q ∈ live, ∀ j, ((E q).lower j = ambient.lower j ∨ (rim : ℤ) ≤ (E q).lower j - ambient.lower j) ∧
        ((E q).upper j = ambient.upper j ∨ (rim : ℤ) ≤ ambient.upper j - (E q).upper j)) ∧
      (∀ q ∈ live, ∀ j ≠ (source q).normal,
        (E q).upper j - (E q).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ) ∧
        ambient.lower j + (rim : ℤ) ≤ (E q).lower j ∧ (E q).upper j + (rim : ℤ) ≤ ambient.upper j) ∧
      (∀ q ∈ live,
        (((E q).upper axis ≤ ambient.lower axis ∨ window.start ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ ambient.lower axis ∧ window.start ≤ (E q).upper axis) ∧
        (((E q).upper axis ≤ window.finish ∨ ambient.upper axis ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ window.finish ∧ ambient.upper axis ≤ (E q).upper axis)) ∧
      (∀ q ∈ live, ∃ j ≠ axis, (M : ℤ) ∣ (E q).upper j - (E q).lower j) ∧
      ((live : Set ι).Pairwise fun q u => (E q).SeparatedBy (E u) 1) ∧
      (∀ q ∈ live, (E q).SeparatedBy (source p.val).footprint 1 ∧ (E q).SeparatedBy (R.parked p.val).footprint 1) ∧
      Disjoint physical (live.biUnion fun q => (E q).finsetCells) ∧
      (∀ {ν : Type} (N : Finset ν) (W : ν → HalfOpenLatticeBox 3),
        FixedRunParking.UnaryParkingConnectors.NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
          (((phaseCapCells ambient axis window.start window.finish ∪ N.biUnion (fun q => (W q).finsetCells)) \ physical) \
            live.biUnion (fun q => (E q).finsetCells)) →
        FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) := by
  obtain ⟨threshold, hThreshold, select⟩ := hP.exists_constructedPositiveSingleMove_withReservedContinuing_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨minimum, C, hMinimum, hC, select⟩ := select M hM hTM
  refine ⟨minimum, C, hMinimum, hC, ?_⟩
  intro bound rawBound minWidth pad hMin hBound
  obtain ⟨moveGap, depth, mesh, gridMesh, hMesh, hGrid, hPeriodGrid, hGridBound, select⟩ := select bound rawBound
  refine ⟨moveGap, depth, mesh, gridMesh, hMesh, hGrid, hPeriodGrid, hGridBound, ?_⟩
  intro growth rim clearance separation ι κ ambient I source J obstacle gap margin start finish arrival R chronology hCount D p residue
    active physical slot axis live rawRod raw hLate hGap hOrder hNest hSize hSourceWidth hRawBound hTrans hNormal hNonspan
    hStart hSlot hWindowRoom hSpan hActive hObstacle hCovered
  have hk : FixedRunParking.unaryOrder I p.val < chronology.count := hCount.symm ▸ FixedRunParking.unaryOrder_lt p.property
  have hSlotPeriod : (M : ℕ) ∣ slot.width := chronology.cell_width_dvd hk
  have hHeightC : C ≤ slot.width := (Nat.le_max_left _ _).trans hSlot
  have hHeightMesh : mesh axis ≤ slot.width := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hSlot)
  have hBefore : minimum ≤ D.before p ∧ D.before p ≤ bound :=
    ⟨hMin.trans (D.widths p).1, (D.widths p).2.1.le.trans hBound⟩
  have hAfter : minimum ≤ D.after p ∧ D.after p ≤ bound :=
    ⟨hMin.trans (D.widths p).2.2.1, (D.widths p).2.2.2.1.le.trans hBound⟩
  have hTime : D.before p + D.after p + moveGap axis ≤ slot.width := by
    have hb := (D.widths p).2.1
    have ha := (D.widths p).2.2.2.1
    have hh := (Nat.le_max_right (mesh axis) _).trans ((Nat.le_max_right C _).trans hSlot)
    omega
  obtain ⟨hBasePos, hBaseWall, hBasePad, hBaseGrowth, hBaseDepth⟩ := unarySlotSourceClearance_bounds M C gridMesh pad depth
  have hBase : unarySlotSourceClearance M C gridMesh pad depth ≤ clearance := le_max_left _ _
  have hClear := hBasePos.trans_le hBase
  have hClearWall := hBaseWall.trans hBase
  have hClearPad := hBasePad.trans hBase
  have hClearGrowth := hBaseGrowth.trans hBase
  have hDepth (i : Fin 3) := (hBaseDepth i).trans hBase
  have hRimGrowth : rim + growth ≤ clearance := le_max_right _ _
  have hClearNormal : pad + (M : ℕ) ≤ clearance := by omega
  obtain ⟨window⟩ := SelectedLiteralPhaseWindow.exists_of_room ambient (source p.val).phaseGroup pad hWindowRoom
  have hMargin (j : Fin 3) (hj : j ≠ (source p.val).normal) :
      ambient.lower j + (depth axis : ℤ) ≤ (source p.val).footprint.lower j ∧
      (source p.val).footprint.upper j + (depth axis : ℤ) ≤ ambient.upper j := by
    have h := hTrans p.val p.property j hj
    have hd := Int.ofNat_le.mpr (hDepth axis)
    omega
  have hMoved (j : Fin 3) (hj : j ≠ (source p.val).normal) :
      ambient.lower j + (depth axis : ℤ) ≤ ((source p.val).footprint.translate (R.shift p.val)).lower j ∧
      ((source p.val).footprint.translate (R.shift p.val)).upper j + (depth axis : ℤ) ≤ ambient.upper j := by
    have h := R.transverse_margin p.val p.property j hj
    have hd := Int.ofNat_le.mpr ((hDepth axis).trans hLate)
    change ambient.lower j + (margin : ℤ) ≤ ((source p.val).footprint.translate (R.shift p.val)).lower j ∧
      ((source p.val).footprint.translate (R.shift p.val)).upper j + (margin : ℤ) ≤ ambient.upper j at h
    omega
  have hWallSource : (source p.val).NormalWallMargins (extrudedBox movie slot.lower slot.width ambient) (pad + (M : ℕ)) := by
    have hn := hNormal p.val p.property
    have hl := Int.ofNat_le.mpr hClearNormal
    simp only [PeriodicMovieClip.NormalWallMargins, PeriodicMovieClip.normalLength_cast, add_sub_cancel,
      PeriodicMovieClip.axis, PeriodicMovieClip.normalStart, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact ⟨hn.1.imp id (hl.trans), hn.2.imp id (hl.trans)⟩
  have hWall (b : Bool) :
      (if b then ((source p.val).translateFootprint (R.shift p.val)).atFace
        (slot.lower + (slot.width : ℤ) - (D.after p : ℤ)) (D.after p)
      else (source p.val).atFace slot.lower (D.before p)).NormalWallMargins
        (extrudedBox movie slot.lower slot.width ambient) (pad + (M : ℕ)) := by
    cases b
    · exact hWallSource
    · apply (PeriodicMovieClip.normalWallMargins_congr _ _ (C := (R.parked p.val)) (D := source p.val)
        rfl (R.normalSupport p.val p.property).1 (R.normalSupport p.val p.property).2).mpr hWallSource
  have hSourceNest (b : Bool) :
      (if b then (source p.val).footprint.translate (R.shift p.val) else (source p.val).footprint).IsNestedIn ambient := by
    cases b
    · exact hNest p.val p.property
    · exact R.nested p.val p.property
  obtain ⟨planePhase, basePhase, hBase, hBasePhase, hAvoid, build⟩ := select ambient window slot.lower slot.width (source p.val)
    (R.shift p.val) (D.before p) (D.after p) residue hHeightC hHeightMesh hSlotPeriod hOrder rfl
    (R.shift_periodic p.val p.property) (R.normal_fixed p.val p.property) (D.pairPeriod p) hTime hBefore hAfter
    (hSourceWidth p.val p.property) hMargin hMoved hSourceNest hWall hSpan
  refine ⟨window, planePhase, basePhase, hBase, hBasePhase, hAvoid, ?_⟩
  let own := fun q => (source q).normal
  let helper : ι → Fin 3 := fun q => if 0 ≠ own q ∧ 0 ≠ axis then 0 else if 1 ≠ own q ∧ 1 ≠ axis then 1 else 2
  have hRod := R.unary_continuingRodLayout p.property window C rawBound (C + (M : ℕ)) clearance separation
    hClearPad hClear hLate hGap hNest
    (fun q hq j => (Int.ofNat_le.mpr (Nat.le_max_left C _)).trans (hSize q hq j)) hRawBound
    (fun q hq => (Int.ofNat_le.mpr (Nat.le_max_right C _)).trans (hSize q hq axis))
    hTrans hNormal hNonspan hStart active hActive hObstacle
  obtain ⟨hRawNest, hRawMin, hOwn, hRawSmall, hHelper, hRawNS, hRawWall, hMeet, hLower, hUpper,
    hPair, hTarget, _⟩ := hRod
  have hWallRaw (q : ι) (hq : q ∈ live) (j : Fin 3) (hj : j ≠ axis) :
      ((rawRod q).lower j = ambient.lower j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ (rawRod q).lower j - ambient.lower j) ∧
      ((rawRod q).upper j = ambient.upper j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ ambient.upper j - (rawRod q).upper j) := by
    have hw := hRawWall q hq j hj
    have hc := Int.ofNat_le.mpr hClearWall
    exact ⟨hw.1.imp id hc.trans, hw.2.imp id hc.trans⟩
  have hTarget' (q : ι) (hq : q ∈ live) :
      (rawRod q).SeparatedBy (source p.val).footprint ((1 + growth : ℕ) : ℤ) ∧
      (rawRod q).SeparatedBy ((source p.val).footprint.translate (R.shift p.val)) ((1 + growth : ℕ) : ℤ) := by
    exact ⟨(hTarget q hq).1.lower_gap (Int.ofNat_le.mpr (by dsimp only [separation]; omega)),
      (hTarget q hq).2.lower_gap (Int.ofNat_le.mpr (by dsimp only [separation]; omega))⟩
  obtain ⟨E, hE, hGrowth, hEGrid, hEWidth, hEPair, hProtect, _, _, close⟩ :=
    build live rawRod own helper hRawNest hRawMin hOwn hRawSmall hHelper hRawNS hWallRaw hMeet hLower hUpper hPair hTarget'
  have hCap (q : ι) (hq : q ∈ live) := by
    have hqI := (Finset.mem_erase.mp hq).2
    obtain ⟨_, hLo, hHi, _, hTrans⟩ := R.unary_state_literal_geometry (FixedRunParking.unaryOrder I p.val) q hqI
      clearance hLate (hNest q hqI) (hTrans q hqI)
    have hLower := (hNormal q hqI).1
    have hUpper := (hNormal q hqI).2
    have hAxisWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (rawRod q).upper axis - (rawRod q).lower axis := by
      rw [R.unary_state_width (FixedRunParking.unaryOrder I p.val) q]
      exact (Int.ofNat_le.mpr (Nat.le_max_right C _)).trans (hSize q hqI axis)
    exact window.paddedContinuingCaps_of_wallClearance (rawRod q) (E q) (own q) growth rim clearance
      (hRawNest q hq) (hE q hq).1 (hE q hq).2.1 hClearGrowth hRimGrowth hAxisWidth (hGrowth q hq) hTrans
      (by rw [hLo]; exact hLower) (by rw [hHi]; exact hUpper)
  have hDis : Disjoint physical (live.biUnion fun q => (E q).finsetCells) :=
    R.unary_padded_disjoint_physical p.val E growth (by dsimp only [separation] at hGap; omega)
      active hActive (fun q hq j hj => (hObstacle q hq j hj).lower_gap
        (Int.ofNat_le.mpr (by dsimp only [separation]; omega))) hGrowth physical hCovered
  refine ⟨E, (fun q hq => ⟨(hE q hq).1, (hE q hq).2.1⟩), hGrowth,
    (fun q hq j hj => ⟨(hEGrid q hq j hj).1, (hEGrid q hq j hj).2.1⟩), (fun q hq => (hCap q hq).1),
    (fun q hq j hj => ⟨hEWidth q hq j hj, (hCap q hq).2.1 j hj⟩), (fun q hq => (hCap q hq).2.2),
    (fun q hq => ⟨helper q, (hHelper q hq).2.1, (hE q hq).2.2.2.2.2.2⟩), hEPair,
    hProtect, hDis, ?_⟩
  intro ν N W H hWrap
  have hAvoid (q : ι) (hq : q ∈ live) (v : ν) (hv : v ∈ N) :
      (E q).SeparatedBy (W v) 1 := by
    have hRaw : (rawRod q).SeparatedBy (W v) (1 + (growth : ℤ) + 0) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_zero] using H.continuing_avoid q hq v hv
    exact hRaw.of_bounded_expansions (fun j => ⟨(hGrowth q hq j).1.le, (hGrowth q hq j).2.le⟩)
      (fun _ => by simp)
  have h := close N W physical H.native H.native_charge H.physical_wrapper H.physical_inside H.physical_charge
    H.native_grid H.source_avoid H.connected H.nonempty hAvoid hDis hWrap
  rw [D.arrivalExact p, D.departingExact p]
  exact h

end ContinuousRectangleTilings
