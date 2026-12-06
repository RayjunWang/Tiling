import Theorems.RectangleTilingsStationaryUnaryRod
import Theorems.RectangleTilingsReservedContinuingSingleMoveCutoff
import Theorems.RectangleTilingsUnaryPaddedCapGuards
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Select the continuing rods before building the native wrapper. -/

set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniformReservedUnaryParkingSlot_withStationary_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ bound rawBound minWidth pad : ℕ, minimum ≤ minWidth → minWidth + (M : ℕ) ≤ bound →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ axis, 0 < mesh axis) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ axis, mesh axis ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth axis) ≤ gridMesh) ∧
    let growth := C + 2 * gridMesh
    let rim := 3 * gridMesh + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C gridMesh pad depth) (rim + growth)
    let separation := 1 + growth + growth
    ∀ {ι κ σ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (chronology : LiteralMovieChronology start finish M) (hCount : chronology.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chronology hCount arrival minWidth)
      (p : ↥I) (residue : Site 3)
      (active : Finset κ) (physical : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let slot := chronology.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let clip := Sum.elim (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val)) fixedClip
    let own := fun q => (clip q).normal
    let rawRod := fun q => (clip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    clearance ≤ margin → separation ≤ gap →
    (∀ j, ambient.lower j ≤ ambient.upper j) →
    (∀ q ∈ I, (source q).footprint.IsNestedIn ambient) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = ambient.lower n ∨ (source q).footprint.upper n = ambient.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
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
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    physical ⊆ active.biUnion (fun j => (obstacle j).finsetCells) →
    (∀ u ∈ fixed, StationaryUnaryRod ambient (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = ambient.lower n ∨ (fixedClip u).footprint.upper n = ambient.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (separation : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (separation : ℤ)) →
    ∃ window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad,
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (phaseLateralEquiv movie axis (phaseMovieFirstEquiv movie axis)
      (phaseMovieFirstEquiv_spec movie axis) j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh →
      cut ≤ (if b then (R.parked p.val).footprint else (source p.val).footprint).lower j - (depth axis : ℤ) ∨
      (if b then (R.parked p.val).footprint else (source p.val).footprint).upper j + (depth axis : ℤ) ≤ cut) ∧
    ∃ E : ι ⊕ σ → HalfOpenLatticeBox 3,
      (∀ q ∈ live, (rawRod q).IsNestedIn (E q) ∧ (E q).IsNestedIn ambient) ∧
      (∀ q ∈ live, ∀ j, (rawRod q).lower j - (E q).lower j < (growth : ℤ) ∧
        (E q).upper j - (rawRod q).upper j < (growth : ℤ)) ∧
      (∀ q ∈ live, ∀ j ≠ axis,
        (E q).lower j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh ∧
        (E q).upper j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh) ∧
      (∀ q ∈ live, ∀ j, ((E q).lower j = ambient.lower j ∨ (rim : ℤ) ≤ (E q).lower j - ambient.lower j) ∧
        ((E q).upper j = ambient.upper j ∨ (rim : ℤ) ≤ ambient.upper j - (E q).upper j)) ∧
      (∀ q ∈ live, ∀ j ≠ own q,
        (E q).upper j - (E q).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ) ∧
        ambient.lower j + (rim : ℤ) ≤ (E q).lower j ∧ (E q).upper j + (rim : ℤ) ≤ ambient.upper j) ∧
      (∀ q ∈ live,
        (((E q).upper axis ≤ ambient.lower axis ∨ window.start ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ ambient.lower axis ∧ window.start ≤ (E q).upper axis) ∧
        (((E q).upper axis ≤ window.finish ∨ ambient.upper axis ≤ (E q).lower axis) ∨
          (E q).lower axis ≤ window.finish ∧ ambient.upper axis ≤ (E q).upper axis)) ∧
      (∀ q ∈ live, ∃ j ≠ axis, (M : ℤ) ∣ (E q).upper j - (E q).lower j) ∧
      ((live : Set (ι ⊕ σ)).Pairwise fun q u => (E q).SeparatedBy (E u) 1) ∧
      (∀ q ∈ live, (E q).SeparatedBy (source p.val).footprint 1 ∧ (E q).SeparatedBy (R.parked p.val).footprint 1) ∧
      Disjoint physical (live.biUnion fun q => (E q).finsetCells) ∧
      (∀ {ν : Type} (N : Finset ν) (W : ν → HalfOpenLatticeBox 3),
        FixedRunParking.UnaryParkingConnectors.NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
        (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
          (((phaseCapCells ambient axis window.start window.finish ∪ N.biUnion (fun q => (W q).finsetCells)) \ physical) \
            live.biUnion (fun q => (E q).finsetCells)) →
        FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
          ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) := by
  obtain ⟨threshold, hThreshold, select⟩ := hP.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨minimum, C, hMinimum, hC, hCM, select⟩ := select M hM hTM
  refine ⟨minimum, C, hMinimum, hC, hCM, ?_⟩
  intro bound rawBound minWidth pad hMin hBound
  obtain ⟨moveGap, depth, mesh, gridMesh, hMesh, hGrid, hPeriodGrid, hGridBound, select⟩ := select bound rawBound
  refine ⟨moveGap, depth, mesh, gridMesh, hMesh, hGrid, hPeriodGrid, hGridBound, ?_⟩
  intro growth rim clearance separation ι κ σ ambient I source J obstacle gap margin start finish arrival R chronology hCount D p residue
    active physical fixed fixedClip registered slot axis moving live clip own rawRod raw
    hLate hGap hOrder hNest hSize hContactSource hSourceWidth hRawBound hTrans hNormal hNonspan
    hStart hSlot hWindowRoom hSpan hActive hObstacle hCovered hFixed hContactFixed hRegistered hFixedPair hFixedNative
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
  let helper (q : ι ⊕ σ) := continuingHelperAxis (own q) axis
  have hInfo (q : ι ⊕ σ) (hq : q ∈ live) :
      StationaryUnaryRod ambient (clip q) C rawBound clearance := by
    cases q with
    | inl q =>
      have hqI := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      exact R.stationaryUnaryRod_state _ q hqI hLate
        ⟨hNest q hqI, hSize q hqI, hRawBound q hqI, hTrans q hqI, hNormal q hqI, hNonspan q hqI⟩
    | inr q => exact hFixed q (Finset.inr_mem_disjSum.mp hq)
  have hState := R.unary_state_guards (Int.ofNat_le.mpr hGap) hStart hObstacle (FixedRunParking.unaryOrder I p.val)
  have hPair : (live : Set (ι ⊕ σ)).Pairwise fun q u =>
      (rawRod q).SeparatedBy (rawRod u) (separation : ℤ) := by
    intro q hq u hu hne
    cases q with
    | inl q =>
      have hqI := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      cases u with
      | inl u =>
        exact hState.1 hqI (Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hu))
          (fun h => hne (congrArg Sum.inl h))
      | inr u =>
        obtain ⟨hReg, hEq⟩ := hRegistered u (Finset.inr_mem_disjSum.mp hu)
        simpa only [hEq] using hState.2 q hqI (registered u) hReg
    | inr q =>
      have hqF := Finset.inr_mem_disjSum.mp hq
      cases u with
      | inl u =>
        obtain ⟨hReg, hEq⟩ := hRegistered q hqF
        have h := (hState.2 u (Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hu)) (registered q) hReg).symm
        simpa only [hEq] using h
      | inr u => exact hFixedPair hqF (Finset.inr_mem_disjSum.mp hu) (fun h => hne (congrArg Sum.inr h))
  have hSmall : (1 + growth : ℕ) ≤ separation := Nat.le_add_right _ _
  have hTarget (q : ι ⊕ σ) (hq : q ∈ live) :
      (rawRod q).SeparatedBy (source p.val).footprint ((1 + growth : ℕ) : ℤ) ∧
      (rawRod q).SeparatedBy (R.parked p.val).footprint ((1 + growth : ℕ) : ℤ) := by
    have hDown := Int.ofNat_le.mpr hSmall
    cases q with
    | inl q =>
      obtain ⟨hqP, hqI⟩ := Finset.mem_erase.mp (Finset.inl_mem_disjSum.mp hq)
      have he : R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) p.val = source p.val := by
        simp only [FixedRunParking.state, lt_irrefl, if_false]
      have hOld := hState.1 hqI p.property hqP
      change (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.SeparatedBy
        (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) p.val).footprint
        (separation : ℤ) at hOld
      rw [he] at hOld
      exact ⟨hOld.lower_gap hDown,
        (R.unary_destination_guard _ p.property hqI hqP.symm).symm.lower_gap
          (Int.ofNat_le.mpr (hSmall.trans hGap))⟩
    | inr q =>
      obtain ⟨hReg, hEq⟩ := hRegistered q (Finset.inr_mem_disjSum.mp hq)
      have hSrc := (hObstacle p.val p.property (registered q) hReg).symm
      have hDst := (R.clears_obstacles p.val p.property (registered q) hReg).symm
      rw [hEq] at hSrc hDst
      exact ⟨hSrc.lower_gap hDown, hDst.lower_gap (Int.ofNat_le.mpr (hSmall.trans hGap))⟩
  have hContact (q : ι ⊕ σ) (hq : q ∈ live)
      (ht : (rawRod q).lower axis = ambient.lower axis ∨ (rawRod q).upper axis = ambient.upper axis) :
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (rawRod q).upper axis - (rawRod q).lower axis := by
    have hAxis : axis = own q := by
      by_contra hn
      have h := (hInfo q hq).transverse axis hn
      have hPos := Int.ofNat_lt.mpr hClear
      change ambient.lower axis + (clearance : ℤ) ≤ (rawRod q).lower axis ∧
        (rawRod q).upper axis + (clearance : ℤ) ≤ ambient.upper axis at h
      rcases ht with hE | hE <;> omega
    cases q with
    | inl q =>
      have hqI := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      obtain ⟨_, hLo, hHi, _, _⟩ := R.unary_state_literal_geometry (FixedRunParking.unaryOrder I p.val)
        q hqI clearance hLate (hNest q hqI) (hTrans q hqI)
      have hN := (R.unary_state_normalSupport (FixedRunParking.unaryOrder I p.val) q hqI).1
      change axis = (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).normal at hAxis
      rw [hN] at hAxis
      change (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.lower axis =
        ambient.lower axis ∨ (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.upper axis =
        ambient.upper axis at ht
      change ((pad + (M : ℕ) : ℕ) : ℤ) ≤
        (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.upper axis -
        (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint.lower axis
      rw [hAxis, R.unary_state_width]
      rw [hAxis, hLo, hHi] at ht
      exact hContactSource q hqI ht
    | inr q =>
      change axis = (fixedClip q).normal at hAxis
      change (fixedClip q).footprint.lower axis = ambient.lower axis ∨ (fixedClip q).footprint.upper axis = ambient.upper axis at ht
      change ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip q).footprint.upper axis - (fixedClip q).footprint.lower axis
      rw [hAxis] at ht ⊢
      exact hContactFixed q (Finset.inr_mem_disjSum.mp hq) ht
  have hNear (q : ι ⊕ σ) (hq : q ∈ live) :=
    (hInfo q hq).alignment window (C + (M : ℕ)) hClearPad hC (hContact q hq)
  obtain ⟨E, hE, hGrowth, hEGrid, hEWidth, hEPair, hProtect, _, _, close⟩ :=
    build live rawRod own helper (fun q hq => (hInfo q hq).nested)
      (fun q hq => (hInfo q hq).minWidth)
      (fun q _ => (clip q).periodic) (fun q hq => (hInfo q hq).maxWidth)
      (fun q hq => (hInfo q hq).helper axis hClear)
      (fun q hq j _ => (hInfo q hq).nonspanning hClear j)
      (fun q hq j _ =>
        ⟨((hInfo q hq).walls j).1.imp id ((Int.ofNat_le.mpr hClearWall).trans),
          ((hInfo q hq).walls j).2.imp id ((Int.ofNat_le.mpr hClearWall).trans)⟩)
      (fun q hq => (hNear q hq).1) (fun q hq => (hNear q hq).2.1) (fun q hq => (hNear q hq).2.2) hPair hTarget
  have hCap (q : ι ⊕ σ) (hq : q ∈ live) :=
    (hInfo q hq).paddedCaps window (E q) growth rim (hE q hq).1 (hE q hq).2.1
      hClearGrowth hRimGrowth (hContact q hq) (hGrowth q hq)
  have hDis : Disjoint physical (live.biUnion fun q => (E q).finsetCells) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, hi, hOld⟩ := Finset.mem_biUnion.mp (hCovered hu)
    obtain ⟨q, hq, hNew⟩ := Finset.mem_biUnion.mp hv
    have hs : (rawRod q).SeparatedBy (obstacle i) (separation : ℤ) := by
      cases q with
      | inl q => exact hState.2 q (Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)) i (hActive hi)
      | inr q => exact hFixedNative q (Finset.inr_mem_disjSum.mp hq) i hi
    have hBaseGap : (0 : ℤ) + (growth : ℤ) + 0 ≤ (separation : ℤ) := by
      dsimp only [separation]
      push_cast
      omega
    have hd : (E q).SeparatedBy (obstacle i) 0 :=
      (hs.lower_gap hBaseGap).of_bounded_expansions (fun j => ⟨(hGrowth q hq j).1.le, (hGrowth q hq j).2.le⟩)
        (fun _ => by simp)
    exact Finset.disjoint_left.mp (hd.disjoint_finsetCells le_rfl) hNew hOld
  refine ⟨E, (fun q hq => ⟨(hE q hq).1, (hE q hq).2.1⟩), hGrowth,
    (fun q hq j hj => ⟨(hEGrid q hq j hj).1, (hEGrid q hq j hj).2.1⟩), (fun q hq => (hCap q hq).1),
    (fun q hq j hj => ⟨hEWidth q hq j hj, (hCap q hq).2.1 j hj⟩), (fun q hq => (hCap q hq).2.2),
    (fun q hq => ⟨helper q, (continuingHelperAxis_ne (own q) axis).2, (hE q hq).2.2.2.2.2.2⟩),
    hEPair, hProtect, hDis, ?_⟩
  intro ν N W H hFixedClear hWrap
  have hAvoid (q : ι ⊕ σ) (hq : q ∈ live) (v : ν) (hv : v ∈ N) :
      (E q).SeparatedBy (W v) 1 := by
    have hRaw : (rawRod q).SeparatedBy (W v) ((1 + growth : ℕ) : ℤ) := by
      cases q with
      | inl q => exact H.continuing_avoid q (Finset.inl_mem_disjSum.mp hq) v hv
      | inr q => exact hFixedClear q (Finset.inr_mem_disjSum.mp hq) v hv
    have hRaw' : (rawRod q).SeparatedBy (W v) (1 + (growth : ℤ) + 0) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_zero] using hRaw
    exact hRaw'.of_bounded_expansions (fun j => ⟨(hGrowth q hq j).1.le, (hGrowth q hq j).2.le⟩)
      (fun _ => by simp)
  have h := close N W physical H.native H.native_charge H.physical_wrapper H.physical_inside H.physical_charge
    H.native_grid H.source_avoid H.connected H.nonempty hAvoid hDis hWrap
  rw [D.arrivalExact p, D.departingExact p]
  exact h


end ContinuousRectangleTilings
