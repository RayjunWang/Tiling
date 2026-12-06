import Theorems.RectangleTilingsReservedGroupedUnaryPhase
import Theorems.RectangleTilingsUnaryRawForeignGuards
import Theorems.RectangleTilingsUniformPhaseScaleFloors

/-! Select the phased window and actual continuing boxes, build their
positive projected spine, and then execute the literal unary stage. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_groupedUnaryProcessor_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie A I source J obstacle gap margin)
      (chron : LiteralMovieChronology start finish M) (hCount : chron.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chron hCount arrival minWidth)
      (p : ↥I) (residue : Site 3) (active : Finset κ) (physical : Finset (Site 3)),
    let slot := chron.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let live := I.erase p.val
    let rawRod := fun q => (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val) q).footprint
    let grouped := active.biUnion (fun i => (obstacle i).finsetCells)
    clearance ≤ margin → srcGap ≤ (gap : ℤ) →
    (∀ j, A.lower j ≤ A.upper j) →
    I.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, (source q).footprint.IsNestedIn A) →
    (∀ q ∈ I, ∀ j, ((max C (pad + (M : ℕ)) : ℕ) : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, A.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ A.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - A.lower n) ∧
      ((source q).footprint.upper n = A.upper n ∨ (clearance : ℤ) ≤ A.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      A.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < A.upper n) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint srcGap) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) srcGap) →
    need axis ≤ slot.width →
    (height + 2 * ((pad : ℤ) + (M : ℤ))) ≤ A.upper axis - A.lower axis →
    (∀ j ≠ axis, max width (fine : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ guard ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ guard ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) guard) →
    physical ⊆ grouped →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (grouped \ physical) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width
      (A.finsetCells \ (physical ∪ live.biUnion (fun q => (rawRod q).finsetCells))) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  obtain ⟨D₁, hD₁, initMove⟩ := hP.exists_uniformReservedUnaryParkingSlot_four movie
  obtain ⟨D₂, _, initPhase⟩ := hP.exists_uniformPhaseSpines_four movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨minPort, C, hPort, hC, initMove⟩ := initMove M hM ((le_max_left _ _).trans hD)
  obtain ⟨minPhysical, hPhys, initPhase⟩ := initPhase M hM ((le_max_right _ _).trans hD)
  refine ⟨minPort, minPhysical, C, hPort, hPhys, hC, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, initPhase⟩ := initPhase a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  let bound := max fineMin (max rawBound (minWidth + (M : ℕ)))
  have hBound : minWidth + (M : ℕ) ≤ bound := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨moveGap, depth, mesh, gm, _, hgm, hgmM, hgmFloor, reserve⟩ :=
    initMove bound rawBound minWidth pad hMin hBound
  let fine : ℕ+ := ⟨gm, hgm⟩
  have hFineFloor : fineMin ≤ (fine : ℕ) :=
    fineMinimum_le_sharedGrid fineMin bound M gm depth (le_max_left _ _) (fun axis => (hgmFloor axis).2)
  refine ⟨moveGap, depth, mesh, fine, hgmM, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  let rodBound := rawBound + growth + growth
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ :=
    initPhase fine physicalBound rodBound (pad + (M : ℕ)) nativeCount (sourceCount + 2) (1 + growth) hFineFloor hgmM
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ A I source J obstacle gap margin start finish arrival R chron hCount D p residue active physical
    slot axis live rawRod grouped hClearance hGap hOrder hSourceCount hNativeCount hActive
    hSourceNest hSourceSize hSourceWidth hSourceWalls hNormal hNonspan hSourcePair hSourceOld
    hSlot hHeightRoom hWidthRoom hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero
  have hSep : (separation : ℤ) ≤ srcGap := le_max_right _ _
  have hSG : guard + (growth : ℤ) ≤ srcGap := le_max_left _ _
  have hNatGap : separation ≤ gap := Int.ofNat_le.mp (hSep.trans hGap)
  have hPair : (I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ) :=
    fun {_} hp {_} hq hn => (hSourcePair hp hq hn).weaken_gap hSep
  have hObstacle : ∀ q ∈ I, ∀ i ∈ active, (source q).footprint.SeparatedBy (obstacle i) (separation : ℤ) :=
    fun q hq i hi => (hSourceOld q hq i (hActive hi)).weaken_gap hSep
  have hWindowRoom : 2 * ((pad : ℤ) + (M : ℤ)) < A.upper axis - A.lower axis := by
    omega
  have hWindowFine (j : Fin 3) (hj : j ≠ axis) : (gm : ℤ) ≤ A.upper j - A.lower j :=
    (le_max_right _ _).trans (hWidthRoom j hj)
  have hRawBound : rawBound ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨window, _, basePhase, _, _, _, E, hE, hExpansion, hGrid, _, hSizes, hShape, hPeriod,
    hEPair, _, _, close⟩ :=
    reserve R chron hCount D p residue active physical hClearance hNatGap hOrder
      hSourceNest hSourceSize
      (fun q hq j hj => ⟨(hSourceWidth q hq j hj).1,
        (hSourceWidth q hq j hj).2.trans (Int.ofNat_le.mpr hRawBound)⟩)
      (fun q hq j hj => (hSourceWidth q hq j hj).2)
      hSourceWalls hNormal hNonspan hPair hSlot hWindowRoom hWindowFine hActive hObstacle hPhysical
  let helper : ι → Fin 3 := fun q => if hq : q ∈ live then Classical.choose (hPeriod q hq) else 0
  have hHelper (q : ι) (hq : q ∈ live) : helper q ≠ axis ∧
      (M : ℤ) ∣ (E q).upper (helper q) - (E q).lower (helper q) := by
    simpa only [helper, dif_pos hq] using Classical.choose_spec (hPeriod q hq)
  let endBox := fun b : Bool => if b then (R.parked p.val).footprint else (source p.val).footprint
  let e := phaseNativeCoordinates movie axis
  let boxes : ↥active → HalfOpenLatticeBox 3 := fun i => obstacle i.val
  have hGrouped : (Finset.univ.biUnion (fun i => (boxes i).finsetCells)) = grouped := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, grouped]
    exact ⟨fun ⟨i, hu⟩ => ⟨i.val, i.property, hu⟩, fun ⟨i, hi, hu⟩ => ⟨⟨i, hi⟩, hu⟩⟩
  have hGroupedIn : grouped ⊆ A.finsetCells := by
    intro u hu
    obtain ⟨i, hi, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hNativeNest i hi).finsetCells_subset hu
  obtain ⟨hOldE, hOldEnd⟩ := R.unary_raw_foreign_guards p E active hActive growth guard (hSG.trans hGap)
    (fun {_} hp {_} hq hn => (hSourcePair hp hq hn).weaken_gap hSG)
    (fun q hq i hi => (hSourceOld q hq i hi).weaken_gap hSG) hExpansion
  have hEndNest (b : Bool) : (endBox b).IsNestedIn A := by
    cases b
    · exact hSourceNest p.val p.property
    · exact R.nested p.val p.property
  have hEndWidth (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      (endBox b).upper j - (endBox b).lower j ≤ (rodBound : ℤ) := by
    have hl : (rawBound : ℤ) ≤ rodBound := by dsimp only [rodBound]; push_cast; omega
    have hh := ((hSourceWidth p.val p.property j hj).2).trans hl
    cases b
    · exact hh
    · change (R.parked p.val).footprint.upper j - (R.parked p.val).footprint.lower j ≤ _
      rw [R.parked_width]
      exact hh
  have hRim : rim ≤ clearance := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hEndWalls (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      A.lower j + (rim : ℤ) ≤ (endBox b).lower j ∧ (endBox b).upper j + (rim : ℤ) ≤ A.upper j := by
    cases b
    · have hh := hSourceWalls p.val p.property j hj
      have hl := Int.ofNat_le.mpr hRim
      exact ⟨(add_le_add_right hl _).trans hh.1, (add_le_add_right hl _).trans hh.2⟩
    · have hh := R.transverse_margin p.val p.property j hj
      have hl := Int.ofNat_le.mpr (hRim.trans hClearance)
      exact ⟨(add_le_add_right hl _).trans hh.1, (add_le_add_right hl _).trans hh.2⟩
  have hAway : Disjoint (live.biUnion fun q => (E q).finsetCells) grouped := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp ((hOldE i hi q hq).disjoint_finsetCells hGuard.le) hv hu
  have hPhaseSpan : height ≤ window.finish - window.start := by
    have hL := window.lowerDepth
    have hU := window.upperDepth
    change window.start - A.lower axis < _ at hL
    change A.upper axis - window.finish < _ at hU
    push_cast at hL hU
    omega
  have hSpineInput := projectedPhaseInputs_of_unaryForeign A boxes live E endBox axis e
    (phaseNativeCoordinates_zero movie axis) (fun q => (source q).normal) helper window.start window.finish
    basePhase M gm minPhysical physicalBound rodBound (1 + growth) guard width height hOrder
    window.startInside window.finishInside (window.finishPhase.trans window.startPhase.symm) hPhaseSpan
    (fun j hj => (le_max_left _ _).trans (hWidthRoom j hj))
    (fun i => hNativeNest i.val i.property) (fun i => hNativeSize i.val i.property)
    (fun i => hNativeWalls i.val i.property)
    (fun {i j} hij => hNativePair i.property j.property (fun he => hij (Subtype.ext he)))
    (fun i q hq => hOldE i.val i.property q hq) (fun i b => hOldEnd i.val i.property b)
    (fun q hq => (hE q hq).2) hEndNest
    (fun q hq j hj => (hSizes q hq j hj).1) hEndWidth
    (fun q hq j hj => (hSizes q hq j hj).2) hEndWalls hHelper hEPair hGrid hShape
  have hBoxCount : Fintype.card ↥active ≤ nativeCount := by simpa only [Fintype.card_coe] using hNativeCount
  have hRodCount : live.card + 2 ≤ sourceCount + 2 :=
    Nat.add_le_add_right ((Finset.card_le_card (Finset.erase_subset _ _)).trans hSourceCount) _
  have hSlotPos : 0 < slot.width := hC.trans_le ((le_max_left _ _).trans hSlot)
  exact FixedRunParking.UnaryParkingConnectors.tile_reserved_grouped_phase hP hM D p window gm growth
    minPhysical capMin physicalBound rodBound nativeCount (sourceCount + 2) guard width height
    basePhase physical boxes E helper (solve axis) hSpineInput hBoxCount hRodCount hPad
    (hGrouped.symm ▸ hPhysical) (hGrouped.symm ▸ hGroupedIn) (hGrouped.symm ▸ hAway)
    (hGrouped.symm ▸ hPatch) hZero hSlotPos (fun q hq => (hE q hq).1) close

end ContinuousRectangleTilings

