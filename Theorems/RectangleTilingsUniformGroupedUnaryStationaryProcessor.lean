import Theorems.RectangleTilingsReservedGroupedUnaryPhase
import Theorems.RectangleTilingsUnaryRawForeignGuards
import Theorems.RectangleTilingsUniformPhaseScaleFloors
import Theorems.RectangleTilingsReservedUnaryStationarySlot
import Theorems.RectangleTilingsPositiveSpineStationaryUnary

/-! Select the phased window and actual continuing boxes, build their
positive projected spine, and then execute the literal unary stage. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_groupedUnaryProcessor_withStationary_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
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
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish arrival : ℤ}
      (R : FixedRunParking M movie A I source J obstacle gap margin)
      (chron : LiteralMovieChronology start finish M) (hCount : chron.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chron hCount arrival minWidth)
      (p : ↥I) (residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let slot := chron.cell (FixedRunParking.unaryOrder I p.val)
    let axis := (source p.val).normal
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let activeClip := Sum.elim (R.state (FixedRunParking.unaryOrder I) (FixedRunParking.unaryOrder I p.val)) fixedClip
    let rawRod := fun q => (activeClip q).footprint
    let grouped := active.biUnion (fun i => (obstacle i).finsetCells)
    clearance ≤ margin → srcGap ≤ (gap : ℤ) →
    (∀ j, A.lower j ≤ A.upper j) →
    I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, (source q).footprint.IsNestedIn A) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (source q).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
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
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = A.lower n ∨ (fixedClip u).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint srcGap) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) srcGap) →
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
  obtain ⟨D₁, hD₁, initMove⟩ := hP.exists_uniformReservedUnaryParkingSlot_withStationary_four movie
  obtain ⟨D₂, _, initPhase⟩ := hP.exists_uniformPhaseSpines_four movie
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨minPort, C, hPort, hC, hCM, initMove⟩ := initMove M hM ((le_max_left _ _).trans hD)
  obtain ⟨minPhysical, hPhys, initPhase⟩ := initPhase M hM ((le_max_right _ _).trans hD)
  refine ⟨minPort, minPhysical, C, hPort, hPhys, hC, hCM, ?_⟩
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
  intro srcGap ι κ σ A I source J obstacle gap margin start finish arrival R chron hCount D p residue active physical fixed fixedClip registered
    slot axis moving live activeClip rawRod grouped hClearance hGap hOrder hSourceCount hNativeCount hActive
    hSourceNest hSourceSize hContactSource hSourceWidth hSourceWalls hNormal hNonspan hSourcePair hSourceOld
    hFixed hContactFixed hRegistered hFixedPair hFixedNative hSlot hHeightRoom hWidthRoom hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero
  have hSep : (separation : ℤ) ≤ srcGap := le_max_right _ _
  have hSG : guard + (growth : ℤ) ≤ srcGap := le_max_left _ _
  have hNatGap : separation ≤ gap := Int.ofNat_le.mp (hSep.trans hGap)
  have hObstacle : ∀ q ∈ I, ∀ i ∈ J, (source q).footprint.SeparatedBy (obstacle i) (separation : ℤ) :=
    fun q hq i hi => (hSourceOld q hq i hi).weaken_gap hSep
  have hWindowRoom : 2 * ((pad : ℤ) + (M : ℤ)) < A.upper axis - A.lower axis := by
    omega
  have hWindowFine (j : Fin 3) (hj : j ≠ axis) : (gm : ℤ) ≤ A.upper j - A.lower j :=
    (le_max_right _ _).trans (hWidthRoom j hj)
  have hRawBound : rawBound ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨window, _, basePhase, _, _, _, E, hE, hExpansion, hGrid, _, hSizes, hShape, hPeriod,
    hEPair, _, _, close⟩ :=
    reserve R chron hCount D p residue active physical fixed fixedClip registered hClearance hNatGap hOrder
      hSourceNest hSourceSize hContactSource
      (fun q hq j hj => ⟨(hSourceWidth q hq j hj).1,
        (hSourceWidth q hq j hj).2.trans (Int.ofNat_le.mpr hRawBound)⟩)
      (fun q hq j hj => (hSourceWidth q hq j hj).2)
      hSourceWalls hNormal hNonspan hSourcePair hSlot hWindowRoom hWindowFine hActive hObstacle hPhysical hFixed hContactFixed hRegistered
      (fun {_} hu {_} hv hn => (hFixedPair hu hv hn).weaken_gap hSep)
      (fun u hu i hi => (hFixedNative u hu i hi).weaken_gap hSep)
  let helper : ι ⊕ σ → Fin 3 := fun q => if hq : q ∈ live then Classical.choose (hPeriod q hq) else 0
  have hHelper (q : ι ⊕ σ) (hq : q ∈ live) : helper q ≠ axis ∧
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
  have hGuardLe : guard ≤ guard + (growth : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hOldEnd (i : κ) (hi : i ∈ active) (b : Bool) : (obstacle i).SeparatedBy (endBox b) guard := by
    cases b
    · exact (hSourceOld p.val p.property i (hActive hi)).symm.weaken_gap (hGuardLe.trans hSG)
    · exact (R.clears_obstacles p.val p.property i (hActive hi)).symm.weaken_gap (hGuardLe.trans (hSG.trans hGap))
  have hOldE (i : κ) (hi : i ∈ active) (q : ι ⊕ σ) (hq : q ∈ live) :
      (obstacle i).SeparatedBy (E q) guard := by
    cases q with
    | inl q =>
      have hqI : q ∈ I := Finset.mem_of_mem_erase (Finset.inl_mem_disjSum.mp hq)
      have h : (rawRod (.inl q)).SeparatedBy (obstacle i) (guard + (growth : ℤ)) := by
        by_cases hk : FixedRunParking.unaryOrder I q < FixedRunParking.unaryOrder I p.val
        · simpa only [rawRod, activeClip, Sum.elim_inl, FixedRunParking.state, if_pos hk] using
            (R.clears_obstacles q hqI i (hActive hi)).weaken_gap (hSG.trans hGap)
        · simpa only [rawRod, activeClip, Sum.elim_inl, FixedRunParking.state, if_neg hk] using
            (hSourceOld q hqI i (hActive hi)).weaken_gap hSG
      apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (growth : ℤ))
        (by simpa only [add_zero] using h.symm) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
      exact fun j => ⟨(hExpansion (.inl q) hq j).1.le, (hExpansion (.inl q) hq j).2.le⟩
    | inr q =>
      have h := ((hFixedNative q (Finset.inr_mem_disjSum.mp hq) i hi).weaken_gap hSG).symm
      apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := 0) (budgetC := (growth : ℤ))
        (by simpa only [add_zero] using h) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
      exact fun j => ⟨(hExpansion (.inr q) hq j).1.le, (hExpansion (.inr q) hq j).2.le⟩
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
    (phaseNativeCoordinates_zero movie axis) (fun q => (activeClip q).normal) helper window.start window.finish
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
  have hRodCount : live.card + 2 ≤ sourceCount + 2 := by
    change (moving.disjSum fixed).card + 2 ≤ _
    rw [Finset.card_disjSum]
    exact Nat.add_le_add_right ((Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset _ _)) _).trans hSourceCount) _
  have hSlotPos : 0 < slot.width := hC.trans_le ((le_max_left _ _).trans hSlot)
  exact FixedRunParking.UnaryParkingConnectors.tile_reserved_grouped_phase_withStationary hP hM D p window gm growth
    minPhysical capMin physicalBound rodBound nativeCount (sourceCount + 2) guard width height
    basePhase physical fixed fixedClip boxes E helper (solve axis) hSpineInput hBoxCount hRodCount hPad
    (hGrouped.symm ▸ hPhysical) (hGrouped.symm ▸ hGroupedIn) (hGrouped.symm ▸ hAway)
    (hGrouped.symm ▸ hPatch) hZero hSlotPos (fun q hq => (hE q hq).1) close

end ContinuousRectangleTilings

