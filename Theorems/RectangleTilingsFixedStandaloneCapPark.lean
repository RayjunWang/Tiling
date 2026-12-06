import Theorems.RectangleTilingsUpperCapParkingReadback
import Theorems.RectangleTilingsUniformGroupedUnaryCollar
import Theorems.RectangleTilingsOrdinaryEventParkingChronology
import Theorems.RectangleTilingsStandaloneUpperCapParking
import Theorems.RectangleTilingsUnaryParkingChronology

/-! Compile the literal reflected cap collar with the provided stable parking shifts. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

/-- The actual fixed-bank shifts are reused. The active registry is precisely
the unshifted physical columns and held cap arrays, with dormant obstacles
only used to require endpoint clearance. -/
theorem TwoAxisCondition.exists_uniform_positiveStandaloneCapParkOnFixed_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ floor minimumPhysical minimumPort : ℕ, 0 < floor ∧ 0 < minimumPhysical ∧ 0 < minimumPort ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth phasePad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ phasePad →
    ∃ clearance separation slot : ℕ, 0 < slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (physicalBound nativeCount sourceCount : ℕ),
    ∃ nativeGuard sourceGap room : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < room ∧
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      {W : ScheduledMovieRealization S} {capPad coarse capWidth : ℕ} {radius space : ℤ}
      {X : ScheduledMovieRealization.UpperCapCollars W capPad coarse capWidth radius space}
      {Rcap : UpperCapRecodingWindow S} {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      {Y : ScheduledMovieRealization.UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
      {scale aperture arrayBound portBound : ℕ} {capGuard : ℤ}
      {obstacle : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
      {rows cols width depth side margin arrayGap machineGap n : ℕ}
      {row : Fin n → Fin rows} {col : Fin n → Fin cols}
      (Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound capGuard
        obstacle obstacles rows cols width depth side margin arrayGap machineGap n row col)
      (J active : Finset ζ) (raw : ζ → HalfOpenLatticeBox 3) (_residue : Site 3),
    let base := projectedLatticeBox A movie
    let source := Z.ports.orientedParkingClip
    let srcs := (Finset.univ : Finset (Fin Z.ports.count))
    let held := Z.array.waitingDual M
    let physical := S.finalPhysicalBase
    ∀ {parkingGap parkingMargin : ℕ} (F : FixedRunParking M movie base srcs source J raw parkingGap parkingMargin),
    clearance ≤ parkingMargin → sourceGap ≤ parkingGap →
    Rcap.window.upper = A.upper movie - (top : ℤ) →
    0 < Z.ports.count → portBound ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    floor ≤ aperture → aperture + (M : ℕ) ≤ rawBound →
    max floor (max clearance (phasePad + (M : ℕ))) ≤ capPad →
    (max clearance separation : ℕ) ≤ capGuard →
    sourceCount * slot ≤ Rcap.window.width → (M : ℕ) ∣ Rcap.window.width →
    (∀ j, (room : ℤ) ≤ base.upper j - base.lower j) →
    (∀ q ∈ active, (raw q).IsNestedIn base) →
    (∀ q ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (raw q).upper j - (raw q).lower j ∧
      (raw q).upper j - (raw q).lower j ≤ (physicalBound : ℤ)) →
    (∀ q ∈ active, ∀ j, ((raw q).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (raw q).lower j - base.lower j) ∧
      ((raw q).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (raw q).upper j)) →
    ((active : Set ζ).Pairwise fun p q => (raw p).SeparatedBy (raw q) (nativeGuard : ℤ)) →
    (∀ p q, q ∈ J → (source p).footprint.SeparatedBy (raw q) (sourceGap : ℤ)) →
    (active.biUnion fun q => (raw q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0 →
    ∃ C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M,
    ∃ hCount : C.count = srcs.card,
    ∃ E : F.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth,
      0 < C.height ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪
          E.literalBridgeCells.filter (fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower))
        (-Rcap.window.upper) C.height := by
  obtain ⟨threshold, hThreshold, solve⟩ := hP.exists_uniform_groupedUnaryCollar_withStationary_four movie
  obtain ⟨transverse, _, connect⟩ := FixedRunParking.exists_unaryParkingConnectors hP movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hThresholdM
  obtain ⟨minPort, minPhysical, C₀, hPort, hPhysical, hC, _, solve⟩ := solve M hM hThresholdM
  let floor := max C₀ (max minPort transverse)
  refine ⟨floor, minPhysical, minPort, hC.trans_le (le_max_left _ _), hPhysical, hPort, ?_⟩
  intro a ha haMod
  obtain ⟨minPad, _, hMinPad, _, solve⟩ := solve a ha haMod
  refine ⟨minPad, hMinPad, ?_⟩
  intro rawBound minWidth phasePad hMinWidth hPhasePad
  obtain ⟨moveGap, depth, mesh, fine, _, solve⟩ := solve rawBound minWidth phasePad hMinWidth hPhasePad
  let growth := C₀ + 2 * (fine : ℕ)
  let rim := 3 * (fine : ℕ) + (1 + growth)
  let clearance := max (unarySlotSourceClearance M C₀ fine phasePad depth) (rim + growth)
  let separation := 1 + growth + growth
  let need (axis : Fin 3) := max C₀ (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
  let minSlot := max (M : ℕ) ((Finset.univ : Finset (Fin 3)).sup need)
  obtain ⟨slot, hSlot, hMinSlot, hSlotPeriod, plan⟩ := exists_uniformUnaryParkingChronology M minSlot
  refine ⟨clearance, separation, slot, hSlot, hSlotPeriod, ?_⟩
  intro physicalBound nativeCount sourceCount
  obtain ⟨nativeGuardZ, widthZ, heightZ, hNG, hWZ, hHZ, solve⟩ := solve physicalBound nativeCount sourceCount
  let srcGap := max (nativeGuardZ + (growth : ℤ)) (separation : ℤ)
  let nativeGuard := nativeGuardZ.toNat
  let sourceGap := srcGap.toNat
  have hSG : 0 < srcGap := (by dsimp only [separation]; positivity : (0 : ℤ) < (separation : ℤ)).trans_le (le_max_right _ _)
  have hNGcast : (nativeGuard : ℤ) = nativeGuardZ := Int.toNat_of_nonneg hNG.le
  have hSGcast : (sourceGap : ℤ) = srcGap := Int.toNat_of_nonneg hSG.le
  have hNPos : 0 < nativeGuard := Int.ofNat_lt.mp (by rw [hNGcast]; exact hNG)
  have hSPos : 0 < sourceGap := Int.ofNat_lt.mp (by rw [hSGcast]; exact hSG)
  let room := max (max widthZ.toNat (fine : ℕ)) (heightZ.toNat + 2 * (phasePad + (M : ℕ)))
  refine ⟨nativeGuard, sourceGap, room, hNPos, hSPos, ?_, ?_⟩
  · have h : 0 < widthZ.toNat := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hWZ.le]; exact hWZ)
    exact h.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion K S W capPad coarse capWidth radius space
    X Rcap regularGuard lookWidth lookReach Y scale aperture arrayBound portBound capGuard obstacle obstacles rows cols width depth'
    side margin arrayGap machineGap n row col Z J active raw residue base source srcs held physical parkingGap parkingMargin F
    hParkingMargin hParkingGap hFace hCountPos hBound hActiveCount hActive hFloor hRaw hPad hGuard hTime hPeriod hRoom
    hNest hSize hWalls hPair hSourceRaw hRead hDis hCharge
  have hCA : C₀ ≤ aperture := (le_max_left _ _).trans hFloor
  have hMA : max minPort transverse ≤ aperture := (le_max_right _ _).trans hFloor
  have hCap : floor ≤ capPad := (le_max_left _ _).trans hPad
  have hClearCap : clearance ≤ capPad := ((le_max_left _ _).trans (le_max_right _ _)).trans hPad
  have hContact : phasePad + (M : ℕ) ≤ capPad := ((le_max_right _ _).trans (le_max_right _ _)).trans hPad
  have hPadPos : 0 < capPad := hC.trans_le ((le_max_left _ _).trans hCap)
  obtain ⟨hSourceNest, hWidth, hSourceContact, hSourceWidth, hSourceWalls, hSourceNormal, hNonSpan, hSourcePair⟩ :=
    Z.oriented_parking_geometry C₀ (max minPort transverse) rawBound clearance phasePad separation hCA hMA hRaw
      ((le_max_left _ _).trans hCap) hContact hClearCap
      ((Int.ofNat_le.mpr (le_max_left clearance separation)).trans hGuard)
      ((Int.ofNat_le.mpr (le_max_right clearance separation)).trans hGuard) hPadPos
  have hCard : srcs.card = Z.ports.count := by simp [srcs]
  have hSrcCount : srcs.card ≤ sourceCount := by rw [hCard]; exact Z.ports.count_le.trans hBound
  let start := -Rcap.window.upper
  let finish := -Rcap.window.lower
  have hDiff : finish - start = (Rcap.window.width : ℤ) := by
    dsimp only [start, finish]
    rw [Rcap.window.width_cast]
    ring
  have hPhase : finish ≡ start [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show start - finish = -(finish - start) by ring, hDiff]
    exact dvd_neg.mpr (by exact_mod_cast hPeriod)
  obtain ⟨C, hN, hSlotWidth, _⟩ := plan Z.ports.count start finish (Or.inl hCountPos)
    ((Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ (Z.ports.count_le.trans hBound)).trans hTime)).trans_eq hDiff.symm) hPhase
  have hCount : C.count = srcs.card := hN.trans hCard.symm
  have hSourceFace (p : Fin Z.ports.count) : (source p).start + ((source p).width : ℤ) = start := by
    exact (Z.ports.orientedParkingClip_end p).trans (congrArg Neg.neg hFace.symm)
  have hSlotNeed (j : Fin 3) : need j ≤ slot :=
    (Finset.le_sup (f := need) (Finset.mem_univ j)).trans ((le_max_right _ _).trans hMinSlot)
  have hConnector (k : ℕ) (hk : k < C.count) : 2 * (minWidth + (M : ℕ)) ≤ (C.cell k).width := by
    have h : 2 * (minWidth + (M : ℕ)) ≤ need 0 := by
      exact (Nat.le_add_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact h.trans ((hSlotNeed 0).trans (hSlotWidth k hk))
  obtain ⟨E⟩ := connect M hM F C hCount finish minWidth
    (fun p _ => by rw [hSourceFace p]; exact ⟨le_rfl, Int.ModEq.refl _⟩) le_rfl (Int.ModEq.refl _)
    hConnector (fun p _ j hj => (Int.ofNat_le.mpr (le_max_right minPort transverse)).trans (hSourceWidth p j hj).1)
  have hH : 0 < C.height := by
    have hSrc : 0 < sourceCount := hCountPos.trans_le (Z.ports.count_le.trans hBound)
    have hTimePos := (Nat.mul_pos hSrc hSlot).trans_le hTime
    exact Int.ofNat_lt.mp (by rw [C.height_cast, hDiff]; exact Int.ofNat_lt.mpr hTimePos)
  have hMHeight : (M : ℕ) ≤ C.height := by
    apply Nat.le_of_dvd hH
    exact Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hRawGap (p : Fin Z.ports.count) (_ : p ∈ srcs) (q : ζ) (hq : q ∈ J) :
      (source p).footprint.SeparatedBy (raw q) srcGap := hSGcast ▸ hSourceRaw p q hq
  have hSafety (L : HalfOpenLatticeBox 3) (hLn : L.IsNestedIn base)
      (hClear : ∀ i ∈ active, L.SeparatedBy (raw i) (sourceGap : ℤ)) :
      L.finsetCells ⊆ base.finsetCells \ (physical ∪ held.footprintSupport) := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨hLn.finsetCells_subset hu, fun hs => by
      rw [← hRead] at hs
      obtain ⟨q, hq, hBox⟩ := Finset.mem_biUnion.mp hs
      exact Finset.disjoint_left.mp ((hClear q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hu hBox⟩
  have hBaseSub : physical ∪ held.footprintSupport ⊆ base.finsetCells := by
    rw [← hRead]
    exact Finset.biUnion_subset.mpr fun q hq => (hNest q hq).finsetCells_subset
  have hFits : held.Fits (base.finsetCells \ physical) C.height := by
    intro p hp
    refine ⟨(Nat.sub_le _ _).trans hMHeight, ?_⟩
    intro u hu
    have hh : u ∈ held.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
    exact Finset.mem_sdiff.mpr ⟨hBaseSub (Finset.mem_union_right _ hh), fun h => Finset.disjoint_left.mp hDis h hh⟩
  have hPhys : physical ⊆ base.finsetCells := Finset.subset_union_left.trans hBaseSub
  have hFitZ (j : Fin 3) : max widthZ (fine : ℤ) ≤ base.upper j - base.lower j := by
    have h := (Int.ofNat_le.mpr (le_max_left _ _) :
      ((max widthZ.toNat (fine : ℕ) : ℕ) : ℤ) ≤ room).trans (hRoom j)
    simpa only [Nat.cast_max, Int.toNat_of_nonneg hWZ.le] using h
  have hRich (j : Fin 3) : heightZ + 2 * ((phasePad : ℤ) + (M : ℤ)) ≤ base.upper j - base.lower j := by
    have h := (Int.ofNat_le.mpr (le_max_right _ _) :
      ((heightZ.toNat + 2 * (phasePad + (M : ℕ)) : ℕ) : ℤ) ≤ room).trans (hRoom j)
    push_cast at h
    simpa only [Int.toNat_of_nonneg hHZ.le] using h
  have hZeroPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((active.biUnion fun q => (raw q).finsetCells) \ (physical ∪ held.footprintSupport)) := by
    rw [hRead, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  let fixedNone : Finset ζ := ∅
  let absentClip : ζ → PeriodicMovieClip M movie := fun _ => source ⟨0, hCountPos⟩
  have hFill := solve F C hCount E residue active physical held.footprintSupport fixedNone absentClip id
    hParkingMargin ((le_of_eq hSGcast.symm).trans (Int.ofNat_le.mpr hParkingGap))
    (fun j => by have h := hRoom j; have hN := Int.natCast_nonneg room; omega)
    (by simpa only [fixedNone, Finset.card_empty, Nat.add_zero] using hSrcCount) hActiveCount hActive
    (fun p _ => hSourceNest p) (fun p _ => hWidth p) (fun p _ => hSourceContact p)
    (fun p _ j hj => ⟨(Int.ofNat_le.mpr (le_max_left minPort transverse)).trans (hSourceWidth p j hj).1,
      (hSourceWidth p j hj).2⟩) (fun p _ => hSourceWalls p) (fun p _ => hSourceNormal p) (fun p _ => hNonSpan p)
    (fun _ _ _ _ h => hSourcePair h) hRawGap
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun p => (hSlotNeed _).trans (hSlotWidth _ (hCount.symm ▸ FixedRunParking.unaryOrder_lt p.property)))
    hRich hFitZ hNest hSize (by simpa only [hNGcast] using hWalls) (by simpa only [hNGcast] using hPair)
    hRead.ge hZeroPatch hCharge E.Y rfl
  have hTile : FiniteRegionTiling P
      (extrudedRegion movie start C.height (base.finsetCells \ held.footprintSupport) \
        (extrudedRegion movie start C.height physical ∪ E.literalBridgeCells)) := by
    simpa only [fixedNone, Finset.biUnion_empty, Finset.union_empty, FixedRunParking.UnaryParkingConnectors.literalBridgeCells] using hFill
  refine ⟨C, hCount, E, hH, E.constantArray_of_literal_collar held physical hPhys hFits ?_ ?_ hTile⟩
  · exact fun p hp => hSafety (source p).footprint (hSourceNest p) (fun q hq => hSourceRaw p q (hActive hq))
  · exact fun p hp => hSafety (F.parked p).footprint (F.nested p hp)
      (fun q hq => (F.clears_obstacles p hp q (hActive hq)).lower_gap (Int.ofNat_le.mpr hParkingGap))

end ContinuousRectangleTilings

