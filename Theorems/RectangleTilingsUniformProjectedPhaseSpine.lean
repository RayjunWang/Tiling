import Theorems.RectangleTilingsProjectedPhaseInputs
import Theorems.RectangleTilingsProjectedSpineLateScales
import Theorems.RectangleTilingsRealizedNativeCapMixedGuards
import Theorems.RectangleTilingsRealizedBilateralCapRelayContainment
import Theorems.RectangleTilingsRealizedBilateralCapRelayGeometry
import Theorems.RectangleTilingsSelectedMixedNativeCapProducerGeometry
import Theorems.RectangleTilingsBilateralCapProducerCollarRange
import Theorems.RectangleTilingsProducerSeedExpansion

/-! Construct the complete projected phase wrapper from raw bounded
physical boxes and the actual reserved continuing catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical

structure ActualPositivePhaseSpine {ι : Type} (P : Finset (Box 3))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (M fine : ℕ) (grid : Site 3)
    (physical outside : Finset (Site 3)) (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (count earlyGap : ℕ) where
  key : Type
  finite : Fintype key
  W : key → HalfOpenLatticeBox 3
  card : @Fintype.card key finite ≤ count
  positive : @PositivePhaseSpine key finite P A lo hi M fine grid physical outside W
  clearance : ∀ r ∈ J, ∀ i, (W i).SeparatedBy (foreign r) (earlyGap : ℤ)

theorem TwoAxisCondition.exists_uniformProjectedPhaseSpine_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (fine : ℕ+) (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ),
      fineMinimum ≤ (fine : ℕ) → (M : ℕ) ∣ (fine : ℕ) →
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3)
      (raw : κ → HalfOpenLatticeBox 3) (J I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
      (normal helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3),
    Fintype.card κ ≤ nativeCount → J.card ≤ foreignCount →
    (∀ b : Bool, phaseCapSideDepth A lo hi b = 0 ∨ capMinimum ≤ phaseCapSideDepth A lo hi b) →
    lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) →
    ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      guard width height →
    let physical := Finset.univ.biUnion (fun i => (raw i).finsetCells)
    let outside := I.biUnion (fun r => (foreign r).finsetCells)
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    Nonempty (ActualPositivePhaseSpine P A lo hi M fine grid physical outside J foreign
      (8 * (nativeCount + 8) + 1 + nativeCount + 32) earlyGap) := by
  obtain ⟨D₁, hD₁, nativeInit⟩ := hP.exists_projectedNativeStages_three
  obtain ⟨D₂, _, capInit⟩ := hP.exists_realizedBilateralInsetCapRelays_three
  obtain ⟨D₃, _, bulkInit⟩ := hP.exists_alignedHeterogeneousProducerPacketFill_three
  let D := max D₁ (max D₂ D₃)
  refine ⟨D, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hD
  obtain ⟨minN, hMinN, nativeInit⟩ := nativeInit M hM ((le_max_left _ _).trans hD)
  obtain ⟨minC, _, capInit⟩ := capInit M hM (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  obtain ⟨minS, _, bulkInit⟩ := bulkInit M hM (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  let minimum := max minN (max minC minS)
  refine ⟨minimum, hMinN.trans_le (le_max_left _ _), ?_⟩
  intro a ha haM
  obtain ⟨capK, capMin, fineMin, columnMin, capFat, capClear, hCapMin, hFineMin, _, _, hCapClear, selectCaps⟩ :=
    capInit a (((le_max_left _ _).trans (le_max_right _ _)).trans ha) haM
  refine ⟨capMin, fineMin, hCapMin, hFineMin, ?_⟩
  intro fine physicalBound rodBound capDepth nativeCount foreignCount earlyGap hFineMin' hFinePeriod
  obtain ⟨nativeK, nativeFat, nativeClear, _, hNativeClear, selectNative⟩ :=
    nativeInit a ((le_max_left _ _).trans ha) haM physicalBound
  let oldCount := max nativeK capK
  obtain ⟨oldClear, _, selectBulk⟩ :=
    bulkInit a (((le_max_right _ _).trans (le_max_right _ _)).trans ha) haM oldCount
  let gap := nativeClear + capClear + oldClear
  let depth := a * (M : ℕ) + gap
  let n := nativeCount + 8
  let k := foreignCount + nativeCount + 32
  let rawK := foreignCount + nativeCount
  let rawRodBound := max physicalBound rodBound
  obtain ⟨mesh, hMeshPeriod, hMeshFine, fill⟩ := selectBulk n fine
  let U := projectedSpineEarlyScales M fine a nativeK capK nativeFat capFat gap
    physicalBound rawRodBound capDepth nativeCount rawK
  obtain ⟨V⟩ := exists_projectedSpineLateScales mesh U.outputFrameBound U.mixedRodBound n k depth earlyGap
    (wholeFingerWidth physicalBound U.firstMesh capDepth)
  let L := projectedCapBandScales M fine nativeCount foreignCount rodBound U.capHeight U.capWidth capFat
    columnMin capDepth V.collarHeight V.lead V.guard depth earlyGap V.lateral V.normal
  have hNatGap : nativeClear ≤ gap := by dsimp only [gap]; omega
  have hCapGap : capClear ≤ gap := by dsimp only [gap]; omega
  have hOldGap : oldClear ≤ gap := by dsimp only [gap]; omega
  have hCollar := hMeshPeriod.trans V.heightAligned
  have hLead := hMeshPeriod.trans V.leadAligned
  have hRim : 2 * (fine : ℕ) ≤ L.nativeRim := by
    have hh := L.nativeRim_spec.1
    omega
  obtain ⟨gN, wN, hN, hgN, hwN, hhN, chooseNative⟩ :=
    selectNative fine capK capFat gap rawRodBound capDepth nativeCount rawK L.nativeRim V.collarHeight
      hNatGap V.heightFloor hCollar hRim
  let guard := max gN (max (U.nativeReach + (L.normalGuard : ℤ))
    (2 * (((U.nativeReach.toNat + depth : ℕ) : ℤ)) + (V.guard : ℤ) + earlyGap))
  let width := max wN (L.transverseSize : ℤ)
  let height := max hN (max wN (L.normalSize : ℤ))
  refine ⟨guard, width, height, hgN.trans_le (le_max_left _ _), hwN.trans_le (le_max_left _ _),
    hhN.trans_le (le_max_left _ _), ?_⟩
  intro κ ι _ A raw J I foreign normal helper lo hi grid hNativeCount hForeignCount hCapDepth hCapLo hCapHi
    data physical outside hZero
  let plane : Site 2 := fun j => grid j.succ
  have hWidth (j : Fin 2) : (L.transverseSize : ℤ) ≤ A.upper j.succ - A.lower j.succ :=
    (le_max_right _ _).trans (data.transverseRoom j)
  obtain ⟨B, hB, hBSpine, hBCap, hTrim, hNear, hBPhase, hCapRoom, hCapApart⟩ := L.exists_core A plane hWidth
  have hwN : ∀ j, wN ≤ A.upper j - A.lower j := by
    refine Fin.cases ?_ (fun j => (le_max_left _ _).trans (data.transverseRoom j))
    have hl := data.lower
    have hhi := data.upper
    have hn := data.normalRoom
    have hw : wN ≤ height := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hgN' : gN ≤ guard := le_max_left _ _
  have hRawCount : (J.disjSum (Finset.univ : Finset κ)).card ≤ rawK := by
    rw [Finset.card_disjSum, Finset.card_univ]
    exact Nat.add_le_add hForeignCount hNativeCount
  obtain ⟨N⟩ := chooseNative A B raw (J.disjSum (Finset.univ : Finset κ)) (Sum.elim foreign raw)
    (Sum.elim normal (fun _ => 0)) Sum.inr lo hi lo grid hNativeCount hRawCount hwN data.rawNest
    (fun i j => ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans (data.rawSize i j).1, (data.rawSize i j).2⟩)
    (fun i j => ⟨(data.rawWalls i j).1.imp_right (hgN'.trans ·), (data.rawWalls i j).2.imp_right (hgN'.trans ·)⟩)
    data.registered_raw_width
    (fun i r hr hn => (data.registered_raw_separated i r hr hn).weaken_gap hgN')
    (fun i j hij => (data.rawPair hij).weaken_gap hgN')
    data.lower data.upper (Int.ModEq.refl _) data.phase hCapLo hCapHi ((le_max_left _ _).trans data.normalRoom)
    (fun j => ⟨(hNear j).1.le, (hNear j).2.le⟩)
  let reserve := (Finset.univ : Finset κ).disjSum I
  let reserved := Sum.elim N.E foreign
  have hRim' : ((3 * (fine : ℕ) : ℕ) : ℤ) ≤ (L.nativeRim : ℤ) := Int.ofNat_le.mpr L.nativeRim_spec.1
  obtain ⟨hShape, hReservedGrid, hReserved⟩ := data.reserve_for_native B fine.pos hNear (fun i => (N.nests i).2)
    (fun i j => (N.lateral i j).1)
    (fun i j => ⟨(N.lateral i j).2.1.1.imp_right (hRim'.trans ·), (N.lateral i j).2.1.2.imp_right (hRim'.trans ·)⟩)
    (fun i j => (N.lateral i j).2.2) N.capped
  have hTZ : lo ≤ hi := by
    have hh := data.normalRoom
    have hmin : hN ≤ height := le_max_left _ _
    omega
  have hNorm : (L.normalSize : ℤ) ≤ hi - lo :=
    ((le_max_right _ _).trans (le_max_right hN _)).trans data.normalRoom
  have hBands : ((2 * L.bandSpan J.card + L.middleGap : ℕ) : ℤ) ≤ hi - lo :=
    (Int.ofNat_le.mpr (L.normalSize_spec J.card hForeignCount).1).trans hNorm
  have hForOrder : ∀ r ∈ J, (foreign r).lower 0 ≤ (foreign r).upper 0 :=
    fun r hr => (data.foreignNest r hr 0).2.1
  obtain ⟨LC, UC, hBandLower, hBandMiddle, hBandUpper, hReachL, hReachU, sides⟩ :=
    selectCaps reserve reserved J foreign normal A B plane fine rodBound foreignCount U.capHeight U.capWidth
      V.lead V.collarHeight earlyGap gap L.geometryGap L.margin L.middleGap lo hi
      hCapDepth hFineMin' hFinePeriod hTrim hNear hBPhase hBCap hShape hReservedGrid
      hForOrder data.foreignWidth data.foreignWalls hForeignCount
      U.capHeightPeriod hLead hCollar U.capWidthGrid L.marginAligned hCapGap V.heightFloor
      U.capHeightFloor U.capWidthFloor hCapRoom L.geometryEarly L.marginFloor data.phase hBands
  let bandReach : ℤ := ((capDepth + L.bandSpan foreignCount : ℕ) : ℤ)
  have hBandReach : LC.upper ≤ A.lower 0 + bandReach ∧ A.upper 0 - bandReach ≤ UC.lower := by
    have hb : (L.bandSpan J.card : ℤ) ≤ (L.bandSpan foreignCount : ℤ) :=
      Int.ofNat_le.mpr (L.bandSpan_mono hForeignCount)
    change LC.upper - lo = (L.bandSpan J.card : ℤ) at hReachL
    change hi - UC.lower = (L.bandSpan J.card : ℤ) at hReachU
    dsimp only [bandReach]
    push_cast
    omega
  have hNativeNormal : ∀ i, ((raw i).lower 0 = A.lower 0 ∨
      A.lower 0 + U.nativeReach + (L.normalGuard : ℤ) ≤ (raw i).lower 0) ∧
      ((raw i).upper 0 = A.upper 0 ∨ (raw i).upper 0 + U.nativeReach + (L.normalGuard : ℤ) ≤ A.upper 0) := by
    intro i
    have hh : U.nativeReach + (L.normalGuard : ℤ) ≤ guard :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨(data.rawWalls i 0).1.imp_right (fun hx => by omega),
      (data.rawWalls i 0).2.imp_right (fun hx => by omega)⟩
  let p : InsetCapRelayParameters :=
    ⟨M, a, capK, gap, U.capHeight, U.capWidth, V.lead, V.collarHeight, earlyGap, L.geometryGap,
      L.margin, capFat, plane, fine, L.sideReach⟩
  obtain ⟨CL, CU, C⟩ := realizedBilateralCapRelayData_of_selection p A B reserve reserved lo hi J foreign LC UC (by intro b; cases b; exact sides false; exact sides true)
  let σ := InsetCapProducerIndex CL CU
  obtain ⟨hCapCount, hCover, hOrdSep, hCornerSep, hOrd⟩ := C.inventory data.lower hTZ data.upper
  rw [hReserved] at hCover
  have hEPos (i : κ) (j : Fin 3) : (N.E i).lower j < (N.E i).upper j := by
    have hs := (data.rawSize i j).1
    have hn := (N.nests i).1 j
    have hp : (0 : ℤ) < minimum := Int.natCast_pos.mpr (hMinN.trans_le (le_max_left _ _))
    omega
  let nativeProducer (i : κ) : LiteralProducer (tailLatticeBox A) :=
    .native (N.E i) (fun j => (N.nests i).2 j.succ) (fun j => hEPos i j.succ) (N.nonspanning i)
  let grow := U.nativeReach.toNat
  have hGrow : U.nativeReach ≤ (grow : ℤ) := by dsimp only [grow]; omega
  have hExtent (i : κ) (j : Fin 3) : (raw i).lower j - (N.E i).lower j ≤ (grow : ℤ) ∧
      (N.E i).upper j - (raw i).upper j ≤ (grow : ℤ) :=
    ⟨(N.extent i j).1.trans hGrow, (N.extent i j).2.trans hGrow⟩
  have hLargeGuard : 2 * (((grow + depth : ℕ) : ℤ)) + (V.guard : ℤ) + earlyGap ≤ guard :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hNativeSeedPair, hNativePair, hNativeSeedOther, hNativeSeedForeign⟩ :=
    nativeProducer_seed_guards raw N.E N.window (fun _ => nativeK) (fun _ => gap) N.outlet J foreign
      grow depth (V.guard : ℤ) (fun i => (hEPos i 0).le) (fun i => (N.frame i).2.1) hExtent
      (fun _ => le_rfl)
      (fun i j hij => (data.rawPair hij).weaken_gap (by omega))
      (fun i r hr => (data.rawForeign i r hr).weaken_gap (by
        have hn : (0 : ℤ) ≤ ((grow + depth : ℕ) : ℤ) := Int.natCast_nonneg _
        omega))
  have hNativeEarly (i : κ) (r : ι) (hr : r ∈ J) : (N.E i).SeparatedBy (foreign r) (earlyGap : ℤ) := by
    apply (HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetB := (grow : ℤ)) (budgetC := 0)) _
      (hExtent i) (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    apply (data.rawForeign i r hr).weaken_gap
    push_cast at hLargeGuard
    omega
  have hCapMarg : 3 * (fine : ℕ) ≤ L.margin := by
    have hh := L.marginFloor
    omega
  let capProducer := C.producer fine.pos U.capWidth.pos hB hCapMarg
  have hCapSpacing : LC.upper + (V.guard : ℤ) ≤ UC.lower := by
    have h := Int.ofNat_le.mpr L.middleGuard
    omega
  have hCapBand (i : σ) : if insetCapProducerUpper CL CU i then
      UC.lower ≤ C.band i ∧ C.band i + (((U.capHeight : ℕ) + V.lead + V.collarHeight : ℕ) : ℤ) ≤ UC.upper
    else LC.lower ≤ C.band i ∧ C.band i + (((U.capHeight : ℕ) + V.lead + V.collarHeight : ℕ) : ℤ) ≤ LC.upper := by
    cases i with
    | inl i => exact (C.left i).band_bounds
    | inr i => exact (C.right i).band_bounds
  have hCapLead : depth ≤ V.lead := by
    have hh := V.leadFloor
    omega
  obtain ⟨hCapSeedPair, hCapPair, hCapSeedOther, hCapSeedOwn, hCapSeedForeign⟩ :=
    C.guard_package V.guard fine.pos V.guardPositive hBandLower hBandUpper hCapSpacing hCapApart
      V.leadFloor V.heightFloor L.geometryGuard hForOrder
  have hNativeCap :=
    realizedNativeCap_mixed_guards CL CU N.E raw N.window (fun _ => nativeK) (fun _ => gap) N.outlet
      Sum.inl (fun i => ⟨Finset.inl_mem_disjSum.mpr (Finset.mem_univ i), rfl⟩)
      C.q C.band (fun i => capEscapeEnvelope (insetCapProducerCorner CL CU i) (C.q i) U.capWidth)
      U.capHeight U.capWidth V.lead V.collarHeight V.guard LC UC L.sideReach bandReach
      (L.normalGuard : ℤ) U.nativeReach (L.nativeRim : ℤ) depth C.receiver
      data.lower data.upper fine.pos hBandLower hBandUpper hCapBand hBandReach
      N.nests hEPos (fun i => (N.frame i).2.1) (fun i => N.extent i 0) hNativeNormal
      (fun i j => (N.lateral i j).2.1) L.nativeRim_spec.2
      (by dsimp only [bandReach, ProjectedCapBandScales.normalGuard]; push_cast; omega)
      (fun _ => le_rfl) (fun i => (C.witness i).near_corner) (fun i => (C.witness i).reflected_eq)
      (fun i => (C.witness i).envelope) hCapLead V.heightFloor hShape
  let topCell := C.topologyCell
  let capWindow := fun i : σ => square U.capWidth (C.q i)
  let mixedWindow := Sum.elim N.window capWindow
  let mixedX := mixedProducerReceiver foreign N.E topCell (fun _ => nativeK) (fun _ => gap)
    (fun _ => capK) (fun _ => gap) N.outlet C.receiver
  let registry := mixedProducerRegistrySet (κ := κ) (τ := σ) J
  let carrier := mixedProducerCarrier foreign N.E topCell
  let owner := mixedProducerOwn (ι := ι) (κ := κ) (τ := σ)
  let carrierNormal := mixedProducerNormal (κ := κ) (τ := σ) normal
  have hAxis (i : κ ⊕ σ) : (mixedX i).axis = 0 := by
    cases i with
    | inl i => exact (N.receiver i).1
    | inr i => exact (C.witness i).axis_eq
  have hWindowPos (i : κ ⊕ σ) (j : Fin 2) : (mixedWindow i).lower j < (mixedWindow i).upper j := by
    cases i with
    | inl i =>
      have hw := (N.frame i).2.2.1 j
      have hp : 0 < gap := hNativeClear.trans_le hNatGap
      change (N.window i).lower j < (N.window i).upper j
      apply sub_pos.mp
      rw [hw]
      apply Int.natCast_pos.mpr
      omega
    | inr i =>
      have hp : (0 : ℤ) < (U.capWidth : ℤ) := Int.natCast_pos.mpr U.capWidth.pos
      change C.q i j < C.q i j + (U.capWidth : ℤ)
      omega
  have hWindowBound (i : κ ⊕ σ) (j : Fin 2) :
      (mixedWindow i).upper j - (mixedWindow i).lower j ≤ (U.outputFrameBound : ℤ) := by
    cases i with
    | inl i =>
      change (N.window i).upper j - (N.window i).lower j ≤ _
      rw [(N.frame i).2.2.1 j]
      exact Int.ofNat_le.mpr (le_max_left _ _)
    | inr i =>
      change C.q i j + (U.capWidth : ℤ) - C.q i j ≤ _
      rw [add_sub_cancel_left]
      exact Int.ofNat_le.mpr (le_max_right _ _)
  have hWindowInside (i : κ ⊕ σ) : (mixedWindow i).IsNestedIn B := by
    cases i with
    | inl i => exact (N.frame i).1
    | inr i => exact (C.witness i).square_inside
  have hCount : Fintype.card (κ ⊕ σ) ≤ n := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add hNativeCount hCapCount
  have hRegCount : registry.card ≤ k := by
    rw [show registry = mixedProducerRegistrySet (κ := κ) (τ := σ) J from rfl, mixedProducerRegistrySet_card]
    exact Nat.add_le_add (Nat.add_le_add hForeignCount hNativeCount) (Nat.mul_le_mul_left 4 hCapCount)
  have hShortNative (i : κ) (j : Fin 3) (_ : j ≠ 0) :
      (N.E i).upper j - (N.E i).lower j ≤ ((physicalBound + 2 * grow : ℕ) : ℤ) := by
    have he := hExtent i j
    have hw := (data.rawSize i j).2
    push_cast
    omega
  have hShortForeign (r : ι) (hr : r ∈ J) (j : Fin 3) (hj : j ≠ normal r) :
      (foreign r).upper j - (foreign r).lower j ≤ (rawRodBound : ℤ) :=
    (data.foreignWidth r hr j hj).trans (Int.ofNat_le.mpr (le_max_right _ _))
  have hRods : ∀ r ∈ registry, ∀ j, j ≠ carrierNormal r →
      (carrier r).upper j - (carrier r).lower j ≤ (U.mixedRodBound : ℤ) :=
    mixedProducerRegistry_rod_width J foreign normal N.E topCell rawRodBound (physicalBound + 2 * grow)
      (max (U.capHeight : ℕ) (max (U.capWidth : ℕ) (3 * (fine : ℕ))))
      hShortForeign hShortNative C.rod_width
  have hCapIn : ∀ i : σ, lo ≤ (C.receiver i).sourceCollarStart V.collarHeight ∧
      (C.receiver i).sourceCollarStart V.collarHeight + (V.collarHeight : ℤ) ≤ hi := by
    apply bilateralCapProducer_sourceCollar_range CL CU C.q C.band U.capHeight U.capWidth V.lead V.collarHeight
      V.collarHeight LC UC C.receiver (fun i => (C.witness i).reflected_eq) hBandLower hBandUpper hCapBand
    change LC.upper + ((V.guard + V.collarHeight : ℕ) : ℤ) ≤ UC.lower at hBandMiddle
    push_cast at hBandMiddle
    have hg : (0 : ℤ) ≤ V.guard := Int.natCast_nonneg _
    omega
  have hSource (i : κ ⊕ σ) : lo ≤ (mixedX i).sourceCollarStart V.collarHeight ∧
      (mixedX i).sourceCollarStart V.collarHeight + (V.collarHeight : ℤ) ≤ hi := by
    cases i with
    | inl i => exact ⟨(N.normalCollar i).1, (N.normalCollar i).2.1⟩
    | inr i => exact hCapIn i
  have hSourcePhases (i : κ ⊕ σ) :
      (mixedX i).sourceCollarStart V.collarHeight ≡ lo [ZMOD (M : ℤ)] ∧
      (mixedX i).sourceCollarStart V.collarHeight + (V.collarHeight : ℤ) ≡ lo [ZMOD (M : ℤ)] := by
    cases i with
    | inl i => exact (N.normalCollar i).2.2
    | inr i => exact C.sourceCollar_phases V.collarHeight hCollar data.phase i
  have hNormalSpace : (V.normal : ℤ) ≤ hi - lo :=
    (Int.ofNat_le.mpr (L.normalSize_spec J.card hForeignCount).2).trans hNorm
  have hCore (j : Fin 2) : (tailLatticeBox A).lower j < B.lower j ∧ B.upper j < (tailLatticeBox A).upper j := by
    have hp : (0 : ℤ) < (fine : ℤ) := Int.natCast_pos.mpr fine.pos
    have ht := hTrim j
    change A.lower j.succ < B.lower j ∧ B.upper j < A.upper j.succ
    omega
  have hCapRegistry (i : σ) : (capProducer i).registry = Finset.univ.image (topCell i) :=
    C.producer_registry fine.pos U.capWidth.pos hB hCapMarg i
  obtain ⟨T, _, hEnlarge, q, y, level, spineY, left, right, placed, hLive, _, _, hLeft, hRight,
    hSpineWidth, hColumns, hSpineGrid, hRange, hApart, hPath⟩ :=
    exists_selectedMixedNativeCapProducerGeometry J foreign normal N.E topCell
      (fun _ => nativeK) (fun _ => gap) (fun _ => capK) (fun _ => gap) N.outlet C.receiver N.window capWindow
      mesh U.outputFrameBound U.mixedRodBound V.collarHeight n k V.gap V.margin V.length V.guard
      (tailLatticeBox A) B lo hi lo hB hCore hAxis hWindowPos hWindowBound hCount hRegCount
      V.lengthAligned V.marginAtLeast V.marginAligned (mesh.pos.trans_le V.gapAtLeast) V.guardPositive
      hSource hWindowInside hRods (fun j => V.column.trans (hBSpine j)) (V.escape.trans (hBSpine 1))
      (V.spine.trans (hBSpine 1)) V.seed V.pair (V.movieRoom.trans hNormalSpace) (V.endRoom.trans (hBSpine 0))
      (fun j => V.radiusRoom.trans_le (hBSpine j)) (fun j => V.backbone.trans (hBSpine j))
      nativeProducer capProducer (fun _ => rfl) hCapRegistry
      hNativeSeedPair hNativePair hNativeSeedOther hNativeSeedForeign hCapSeedPair hCapPair hCapSeedOther
      hCapSeedOwn hCapSeedForeign hNativeCap
  have hReceiverHeight (i : κ ⊕ σ) : (mixedX i).height = V.collarHeight := by
    cases i with
    | inl i => exact (N.receiver i).2
    | inr i => exact (C.witness i).height_eq
  have hPacketCount (i : κ ⊕ σ) : (mixedX i).packet.count ≤ oldCount := by
    cases i with
    | inl i => exact (N.outlet i).packet.count_le.trans (le_max_left _ _)
    | inr i => exact (C.receiver i).packet.count_le.trans (le_max_right _ _)
  have hFrame (i : κ ⊕ σ) (j : Fin 2) :
      (T i).lower j ≤ (mixedX i).frame.frame.box.lower j.succ ∧
      (mixedX i).frame.frame.box.upper j.succ ≤ (T i).upper j := by
    have hen := hEnlarge i j
    cases i with
    | inl i => exact ⟨hen.1.trans ((N.frame i).2.2.2 j).1, ((N.frame i).2.2.2 j).2.trans hen.2.2⟩
    | inr i =>
      have h := (C.witness i).frame_inside j
      exact ⟨hen.1.trans h.1, h.2.trans hen.2.2⟩
  obtain ⟨hOut, hOutPair, hFill⟩ := fill mixedX placed left right hSpineWidth hColumns
    (fun _ => V.heightAtLeast) V.lengthAtLeast V.gapAtLeast hLive hPacketCount hAxis
    (fun i => by rw [hReceiverHeight i]; cases i <;> exact V.heightFloor)
    (fun i => (hReceiverHeight i).le) (fun i => by cases i <;> exact hOldGap) hFrame
  have hRelayNormal : ∀ i v, (C.cell i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (C.cell i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (C.cell i v).upper 0 ≡ lo [ZMOD (M : ℤ)] :=
    fun i v => by
      have h := (C.witness i).normal_phase v
      have hc : insetCapProducerCut CL CU i ≡ lo [ZMOD (M : ℤ)] := by
        cases i
        · exact Int.ModEq.refl lo
        · exact data.phase
      have hh : LC.upper ≤ UC.lower := by
        have hg : (0 : ℤ) ≤ V.guard := Int.natCast_nonneg _
        omega
      exact ⟨C.relay_nested hB hBandLower hBandUpper hh i v, h.1.trans hc, h.2.trans hc⟩
  let prod := Sum.elim nativeProducer capProducer
  let src := fun i => (mixedX i).sourceCollarStart V.collarHeight
  let ht := fun _ : κ ⊕ σ => V.collarHeight
  let core := PrivateWrapper.cell mesh T q y src ht level V.length left right spineY
  let W := wholeNativeSpineCell core N.E C.cell lo hi
  have hProducerCells (i : κ ⊕ σ) : (prod i).cells =
      Sum.elim (fun i => (N.E i).finsetCells) (fun i => Finset.univ.biUnion fun v => (C.cell i v).finsetCells) i := by
    cases i with
    | inl i => rfl
    | inr i => exact C.producer_cells fine.pos U.capWidth.pos hB hCapMarg i
  have hProducerReg (i : κ ⊕ σ) : (prod i).registry = mixedProducerBoxRegistry N.E topCell i := by
    cases i with
    | inl i => rfl
    | inr i => exact hCapRegistry i
  obtain ⟨_, _, hRegistryPair⟩ := mixedProducer_complete_guards J foreign N.E
    (fun i => producerWindowSeed (N.outlet i) (N.window i)) C.seed topCell (V.guard : ℤ)
    hNativeSeedPair hNativePair hNativeSeedOther hNativeSeedForeign hCapSeedPair hCapPair
    hCapSeedOther hCapSeedOwn hCapSeedForeign hNativeCap
  have hPair (i j : κ ⊕ σ) (hij : i ≠ j) (Q : HalfOpenLatticeBox 3) (hQ : Q ∈ (prod i).registry)
      (R : HalfOpenLatticeBox 3) (hR : R ∈ (prod j).registry) : Q.SeparatedBy R 1 := by
    rw [hProducerReg i] at hQ
    rw [hProducerReg j] at hR
    exact (hRegistryPair i j hij Q hQ R hR).weaken_gap (Int.ofNat_le.mpr V.guardPositive)
  have hRegister (r : ι) (hr : r ∈ J) : Sum.inl r ∈ registry := Finset.inl_mem_disjSum.mpr hr
  have hOuter : outside ⊆ registry.biUnion (fun r => (carrier r).finsetCells) := by
    intro u hu
    obtain ⟨r, hr, he⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨.inl r, hRegister r (data.continuingSub hr), he⟩
  have hCapEarly (i : σ) (r : ι) (hr : r ∈ J) (v : Fin 4) : (C.cell i v).SeparatedBy (foreign r) (earlyGap : ℤ) := by
    have h := (C.witness i).foreign_clear r hr
    have hg := Int.ofNat_le.mpr L.geometryEarly
    fin_cases v
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1.weaken_gap hg
    · exact h.2.2.2.1.weaken_gap hg
  have hForeignProd (i : κ ⊕ σ) (r : ι) (hr : r ∈ I) : Disjoint (prod i).cells (foreign r).finsetCells := by
    rw [hProducerCells]
    have hG : (0 : ℤ) ≤ earlyGap := Int.natCast_nonneg _
    cases i with
    | inl i => exact (hNativeEarly i r (data.continuingSub hr)).disjoint_finsetCells hG
    | inr i =>
      apply Finset.disjoint_left.mpr
      intro u hu hf
      obtain ⟨v, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp ((hCapEarly i r (data.continuingSub hr) v).disjoint_finsetCells hG) hu hf
  have hLeftBase : B.lower 0 ≤ left := by
    have hm : (0 : ℤ) ≤ V.margin := Int.natCast_nonneg _
    have hl := hLeft
    unfold PrivateWrapper.leftEdge at hl
    omega
  have hRightBase : right ≤ B.upper 0 := by
    have hm : (0 : ℤ) ≤ V.margin := Int.natCast_nonneg _
    have hr := hRight
    unfold PrivateWrapper.rightEdge at hr
    omega
  have hNativeGrid (i : κ) (j : Fin 3) (hj : j ≠ 0) :
      (N.E i).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (N.E i).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine := by
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact (N.lateral i t).2.2
  have hCapGrid (i : σ) (v : Fin 4) (j : Fin 3) (hj : j ≠ 0) :
      (C.cell i v).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (C.cell i v).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine := by
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact (C.witness i).grid v t
  let output := Sum.elim (fun i => (N.outlet i).output) C.output
  have hOutputEq (i : κ ⊕ σ) : output i = (mixedX i).output := by cases i <;> rfl
  let arena := PrivateWrapper.arena mesh T q y src ht level V.length left right spineY
  have hOut' (i : κ ⊕ σ) : output i ⊆ arena := by rw [hOutputEq]; exact hOut i
  have hOutPair' : Pairwise fun i j => Disjoint (output i) (output j) := by
    intro i j hij
    rw [hOutputEq, hOutputEq]
    exact hOutPair hij
  have hFill' (hz : finiteRegionCharge P (arena \ Finset.univ.biUnion output) = 0) :
      FiniteRegionTiling P (arena \ Finset.univ.biUnion output) := by
    have he : Finset.univ.biUnion output = Finset.univ.biUnion (fun i => (mixedX i).output) :=
      Finset.biUnion_congr rfl (fun i _ => hOutputEq i)
    rw [he] at hz ⊢
    exact hFill hz
  have hPos :=
    hP.positivePhaseSpine_of_selectedMixedCollector M hM A B lo hi lo grid data.ambientOrder
      data.lower hTZ data.upper data.phase (Int.ModEq.refl lo) mesh fine hMeshPeriod hMeshFine hB hTrim hBPhase
      registry carrier carrierNormal owner T q y src ht n k _ V.gap V.margin V.length level left right spineY
      placed hLeftBase hRightBase hSpineWidth (fun _ => V.heightAtLeast) V.lengthAtLeast V.gapAtLeast
      hSource hSourcePhases hLive N.E C.cell nativeProducer capProducer I foreign helper
      (fun r hr => data.foreignNest r (data.continuingSub hr)) data.continuingPeriod data.continuingPair
      (CL.ordinary ∪ CU.ordinary) (fun i => (raw i).finsetCells) (fun i => (N.outlet i).output)
      C.cornerRegion C.output
      hSpineGrid hRange hApart hOuter hForeignProd hProducerCells
      (fun i Q hQ => mixedProducerBoxRegistry_registered J foreign N.E topCell i Q (hProducerReg i ▸ hQ))
      hPair hPath (fun i => ⟨(N.nests i).2, N.phases i⟩)
      hRelayNormal hNativeGrid hCapGrid hZero hCover hOrdSep hOrd hCornerSep
      (fun i => (N.nests i).1.finsetCells_subset) N.tile C.positive hOut' hOutPair' hFill'
  have hKey : Fintype.card (PrivateWrapper.Index mesh T q y ⊕ (κ ⊕ (σ × Fin 4))) ≤
      8 * (nativeCount + 8) + 1 + nativeCount + 32 := by
    have hCoreCount : Fintype.card (PrivateWrapper.Index mesh T q y) ≤ 8 * n + 1 :=
      (PrivateWrapper.index_card_le mesh mesh.pos T q y).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hCount) 1)
    have hTailCount : Fintype.card (κ ⊕ (σ × Fin 4)) ≤ nativeCount + 32 := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact Nat.add_le_add hNativeCount (Nat.mul_le_mul_right 4 hCapCount)
    calc
      _ ≤ (8 * n + 1) + (nativeCount + 32) := by
        rw [Fintype.card_sum]
        exact Nat.add_le_add hCoreCount hTailCount
      _ = _ := by dsimp only [n]; omega
  refine ⟨⟨_, inferInstance, W, hKey, hPos, ?_⟩⟩
  intro r hr i
  exact placed.wholeNativeSpine_separated_foreign left right hLeft hRight N.E C.cell (.inl r)
    (hRegister r hr) (fun t => by cases t <;> simp [mixedProducerOwn]) (earlyGap : ℤ)
    (Int.ofNat_le.mpr V.gapFloor) (fun i => hNativeEarly i r hr) (fun i v => hCapEarly i r hr v) i

end ContinuousRectangleTilings

