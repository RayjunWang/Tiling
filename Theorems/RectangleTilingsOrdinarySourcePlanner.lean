import Theorems.RectangleTilingsOrdinaryScalarPlanner

/-! Choose the actual source budget before stationary or parking geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

structure OrdinarySourcePhase (M : ℕ+) where
  period : ℕ+
  minimum : ℕ
  lower : ℕ
  upper : ℕ
  ordinaryTime : ℕ
  aperture : ℕ
  sourceRadius : ℤ
  collarCutoff : ℕ
  need : ℕ → Fin 3 → ℕ
  hPeriodM : (M : ℕ) ∣ (period : ℕ)
  hMinimum : 0 < minimum
  hLower : 0 < lower
  hUpper : 0 < upper
  hTime : 0 < ordinaryTime
  hAperture : 0 < aperture
  hRadius : 0 < sourceRadius

/-- Clock and phase choices are available before array and source counts.
The late callback accepts the stationary count and clearances independently. -/
theorem exists_ordinarySourcePlanner_preselectedMinimum_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧
    ∀ guard : ℤ, 0 ≤ guard → ∃ phase : OrdinarySourcePhase M,
    ∀ reserve : ℕ, (phase.period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
    ∀ scaleFloor : ℕ, ∃ scale : ℕ,
      0 < scale ∧ scaleFloor ≤ scale ∧ Nat.ModEq (phase.period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∀ collarFloor fatFloor padFloor openingFloor physicalFloor : ℕ,
    ∃ physicalMinimum nodeAperture fineT pad opening : ℕ, physicalFloor ≤ physicalMinimum ∧
      ∀ maxPorts : ℕ,
    ∃ (E : OrdinaryScalarInputs M) (bound : ℕ),
      E.physicalMinimum = physicalMinimum ∧ E.nodeAperture = nodeAperture ∧ E.fineT = fineT ∧
      E.pad = pad ∧ E.opening = opening ∧ E.period = phase.period ∧ E.scale = scale ∧ E.reserve = reserve ∧ E.maxPorts = maxPorts ∧
      E.minimum = phase.minimum ∧ E.aperture = phase.aperture ∧ E.sourceRadius = phase.sourceRadius ∧
      E.collarCutoff = phase.collarCutoff ∧ E.need = phase.need ∧ E.guard = guard ∧
      collarFloor ≤ E.collarMargin ∧ fatFloor ≤ E.nodeAperture ∧ padFloor ≤ E.pad ∧
      openingFloor ≤ E.opening ∧ physicalFloor ≤ E.physicalMinimum ∧
      (phase.period : ℕ) ∣ E.fineT ∧ (M : ℕ) ∣ E.fineT ∧
      ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
      ∀ (requestedArrayGap stationaryMinimum stationaryGuard : ℕ),
      ∃ L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard,
        ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
          E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat
          E.periodicFat E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound
          E.regularFat E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hGuard
  let phase : OrdinarySourcePhase M :=
    ⟨period, minimum, lower, upper, ordinaryTime, aperture, sourceRadius, collarCutoff, need,
      hMP, hMin, hLo, hUp, hOrd, hAperture, hRadius⟩
  refine ⟨phase, fun reserve hReserve hReservePos scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear, hNativeFat, hNativeClear,
    periodicFat, K, receiverAperture, receiverClear, hRecAp, hRecClear, solve⟩ := solve reserve hReserve hReservePos scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hPhase, hMPhase, ?_⟩
  intro collarFloor fatFloor padFloor openingFloor physicalFloor
  let collarMargin := max reserve collarFloor
  let node := receiverAperture + reserve + (nativeFat + 2 * reserve) + minimum + guard.toNat + fatFloor + 1
  let baseFat := max minimum fatFloor
  let basePad := max node padFloor
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening, hOpenFit,
    enlarge, solve⟩ := solve baseFat basePad openingFloor
  let physical := max physicalFloor (max opening (max (max aperture collarMargin) periodicFat))
  refine ⟨physical, node, fineT, pad, opening, le_max_left _ _, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRFat, hRClear, sourceBound, solve⟩ := solve maxPorts
  let nativeGap := max nativeClear regularClear
  let nativeDepth := scale * (period : ℕ) + nativeGap
  have hNode (x : ℕ) (h : x ≤ receiverAperture + reserve + (nativeFat + 2 * reserve) + minimum + fatFloor) :
      x < node := by dsimp only [node]; omega
  have hNodeGuard : guard ≤ (node : ℤ) := by
    dsimp only [node]
    push_cast
    rw [Int.toNat_of_nonneg hGuard]
    omega
  have hPhysicalWidth : max (max aperture collarMargin) periodicFat ≤ physical :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hPhysicalOpen : 14 * fineT + 3 * pad ≤ physical :=
    hOpenFit.trans ((le_max_left _ _).trans (le_max_right _ _))
  let E : OrdinaryScalarInputs M := {
    period := period
    scale := scale
    minimum := minimum
    aperture := aperture
    sourceRadius := sourceRadius
    collarCutoff := collarCutoff
    guard := guard
    need := need
    reserve := reserve
    collarMargin := collarMargin
    nativeFat := nativeFat
    nativeClear := nativeClear
    periodicFat := periodicFat
    receiverK := K
    nativeK := KH
    receiverAperture := receiverAperture
    receiverClear := receiverClear
    nodeAperture := node
    fineT := fineT
    pad := pad
    opening := opening
    physicalMinimum := physical
    maxPorts := maxPorts
    arrayBound := arrayBound
    regularFat := regularFat
    regularClear := regularClear
    nativeGap := nativeGap
    nativeDepth := nativeDepth
    hNodeReceiver := (hNode _ (by omega)).le
    hNodePad := (le_max_left _ _).trans hPad
    hNodeReserve := hNode _ (by omega)
    hNodeFat := max_le (hNode _ (by omega)).le (hNode _ (by omega)).le
    hNodeGuard := hNodeGuard
    hPhysicalWidth := hPhysicalWidth
    hPhysicalOpening := hPhysicalOpen
    hCollar := le_max_left _ _
    hNativeGap := le_max_left _ _
    hRegularGap := le_max_right _ _
    hNativeDepth := le_rfl
    enlarge := fun requested => by
      obtain ⟨e, hMesh, _, hPeriod, _, hDiv, _⟩ := enlarge requested
      exact ⟨e, hMesh, hPeriod, hDiv⟩ }
  refine ⟨E, sourceBound nativeGap nativeDepth, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    le_max_right _ _, (hNode _ (by omega)).le, (le_max_right _ _).trans hPad, hOpening, le_max_left _ _, hPT, hMT, ?_⟩
  intro stationaryBound
  obtain ⟨qFat, qClear, hQF, hQC, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQF, hQC, fun requestedArrayGap stationaryMinimum stationaryGuard => ?_⟩
  obtain ⟨L⟩ := OrdinaryLateScalars.choose E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard
  exact ⟨L, solve L.packetGap L.receiverDepth L.chartFat nativeGap nativeDepth L.hPacket L.hChart
    L.hReceiverGap L.hReceiverDepth E.hNativeGap E.hRegularGap E.hNativeDepth⟩

theorem exists_ordinarySourcePlanner_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧
    ∀ guard : ℤ, 0 ≤ guard → ∃ phase : OrdinarySourcePhase M,
    ∀ reserve : ℕ, (phase.period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
    ∀ scaleFloor : ℕ, ∃ scale : ℕ,
      0 < scale ∧ scaleFloor ≤ scale ∧ Nat.ModEq (phase.period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∀ maxPorts collarFloor fatFloor padFloor openingFloor physicalFloor : ℕ,
    ∃ (E : OrdinaryScalarInputs M) (bound : ℕ),
      E.period = phase.period ∧ E.scale = scale ∧ E.reserve = reserve ∧ E.maxPorts = maxPorts ∧
      E.minimum = phase.minimum ∧ E.aperture = phase.aperture ∧ E.sourceRadius = phase.sourceRadius ∧
      E.collarCutoff = phase.collarCutoff ∧ E.need = phase.need ∧ E.guard = guard ∧
      collarFloor ≤ E.collarMargin ∧ fatFloor ≤ E.nodeAperture ∧ padFloor ≤ E.pad ∧
      openingFloor ≤ E.opening ∧ physicalFloor ≤ E.physicalMinimum ∧
      (phase.period : ℕ) ∣ E.fineT ∧ (M : ℕ) ∣ E.fineT ∧
      ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
      ∀ (requestedArrayGap stationaryMinimum stationaryGuard : ℕ),
      ∃ L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard,
        ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
          E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat
          E.periodicFat E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound
          E.regularFat E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound := by
  obtain ⟨Dq, hDq, solve⟩ := exists_ordinarySourcePlanner_preselectedMinimum_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨phase, solve⟩ := solve guard hGuard
  refine ⟨phase, fun reserve hReserve hReservePos scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hPhase, hMPhase, solve⟩ := solve reserve hReserve hReservePos scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hPhase, hMPhase, ?_⟩
  intro maxPorts collarFloor fatFloor padFloor openingFloor physicalFloor
  obtain ⟨physicalMinimum, nodeAperture, fineT, pad, opening, hPhysical, chooseCount⟩ :=
    solve collarFloor fatFloor padFloor openingFloor physicalFloor
  obtain ⟨E, bound, hPhysicalE, hNodeE, hFineE, hPadE, hOpeningE, hRest⟩ := chooseCount maxPorts
  exact ⟨E, bound, hRest⟩

end ContinuousRectangleTilings.LiteralCohortTags