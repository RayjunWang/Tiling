import Theorems.RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Theorems.RectangleTilingsOrdinaryEventExtraMesh
import Theorems.RectangleTilingsOrdinaryEventScheduleFloors

/-! The early source choices and the late geometric budget for ordinary events. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

structure OrdinaryScalarInputs (M : ℕ+) where
  period : ℕ+
  scale : ℕ
  minimum : ℕ
  aperture : ℕ
  sourceRadius : ℤ
  collarCutoff : ℕ
  guard : ℤ
  need : ℕ → Fin 3 → ℕ
  reserve : ℕ
  collarMargin : ℕ
  nativeFat : ℕ
  nativeClear : ℕ
  periodicFat : ℕ
  receiverK : ℕ
  nativeK : ℕ
  receiverAperture : ℕ
  receiverClear : ℕ
  nodeAperture : ℕ
  fineT : ℕ
  pad : ℕ
  opening : ℕ
  physicalMinimum : ℕ
  maxPorts : ℕ
  arrayBound : ℕ
  regularFat : ℕ
  regularClear : ℕ
  nativeGap : ℕ
  nativeDepth : ℕ
  hNodeReceiver : receiverAperture ≤ nodeAperture
  hNodePad : nodeAperture ≤ pad
  hNodeReserve : reserve < nodeAperture
  hNodeFat : max (nativeFat + 2 * reserve) minimum ≤ nodeAperture
  hNodeGuard : guard ≤ (nodeAperture : ℤ)
  hPhysicalWidth : max (max aperture collarMargin) periodicFat ≤ physicalMinimum
  hPhysicalOpening : 14 * fineT + 3 * pad ≤ physicalMinimum
  hCollar : reserve ≤ collarMargin
  hNativeGap : nativeClear ≤ nativeGap
  hRegularGap : regularClear ≤ nativeGap
  hNativeDepth : scale * (period : ℕ) + nativeGap ≤ nativeDepth
  enlarge : ∀ requested : ℕ, ∃ enlargement : ℕ,
    requested ≤ wideNativeGridScale fineT enlargement ∧
    (period : ℕ) ∣ wideNativeGridScale fineT enlargement ∧ (M : ℕ) ∣ wideNativeGridScale fineT enlargement

structure OrdinaryLateScalars {M : ℕ+} (E : OrdinaryScalarInputs M)
    (qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ) where
  packetGap : ℕ
  receiverDepth : ℕ
  chartFat : ℕ
  arrayGap : ℕ
  enlargement : ℕ
  clear : ℕ
  slack : ℕ
  collarReserve : ℕ
  landingDepth : ℕ
  margin : ℕ
  minimumLead : ℕ
  hPacket : qClear ≤ packetGap
  hReceiverGap : E.receiverClear ≤ packetGap
  hReceiverDepth : E.scale * (M : ℕ) + packetGap ≤ receiverDepth
  hChart : qFat ≤ chartFat
  hChartDepth : receiverDepth ≤ chartFat
  hChartRequired : ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M E.scale E.receiverK packetGap < chartFat
  hChartWall : 4 * E.reserve + (M : ℕ) ≤ chartFat
  hChartReserve : E.reserve < chartFat
  hGap : E.regularClear + 2 * E.reserve ≤ arrayGap
  hRequestedGap : requestedArrayGap ≤ arrayGap
  hMeshPeriod : (E.period : ℕ) ∣ wideNativeGridScale E.fineT enlargement
  hMeshM : (M : ℕ) ∣ wideNativeGridScale E.fineT enlargement
  hMeshChart : chartFat ≤ wideNativeGridScale E.fineT enlargement
  hMeshStationary : stationaryMinimum ≤ wideNativeGridScale E.fineT enlargement
  hMeshGuard : stationaryGuard ≤ wideNativeGridScale E.fineT enlargement
  hMeshShoulder : ordinaryCohortShoulderMesh M E.period E.sourceRadius E.collarCutoff stationaryGuard E.maxPorts
    E.arrayBound E.reserve E.scale E.nativeK E.nativeFat E.regularFat E.regularClear E.nativeGap E.nativeDepth arrayGap
      ≤ wideNativeGridScale E.fineT enlargement
  hMeshWall : 2 * chartFat + (M : ℕ) ≤ wideNativeGridScale E.fineT enlargement
  hMeshCore : E.minimum ≤ wideNativeGridScale E.fineT enlargement
  hMeshRegular : E.regularFat + 2 * E.reserve ≤ wideNativeGridScale E.fineT enlargement
  hMeshArray : footprintPackingWidth (M : ℕ) E.scale arrayGap E.arrayBound ≤ wideNativeGridScale E.fineT enlargement
  hMeshWindow : (projectedOutletWindowWidth E.period E.scale E.nativeK E.nativeGap : ℤ) + 2 * (E.reserve : ℤ)
    ≤ wideNativeGridScale E.fineT enlargement
  hClear : E.guard ≤ (clear : ℤ)
  hStationaryClear : stationaryGuard ≤ clear
  hCollarSlack : E.collarMargin ≤ slack
  hNativeSlack : E.nativeFat + 2 * E.reserve ≤ slack
  hGuardSlack : E.guard ≤ (slack : ℤ)
  hCollarBudget : ∀ j, max stationaryGuard (max E.periodicFat (E.need clear j)) +
    endpointAvoidanceWidth 24 M E.receiverAperture + (E.nodeAperture + slack) ≤ collarReserve
  hMarginRequired : ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M E.scale E.receiverK packetGap < margin
  hLandingReceiver : E.scale * (M : ℕ) + packetGap ≤ landingDepth
  hLandingMargin : margin ≤ landingDepth
  hMeshMargin : wideNativeGridScale E.fineT enlargement ≤ margin
  hLandingNative : E.scale * (E.period : ℕ) + E.nativeGap + 2 * E.reserve ≤ landingDepth
  hMarginChart : chartFat ≤ margin
  hMarginCollar : margin ≤ collarReserve
  hInsetCollar : (chartFat : ℤ) + gridPitch (wideNativeGridScale E.fineT enlargement) +
    (wideNativeGridScale E.fineT enlargement : ℕ) ≤ (collarReserve : ℤ)
  hLead : max (wideNativeGridScale E.fineT enlargement) (E.nativeDepth + 2 * E.reserve) ≤ minimumLead
  hLeadInset : (chartFat : ℤ) + gridPitch (wideNativeGridScale E.fineT enlargement) ≤ (minimumLead : ℤ)

namespace OrdinaryLateScalars

variable {M : ℕ+} {E : OrdinaryScalarInputs M} {qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ}

def mesh (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard) : ℕ :=
  wideNativeGridScale E.fineT L.enlargement

def inset (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard) : ℤ :=
  (L.chartFat : ℤ) + gridPitch L.mesh

theorem choose (E : OrdinaryScalarInputs M) (qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ) :
    Nonempty (OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard) := by
  let extra (gap : ℕ) := max E.minimum (max stationaryGuard
    (ordinaryCohortShoulderMesh M E.period E.sourceRadius E.collarCutoff stationaryGuard E.maxPorts E.arrayBound
      E.reserve E.scale E.nativeK E.nativeFat E.regularFat E.regularClear E.nativeGap E.nativeDepth gap))
  obtain ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h11, h12, h13, h14, hExtra, h15,
    h16, h17, hWin, h19, hGuardClear, h20, h21, h22, h23, hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ :=
    exists_scheduledOrdinaryEvent_distinctOutletLateScales_withExtraMesh M E.period E.scale E.fineT E.reserve
      E.nodeAperture E.collarMargin E.nativeFat qFat qClear E.receiverClear E.receiverK E.nativeK
      E.regularFat E.regularClear E.nativeGap E.nativeDepth E.arrayBound requestedArrayGap
      stationaryMinimum stationaryGuard E.guard E.periodicFat E.need extra E.enlarge
  have hNode : endpointAvoidanceWidth 24 M E.receiverAperture ≤ endpointAvoidanceWidth 24 M E.nodeAperture := by
    unfold endpointAvoidanceWidth
    gcongr
    exact E.hNodeReceiver
  exact ⟨⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h12, h11, h13, h14,
    (le_max_left _ _).trans ((le_max_right _ _).trans hExtra),
    (le_max_right _ _).trans ((le_max_right _ _).trans hExtra), h15, (le_max_left _ _).trans hExtra,
    h16, h17, hWin, h19, hGuardClear, h20, h21, h22,
    (fun j => ((Nat.add_le_add_right (Nat.add_le_add_left hNode _) _)).trans (h23 j)),
    hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩⟩

variable (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)

def travel (maxWidth stationaryWidth stationaryCount : ℕ) : ℕ :=
  paddedWideLandingBudget E.fineT L.enlargement E.nodeAperture (2 * E.maxPorts)
    (E.maxPorts * maxWidth + stationaryCount * stationaryWidth) + 4 * E.fineT + L.landingDepth

def rawWidth (maxWidth stationaryWidth stationaryCount : ℕ) : ℕ :=
  2 * maxWidth + max E.nodeAperture L.collarReserve + (M : ℕ) +
    L.travel maxWidth stationaryWidth stationaryCount + 2 * E.nodeAperture + 2 * L.mesh + 2 + 2 * stationaryGuard

def radiusBound (maxWidth stationaryWidth stationaryBound : ℕ) : ℕ :=
  let raw := L.rawWidth maxWidth stationaryWidth stationaryBound
  let depth := L.minimumLead + (E.maxPorts * raw + stationaryBound * stationaryWidth + 2 * E.maxPorts + 1) *
    (4 * L.mesh) + 3 * L.mesh
  2 * maxWidth + max E.nodeAperture L.collarReserve + (M : ℕ) + L.travel maxWidth stationaryWidth stationaryBound +
    E.nodeAperture + L.mesh + depth + (E.nodeAperture + L.mesh)

def combWidth (maxWidth stationaryWidth stationaryBound : ℕ) : ℕ :=
  let raw := L.rawWidth maxWidth stationaryWidth stationaryBound
  let obs := (E.maxPorts + stationaryBound) * max raw stationaryWidth
  let deck := 2 * E.maxPorts + obs + (2 * E.maxPorts) * raw + (2 * E.maxPorts + 2 * E.maxPorts)
  let spine := 1 + obs + (2 * E.maxPorts + 2 * E.maxPorts)
  2 * L.chartFat + (max deck spine + 2) * (4 * L.mesh)

def roomWidth (maxWidth stationaryWidth stationaryBound roomMargin : ℕ) : ℕ :=
  let raw := L.rawWidth maxWidth stationaryWidth stationaryBound
  2 * roomMargin + (2 * E.maxPorts + ((E.maxPorts + stationaryBound) * max raw stationaryWidth + 2 * E.maxPorts) + 3) *
    (4 * L.mesh)

def physicalNativeGap (maxWidth stationaryWidth stationaryBound : ℕ) : ℕ :=
  L.radiusBound maxWidth stationaryWidth stationaryBound + 2 * L.mesh + 1 + stationaryGuard

def physicalClearanceFloor (maxWidth stationaryWidth stationaryBound bandWidth : ℕ) : ℕ :=
  let radius := L.radiusBound maxWidth stationaryWidth stationaryBound
  let growth := radius + 2 * L.mesh
  2 * growth + 1 + (radius + 4 * L.mesh) + (growth + L.chartFat + 4 * L.mesh) +
    (2 * (E.scale * (M : ℕ) + L.packetGap) + 2 * growth) + (max 1 stationaryGuard + 2 * growth) +
      bandWidth + E.reserve + 1

def ambientWidthFloor (maxWidth stationaryWidth stationaryBound : ℕ) : ℕ :=
  2 * (L.radiusBound maxWidth stationaryWidth stationaryBound + 2 * L.mesh) + 1 +
    L.combWidth maxWidth stationaryWidth stationaryBound + L.chartFat

theorem travel_mono_stationary (maxWidth stationaryWidth : ℕ) :
    Monotone (L.travel maxWidth stationaryWidth) := by
  intro a b h
  unfold travel paddedWideLandingBudget
  dsimp only
  gcongr

theorem rawWidth_mono_stationary (maxWidth stationaryWidth : ℕ) :
    Monotone (L.rawWidth maxWidth stationaryWidth) := by
  intro a b h
  unfold rawWidth
  have hh := L.travel_mono_stationary maxWidth stationaryWidth h
  omega

theorem actualSpatialBudget {ι σ : Type} [Fintype σ] (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start finish : ℤ) (maxWidth stationaryWidth stationaryBound : ℕ)
    (hS : S.card ≤ E.maxPorts) (hStation : Fintype.card σ ≤ stationaryBound) :
    let raw := L.rawWidth maxWidth stationaryWidth (Fintype.card σ)
    let nObs := Fintype.card ↥S + Fintype.card σ
    let nSlots := Fintype.card (Slot S level len start finish)
    let nCuts := Fintype.card (Cut S level len start finish)
    let size := max raw stationaryWidth
    let deck := nCuts + nObs * size + nSlots * raw + (nSlots + nCuts)
    let spine := 1 + nObs * size + (nSlots + nCuts)
    let outerDepth := L.minimumLead + (Fintype.card ↥S * raw + Fintype.card σ * stationaryWidth + nSlots + 1) *
      (4 * L.mesh) + 3 * L.mesh
    let radius := 2 * maxWidth + max E.nodeAperture L.collarReserve + (M : ℕ) +
      L.travel maxWidth stationaryWidth (Fintype.card σ) + E.nodeAperture + L.mesh + outerDepth + (E.nodeAperture + L.mesh)
    radius ≤ L.radiusBound maxWidth stationaryWidth stationaryBound ∧
    (∀ j : Fin 3, 2 * (L.chartFat : ℤ) +
      ((if j = 0 then deck else if j = 2 then spine else 0 : ℕ) + 2) * gridPitch L.mesh ≤
      (L.combWidth maxWidth stationaryWidth stationaryBound : ℤ)) := by
  intro raw nObs nSlots nCuts size deck spine outerDepth radius
  obtain ⟨_, _, hSlots, hCuts⟩ := cohort_room_link_budgets S level len start finish E.maxPorts hS
  have hRaw := L.rawWidth_mono_stationary maxWidth stationaryWidth hStation
  have hTravel := L.travel_mono_stationary maxWidth stationaryWidth hStation
  have hS' : Fintype.card ↥S ≤ E.maxPorts := by simpa using hS
  have hObs : nObs ≤ E.maxPorts + stationaryBound := Nat.add_le_add hS' hStation
  let fullRaw := L.rawWidth maxWidth stationaryWidth stationaryBound
  let obs := (E.maxPorts + stationaryBound) * max fullRaw stationaryWidth
  have hSize : size ≤ max fullRaw stationaryWidth := max_le_max hRaw le_rfl
  have hProd : nObs * size ≤ obs := Nat.mul_le_mul hObs hSize
  have hDeck : deck ≤ 2 * E.maxPorts + obs + (2 * E.maxPorts) * fullRaw + (2 * E.maxPorts + 2 * E.maxPorts) := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hCuts hProd) (Nat.mul_le_mul hSlots hRaw))
      (Nat.add_le_add hSlots hCuts)
  have hSpine : spine ≤ 1 + obs + (2 * E.maxPorts + 2 * E.maxPorts) := by
    exact Nat.add_le_add (Nat.add_le_add_left hProd 1) (Nat.add_le_add hSlots hCuts)
  have hDepth : outerDepth ≤ L.minimumLead + (E.maxPorts * fullRaw + stationaryBound * stationaryWidth + 2 * E.maxPorts + 1) *
      (4 * L.mesh) + 3 * L.mesh := by
    dsimp only [outerDepth]
    gcongr
  refine ⟨?_, ?_⟩
  · dsimp only [radius, radiusBound]
    gcongr
  · intro j
    let d := 2 * E.maxPorts + obs + (2 * E.maxPorts) * fullRaw + (2 * E.maxPorts + 2 * E.maxPorts)
    let s := 1 + obs + (2 * E.maxPorts + 2 * E.maxPorts)
    have h : (if j = 0 then deck else if j = 2 then spine else 0) ≤ max d s := by
      split_ifs
      · exact hDeck.trans (le_max_left _ _)
      · exact hSpine.trans (le_max_right _ _)
      · exact Nat.zero_le _
    have hb := Nat.add_le_add_left (Nat.mul_le_mul_right (4 * L.mesh) (Nat.add_le_add_right h 2)) (2 * L.chartFat)
    simpa only [combWidth, d, s, obs, fullRaw, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, gridPitch] using
      (Int.ofNat_le.mpr hb)

/-- The numerical hypotheses for an actual event, in the same units as its compiler. -/
theorem actualCompilerBounds {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ)
    (B : HalfOpenLatticeBox 3) (maxWidth stationaryWidth stationaryBound bandWidth physicalClearance : ℕ)
    (hS : S.card ≤ E.maxPorts) (hStation : Fintype.card σ ≤ stationaryBound)
    (hBand : finish - start ≤ (bandWidth : ℤ))
    (hClear : L.physicalClearanceFloor maxWidth stationaryWidth stationaryBound bandWidth ≤ physicalClearance)
    (hRoom : ∀ j, (L.ambientWidthFloor maxWidth stationaryWidth stationaryBound : ℤ) ≤ B.upper j - B.lower j) :
    let raw := L.rawWidth maxWidth stationaryWidth (Fintype.card σ)
    let nObs := Fintype.card ↥S + Fintype.card σ
    let nSlots := Fintype.card (Slot S level len start finish)
    let nCuts := Fintype.card (Cut S level len start finish)
    let size := max raw stationaryWidth
    let deck := nCuts + nObs * size + nSlots * raw + (nSlots + nCuts)
    let spine := 1 + nObs * size + (nSlots + nCuts)
    let outerDepth := L.minimumLead + (Fintype.card ↥S * raw + Fintype.card σ * stationaryWidth + nSlots + 1) *
      (4 * L.mesh) + 3 * L.mesh
    let radius := 2 * maxWidth + max E.nodeAperture L.collarReserve + (M : ℕ) +
      L.travel maxWidth stationaryWidth (Fintype.card σ) + E.nodeAperture + L.mesh + outerDepth + (E.nodeAperture + L.mesh)
    let growth := (radius : ℤ) + 2 * L.mesh
    E.reserve < physicalClearance ∧
    2 * (radius + 2 * L.mesh) + 1 ≤ physicalClearance ∧
    radius + 4 * L.mesh ≤ physicalClearance ∧
    growth + L.inset ≤ (physicalClearance : ℤ) ∧
    2 * ((E.scale * M + L.packetGap : ℕ) : ℤ) + growth + growth ≤ (physicalClearance : ℤ) ∧
    max 1 (stationaryGuard : ℤ) + growth + growth ≤ (physicalClearance : ℤ) ∧
    finish - start ≤ (physicalClearance : ℤ) ∧
    growth + 1 + (stationaryGuard : ℤ) ≤ (L.physicalNativeGap maxWidth stationaryWidth stationaryBound : ℤ) ∧
    (∀ j, 2 * growth + 1 ≤ B.upper j - B.lower j) ∧
    (∀ j : Fin 3, 2 * (L.chartFat : ℤ) +
      ((if j = 0 then deck else if j = 2 then spine else 0 : ℕ) + 2) * gridPitch L.mesh ≤ B.upper j - B.lower j) ∧
    (∀ j, (L.chartFat : ℤ) ≤ B.upper j - B.lower j) := by
  intro raw nObs nSlots nCuts size deck spine outerDepth radius growth
  obtain ⟨hR, hComb⟩ := L.actualSpatialBudget S level len start finish maxWidth stationaryWidth stationaryBound hS hStation
  have hR' : (radius : ℤ) ≤ (L.radiusBound maxWidth stationaryWidth stationaryBound : ℤ) :=
    Int.ofNat_le.mpr hR
  have h := hClear
  dsimp only [physicalClearanceFloor] at h
  have h' := Int.ofNat_le.mpr h
  push_cast at h'
  have hNative := show (L.physicalNativeGap maxWidth stationaryWidth stationaryBound : ℤ) =
      (L.radiusBound maxWidth stationaryWidth stationaryBound : ℤ) + 2 * L.mesh + 1 + stationaryGuard by
    simp only [physicalNativeGap, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hInflated (j : Fin 3) := hRoom j
  simp only [ambientWidthFloor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hInflated
  have hCombFloor (j : Fin 3) : (L.combWidth maxWidth stationaryWidth stationaryBound : ℤ) ≤ B.upper j - B.lower j := by
    have h := hInflated j
    have := Int.natCast_nonneg L.chartFat
    have := Int.natCast_nonneg (L.radiusBound maxWidth stationaryWidth stationaryBound)
    have := Int.natCast_nonneg L.mesh
    omega
  have hChartFloor (j : Fin 3) : (L.chartFat : ℤ) ≤ B.upper j - B.lower j := by
    have h := hInflated j
    have := Int.natCast_nonneg (L.combWidth maxWidth stationaryWidth stationaryBound)
    have := Int.natCast_nonneg (L.radiusBound maxWidth stationaryWidth stationaryBound)
    have := Int.natCast_nonneg L.mesh
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => (hComb j).trans (hCombFloor j), hChartFloor⟩
  · omega
  · omega
  · omega
  · dsimp only [growth, inset, gridPitch]
    omega
  · dsimp only [growth]
    push_cast
    omega
  · dsimp only [growth]
    omega
  · omega
  · dsimp only [growth]
    rw [hNative]
    omega
  · intro j
    have h := hInflated j
    have := Int.natCast_nonneg (L.combWidth maxWidth stationaryWidth stationaryBound)
    have := Int.natCast_nonneg L.chartFat
    dsimp only [growth]
    omega

theorem endpointCompartmentBudget {ι σ κ : Type} [Fintype σ] {events side width depth margin outerMargin guard : ℕ}
    {B : HalfOpenLatticeBox 3} {J : Finset κ} {obs : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
    (event : Fin events) (reverse : Bool) (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start finish : ℤ) (height maxWidth stationaryWidth stationaryBound roomMargin : ℕ)
    (hS : S.card ≤ E.maxPorts) (hStation : Fintype.card σ ≤ stationaryBound)
    (hInset : L.inset ≤ (outerMargin : ℤ))
    (hWidth : L.roomWidth maxWidth stationaryWidth stationaryBound roomMargin ≤ side) :
    let raw := L.rawWidth maxWidth stationaryWidth (Fintype.card σ)
    let size := max raw stationaryWidth
    let compartment (z : Cut S level len start finish) := G.room (scheduledEventEndpointTag M event reverse start height z.val)
    (∀ z j, B.lower j + L.inset ≤ (compartment z).lower j ∧ (compartment z).upper j + L.inset ≤ B.upper j) ∧
    (∀ z j, 2 * (roomMargin : ℤ) + ((Fintype.card (Cut S level len start finish) : ℤ) +
      ((Fintype.card ↥S + Fintype.card σ) * size + Fintype.card (Slot S level len start finish) : ℕ) + 3) *
        gridPitch L.mesh ≤ (compartment z).upper j - (compartment z).lower j) := by
  intro raw size compartment
  apply scheduledEventEndpointCompartment_budgets (σ := σ) M event reverse B J obs side width depth margin outerMargin guard
    G S level len start finish height L.mesh L.chartFat roomMargin E.maxPorts stationaryBound raw stationaryWidth hS hStation hInset
  have hRaw := L.rawWidth_mono_stationary maxWidth stationaryWidth hStation
  have hw : (2 * roomMargin +
      (2 * E.maxPorts + ((E.maxPorts + stationaryBound) * size + 2 * E.maxPorts) + 3) * (4 * L.mesh) : ℕ) ≤ side := by
    apply le_trans _ hWidth
    dsimp only [roomWidth]
    have hSize : size ≤ max (L.rawWidth maxWidth stationaryWidth stationaryBound) stationaryWidth := max_le_max hRaw le_rfl
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSize) _) _) _)) _
  simpa only [gridPitch, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Int.ofNat_le.mpr hw)

end OrdinaryLateScalars

end ContinuousRectangleTilings.LiteralCohortTags
