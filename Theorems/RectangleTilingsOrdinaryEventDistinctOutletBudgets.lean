import Theorems.RectangleTilingsOrdinaryEventLateGeometry

/-! The ordinary output and native receiver windows have separate counts
and periods. Choose one actual late mesh that bounds both. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

theorem projectedOutletWindowWidth_mono_count (M scale gap : ℕ) :
    Monotone (fun k => projectedOutletWindowWidth M scale k gap) := by
  intro a b h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem exists_ordinaryEvent_earlyAperture (guard : ℤ)
    (nativeFat nativeClear regularClear reserve receiverAperture minimum scaledPeriod : ℕ) :
    ∃ nodeAperture nativeGap nativeDepth : ℕ,
      0 < nodeAperture ∧ receiverAperture ≤ nodeAperture ∧ reserve < nodeAperture ∧
      max (nativeFat + 2 * reserve) minimum ≤ nodeAperture ∧ guard ≤ (nodeAperture : ℤ) ∧
      nativeClear ≤ nativeGap ∧ regularClear ≤ nativeGap ∧ scaledPeriod + nativeGap ≤ nativeDepth := by
  let node := receiverAperture + reserve + (nativeFat + 2 * reserve) + minimum + guard.toNat + 1
  let gap := max nativeClear regularClear
  refine ⟨node, gap, scaledPeriod + gap, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, le_max_right _ _, le_rfl⟩
  · dsimp [node]
    omega
  · dsimp [node]
    omega
  · dsimp [node]
    omega
  · dsimp [node]
    omega
  · have hh : guard ≤ (guard.toNat : ℤ) := by omega
    dsimp [node]
    omega

theorem exists_scheduledOrdinaryEvent_distinctOutletLateScales
    (M period : ℕ+) (scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear receiverClear
      K KH regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum stationaryGuard : ℕ)
    (guard : ℤ) (periodicFat : ℕ) (need : ℕ → Fin 3 → ℕ)
    (hEnlarge : ∀ requested : ℕ, ∃ e : ℕ, requested ≤ wideNativeGridScale fineT e ∧
      (period : ℕ) ∣ wideNativeGridScale fineT e ∧ (M : ℕ) ∣ wideNativeGridScale fineT e) :
    ∃ packetGap receiverDepth chartFat arrayGap enlargement clear slack collarReserve landingDepth margin minimumLead : ℕ,
    let mesh := wideNativeGridScale fineT enlargement
    let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale K packetGap
    let inset := (chartFat : ℤ) + gridPitch mesh
    qClear ≤ packetGap ∧ receiverClear ≤ packetGap ∧ scale * (M : ℕ) + packetGap ≤ receiverDepth ∧
    qFat ≤ chartFat ∧ receiverDepth ≤ chartFat ∧ required < chartFat ∧ 4 * reserve + (M : ℕ) ≤ chartFat ∧ reserve < chartFat ∧
    regularClear + 2 * reserve ≤ arrayGap ∧ actualArrayGap ≤ arrayGap ∧
    (M : ℕ) ∣ mesh ∧ (period : ℕ) ∣ mesh ∧
    chartFat ≤ mesh ∧ stationaryMinimum ≤ mesh ∧ 2 * chartFat + (M : ℕ) ≤ mesh ∧
    regularFat + 2 * reserve ≤ mesh ∧ footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh ∧
    (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh ∧
    guard ≤ (clear : ℤ) ∧ stationaryGuard ≤ clear ∧ collarMargin ≤ slack ∧ nativeFat + 2 * reserve ≤ slack ∧
    guard ≤ (slack : ℤ) ∧
    (∀ j, max stationaryGuard (max periodicFat (need clear j)) +
      endpointAvoidanceWidth 24 M nodeAperture + (nodeAperture + slack) ≤ collarReserve) ∧
    required < margin ∧ scale * (M : ℕ) + packetGap ≤ landingDepth ∧ margin ≤ landingDepth ∧
    mesh ≤ margin ∧ scale * (period : ℕ) + nativeGap + 2 * reserve ≤ landingDepth ∧
    chartFat ≤ margin ∧ margin ≤ collarReserve ∧ inset + mesh ≤ (collarReserve : ℤ) ∧
    max mesh (nativeDepth + 2 * reserve) ≤ minimumLead ∧ inset ≤ (minimumLead : ℤ) := by
  obtain ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, hWin, h19, hGuardClear, h20, h21, h22, h23, hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ :=
    exists_scheduledOrdinaryEvent_lateScales M period scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear
      receiverClear (max K KH) regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum
      stationaryGuard guard periodicFat need hEnlarge
  have hOrd := Nat.mul_le_mul_left (((32 * 32) ^ 3 + 54 : ℕ))
    (projectedOutletWindowWidth_mono_count M scale packetGap (le_max_left K KH))
  have hNative := projectedOutletWindowWidth_mono_count period scale nativeGap (le_max_right K KH)
  have hNatCast := Int.ofNat_le.mpr hNative
  have hClip : (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤
      wideNativeGridScale fineT enlargement := (add_le_add hNatCast le_rfl).trans hWin
  exact ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hOrd.trans_lt hFat, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, hClip, h19, hGuardClear, h20, h21, h22, h23, hOrd.trans_lt hMargin, h25, h26, h27, h28, h29, h30,
    h31, h32, h33⟩

end ContinuousRectangleTilings.LiteralCohortTags
