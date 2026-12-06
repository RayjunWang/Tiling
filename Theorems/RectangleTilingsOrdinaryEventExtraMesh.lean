import Theorems.RectangleTilingsOrdinaryEventDistinctOutletBudgets

/-! Permit a further mesh floor fixed by the chosen literal array gap. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
theorem exists_scheduledOrdinaryEvent_lateScales_withExtraMesh
    (M period : ℕ+) (scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear receiverClear
      KH regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum stationaryGuard : ℕ)
    (guard : ℤ) (periodicFat : ℕ) (need : ℕ → Fin 3 → ℕ) (extra : ℕ → ℕ)
    (hEnlarge : ∀ requested : ℕ, ∃ e : ℕ, requested ≤ wideNativeGridScale fineT e ∧
      (period : ℕ) ∣ wideNativeGridScale fineT e ∧ (M : ℕ) ∣ wideNativeGridScale fineT e) :
    ∃ packetGap receiverDepth chartFat arrayGap enlargement clear slack collarReserve landingDepth margin minimumLead : ℕ,
    let mesh := wideNativeGridScale fineT enlargement
    let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale KH packetGap
    let inset := (chartFat : ℤ) + gridPitch mesh
    qClear ≤ packetGap ∧ receiverClear ≤ packetGap ∧ scale * (M : ℕ) + packetGap ≤ receiverDepth ∧
    qFat ≤ chartFat ∧ receiverDepth ≤ chartFat ∧ required < chartFat ∧ 4 * reserve + (M : ℕ) ≤ chartFat ∧ reserve < chartFat ∧
    regularClear + 2 * reserve ≤ arrayGap ∧ actualArrayGap ≤ arrayGap ∧
    (M : ℕ) ∣ mesh ∧ (period : ℕ) ∣ mesh ∧
    chartFat ≤ mesh ∧ stationaryMinimum ≤ mesh ∧ extra arrayGap ≤ mesh ∧ 2 * chartFat + (M : ℕ) ≤ mesh ∧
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
  let packetGap := max qClear receiverClear
  let receiverDepth := scale * (M : ℕ) + packetGap
  let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale KH packetGap
  let chartFat := qFat + receiverDepth + required + 4 * reserve + (M : ℕ) + 1
  let arrayGap := max (regularClear + 2 * reserve) actualArrayGap
  let nativeWindow := projectedOutletWindowWidth period scale KH nativeGap + 2 * reserve
  let request := 2 * chartFat + (M : ℕ) + stationaryMinimum + regularFat + 2 * reserve +
    footprintPackingWidth (M : ℕ) scale arrayGap arrayBound + nativeWindow + extra arrayGap
  obtain ⟨e, hMesh, hMP, hMM⟩ := hEnlarge request
  let mesh := wideNativeGridScale fineT e
  let clear := max guard.toNat stationaryGuard
  let slack := collarMargin + nativeFat + 2 * reserve + clear
  let each (j : Fin 3) := max stationaryGuard (max periodicFat (need clear j)) +
    endpointAvoidanceWidth 24 M nodeAperture + (nodeAperture + slack)
  let collarReserve := (Finset.univ : Finset (Fin 3)).sup each + chartFat + 5 * mesh
  let landingDepth := mesh + receiverDepth + (scale * (period : ℕ) + nativeGap + 2 * reserve)
  let minimumLead := mesh + nativeDepth + 2 * reserve + chartFat + 4 * mesh
  have hClear : guard ≤ (clear : ℤ) := by
    dsimp [clear]
    omega
  have hMarginBudget (j : Fin 3) : each j ≤ collarReserve :=
    (Finset.le_sup (f := each) (Finset.mem_univ j)).trans (by dsimp [collarReserve]; omega)
  have h := hMesh
  change request ≤ mesh at h
  dsimp only [request, chartFat, receiverDepth, nativeWindow] at h
  refine ⟨packetGap, receiverDepth, chartFat, arrayGap, e, clear, slack, collarReserve, landingDepth, mesh, minimumLead,
    le_max_left _ _, le_max_right _ _, le_rfl, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, le_max_right _ _,
    hMM, hMP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hClear, le_max_right _ _, ?_, ?_, ?_, hMarginBudget,
    ?_, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [chartFat, receiverDepth, landingDepth, collarReserve, minimumLead, slack, gridPitch]
    push_cast
    omega

theorem exists_scheduledOrdinaryEvent_distinctOutletLateScales_withExtraMesh
    (M period : ℕ+) (scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear receiverClear
      K KH regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum stationaryGuard : ℕ)
    (guard : ℤ) (periodicFat : ℕ) (need : ℕ → Fin 3 → ℕ) (extra : ℕ → ℕ)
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
    chartFat ≤ mesh ∧ stationaryMinimum ≤ mesh ∧ extra arrayGap ≤ mesh ∧ 2 * chartFat + (M : ℕ) ≤ mesh ∧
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
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h11, h12, hExtra, h13, h14, h15, h16,
    h17, hWin, h19, hGuardClear, h20, h21, h22, h23, hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ :=
    exists_scheduledOrdinaryEvent_lateScales_withExtraMesh M period scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear
      receiverClear (max K KH) regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum
      stationaryGuard guard periodicFat need extra hEnlarge
  have hOrd := Nat.mul_le_mul_left (((32 * 32) ^ 3 + 54 : ℕ))
    (projectedOutletWindowWidth_mono_count M scale packetGap (le_max_left K KH))
  have hNative := projectedOutletWindowWidth_mono_count period scale nativeGap (le_max_right K KH)
  have hNatCast := Int.ofNat_le.mpr hNative
  have hClip : (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤
      wideNativeGridScale fineT enlargement := (add_le_add hNatCast le_rfl).trans hWin
  exact ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hOrd.trans_lt hFat, h7, h8, h9, h10, h11, h12, hExtra, h13, h14, h15, h16,
    h17, hClip, h19, hGuardClear, h20, h21, h22, h23, hOrd.trans_lt hMargin, h25, h26, h27, h28, h29, h30,
    h31, h32, h33⟩

end ContinuousRectangleTilings.LiteralCohortTags
