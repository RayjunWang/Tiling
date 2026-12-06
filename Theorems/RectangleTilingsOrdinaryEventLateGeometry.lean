import Theorems.RectangleTilingsScheduledEventEndpointRooms
import Theorems.RectangleTilingsPaddedWideLandingBudget
import Theorems.RectangleTilingsProjectedOverlapOutlet

/-! Fix one spatial budget before the literal scheduled cells are selected. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

/-- Actual slot and cut counts are bounded by the original physical count.
One envelope covers the lead radius, ambient mesh labels and endpoint
compartment sizes of every resulting ordinary event. -/
theorem scheduledOrdinaryEvent_uniform_spatial_bounds
    {ι σ : Type} [Fintype σ] (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ)
    (maxPorts stationaryBound maxWidth stationaryWidth mesh nodeAperture carrierMargin travel
      minimumLead chartFat roomMargin stationaryGuard : ℕ) (M : ℕ+)
    (hS : S.card ≤ maxPorts) (hStation : Fintype.card σ ≤ stationaryBound) :
    let slots := Fintype.card (Slot S level len start finish)
    let cuts := Fintype.card (Cut S level len start finish)
    let rawWidth := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + 2 * nodeAperture + 2 * mesh + 2 +
      2 * stationaryGuard
    let size := max rawWidth stationaryWidth
    let observations := Fintype.card ↥S + Fintype.card σ
    let deck := cuts + observations * size + slots * rawWidth + (slots + cuts)
    let spine := 1 + observations * size + (slots + cuts)
    let depth := minimumLead + (Fintype.card ↥S * rawWidth + Fintype.card σ * stationaryWidth + slots + 1) *
      (4 * mesh) + 3 * mesh
    let radius := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + nodeAperture + mesh + depth + (nodeAperture + mesh)
    let maxObs := maxPorts + stationaryBound
    let maxDeck := 2 * maxPorts + maxObs * size + (2 * maxPorts) * rawWidth + (2 * maxPorts + 2 * maxPorts)
    let maxSpine := 1 + maxObs * size + (2 * maxPorts + 2 * maxPorts)
    let maxDepth := minimumLead + (maxPorts * rawWidth + stationaryBound * stationaryWidth + 2 * maxPorts + 1) *
      (4 * mesh) + 3 * mesh
    let maxRadius := 2 * maxWidth + carrierMargin + (M : ℕ) + travel + nodeAperture + mesh + maxDepth + (nodeAperture + mesh)
    let combAtlas := 2 * chartFat + (max maxDeck maxSpine + 2) * (4 * mesh)
    let compartment := 2 * roomMargin + (2 * maxPorts + (maxObs * size + 2 * maxPorts) + 3) * (4 * mesh)
    deck ≤ maxDeck ∧ spine ≤ maxSpine ∧ depth ≤ maxDepth ∧ radius ≤ maxRadius ∧
    (∀ j : Fin 3, 2 * (chartFat : ℤ) +
      ((if j = 0 then deck else if j = 2 then spine else 0 : ℕ) + 2) * gridPitch mesh ≤ (combAtlas : ℤ)) ∧
    2 * (roomMargin : ℤ) + ((cuts : ℤ) + (observations * size + slots : ℕ) + 3) * gridPitch mesh ≤
      (compartment : ℤ) := by
  intro slots cuts rawWidth size observations deck spine depth radius maxObs maxDeck maxSpine maxDepth maxRadius
    combAtlas compartment
  obtain ⟨_, _, hSlots, hCuts⟩ := cohort_room_link_budgets S level len start finish maxPorts hS
  have hs : Fintype.card ↥S ≤ maxPorts := by simpa using hS
  have ho : observations ≤ maxObs := Nat.add_le_add hs hStation
  have hD : deck ≤ maxDeck := by
    dsimp only [deck, maxDeck]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hCuts (Nat.mul_le_mul_right _ ho))
      (Nat.mul_le_mul_right _ hSlots)) (Nat.add_le_add hSlots hCuts)
  have hS' : spine ≤ maxSpine := by
    dsimp only [spine, maxSpine]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ ho) _) (Nat.add_le_add hSlots hCuts)
  have hDP : depth ≤ maxDepth := by
    dsimp only [depth, maxDepth]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ hStation)) hSlots) 1)) _) _
  have hR : radius ≤ maxRadius := by
    dsimp only [radius, maxRadius]
    exact Nat.add_le_add_right (Nat.add_le_add_left hDP _) _
  refine ⟨hD, hS', hDP, hR, ?_, ?_⟩
  · intro j
    have h : (if j = 0 then deck else if j = 2 then spine else 0) ≤ max maxDeck maxSpine := by
      split_ifs
      · exact hD.trans (le_max_left _ _)
      · exact hS'.trans (le_max_right _ _)
      · exact Nat.zero_le _
    have hn := Nat.add_le_add_left (Nat.mul_le_mul_right (4 * mesh) (Nat.add_le_add_right h 2)) (2 * chartFat)
    simp only [combAtlas, gridPitch]
    exact_mod_cast hn
  · have hSlots' : observations * size + slots ≤ maxObs * size + 2 * maxPorts :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ho) hSlots
    have h := Nat.add_le_add_left (Nat.mul_le_mul_right (4 * mesh)
      (Nat.add_le_add_right (Nat.add_le_add hCuts hSlots') 3)) (2 * roomMargin)
    simp only [compartment, gridPitch]
    exact_mod_cast h

/-- All common late sizes can be increased after the output source
count is fixed. The fixed native aperture and early wall collar are
parameters, so they do not grow with the stationary registry. -/
theorem exists_scheduledOrdinaryEvent_lateScales
    (M period : ℕ+) (scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear receiverClear
      KH regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum stationaryGuard : ℕ)
    (guard : ℤ) (periodicFat : ℕ) (need : ℕ → Fin 3 → ℕ)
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
  let packetGap := max qClear receiverClear
  let receiverDepth := scale * (M : ℕ) + packetGap
  let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale KH packetGap
  let chartFat := qFat + receiverDepth + required + 4 * reserve + (M : ℕ) + 1
  let arrayGap := max (regularClear + 2 * reserve) actualArrayGap
  let nativeWindow := projectedOutletWindowWidth period scale KH nativeGap + 2 * reserve
  let request := 2 * chartFat + (M : ℕ) + stationaryMinimum + regularFat + 2 * reserve +
    footprintPackingWidth (M : ℕ) scale arrayGap arrayBound + nativeWindow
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
    hMM, hMP, ?_, ?_, ?_, ?_, ?_, ?_, hClear, le_max_right _ _, ?_, ?_, ?_, hMarginBudget,
    ?_, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [chartFat, receiverDepth, landingDepth, collarReserve, minimumLead, slack, gridPitch]
    push_cast
    omega

end ContinuousRectangleTilings.LiteralCohortTags
