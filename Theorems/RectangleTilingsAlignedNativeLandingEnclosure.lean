import Theorems.RectangleTilingsPaddedWideLandingBudget
import Theorems.RectangleTilingsNativeTrackReserve

/-! Literal coarse enclosure and internal native delivery plane. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Round the actual enclosure on the coarse mesh while retaining any
attached near wall. The internal landing plane is on the fine mesh
and has room on both sides for the actual native track and the later
wide window. The outer receiver reserve lies beyond the rounded wall. -/
theorem exists_alignedNativeLandingEnclosure
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (T mesh fat extra landingDepth outerDepth : ℕ)
    (hT : 0 < T) (hMesh : 0 < mesh) (hFat : 0 < fat) (hFT : fat ≤ T)
    (hNear : ∀ j, openCornerAmbientLo a s G j = 0 ∨
      openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ)) :
    let travel := extra + 4 * T + landingDepth
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi a s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox a s lo hi
      let plane := physicalChartCut a s 2 z
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) ∧
      (T : ℤ) ∣ plane ∧ nativeMeshWindow hi f L fat 2 z ∧
      (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z ∧
      R.lower 2 < plane ∧ plane < R.upper 2 ∧
      ((landingDepth : ℤ) + (T : ℤ)) ≤ (if s 2 then plane - R.lower 2 else R.upper 2 - plane) := by
  intro travel hFar
  obtain ⟨lo, hi, hR, hOut, hLo, hHi, hHighPhase, hLowPhase⟩ :=
    exists_openCornerReceiverReservation a s G f L mesh fat travel outerDepth hMesh hFat hNear hFar
  let floor := (openCornerPaddedReach f L extra 2 : ℤ) + 2 * (T : ℤ) + fat
  obtain ⟨z, hz, hTop, hPeriod⟩ := exists_nativeMeshCut_inward a s 2 T hT floor
  have hPadded : (openCornerPaddedReach f L extra 2 : ℤ) = (openCornerReach f L 2 : ℤ) := by
    simp [openCornerPaddedReach]
  have hZ : (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z := by
    have ht := Int.natCast_pos.mpr hT
    have hf := Int.natCast_nonneg fat
    dsimp [floor] at hz
    omega
  have hRemain : z + (landingDepth : ℤ) + (T : ℤ) ≤ hi 2 := by
    have h := (hHi 2).1
    dsimp only [travel] at h
    push_cast at h
    dsimp only [floor] at hTop
    have he := Int.natCast_nonneg extra
    omega
  have hWindow : nativeMeshWindow hi f L fat 2 z := by
    right
    have ht := Int.natCast_nonneg T
    have he := Int.natCast_nonneg extra
    have hD := Int.natCast_nonneg landingDepth
    have hFT' := Int.ofNat_le.mpr hFT
    dsimp only [floor] at hz
    exact ⟨by omega, by omega⟩
  have hlo0 : lo 2 ≤ 0 := by rcases hLo 2 with h | h <;> omega
  have hLZ : lo 2 < z := by
    have hz0 : (0 : ℤ) ≤ openCornerPaddedReach f L extra 2 := Int.natCast_nonneg _
    have ht := Int.natCast_nonneg T
    omega
  have hZH : z < hi 2 := by
    have ht := Int.natCast_pos.mpr hT
    have hDepth := Int.natCast_nonneg landingDepth
    omega
  refine ⟨lo, hi, z, hR, hOut, hLo, fun j => (hHi j).1, hHighPhase, hLowPhase, hPeriod, hWindow, hZ, ?_⟩
  cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] <;> omega

end ContinuousRectangleTilings
