import Theorems.RectangleTilingsLandingNearReadback

/-! Bound the actual inner landing independently of its late outgoing ray. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

private theorem exists_bounded_nativeNearPlane
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (j : Fin 3)
    (mesh fat : ℕ) (hMesh : 0 < mesh)
    (hNear : openCornerAmbientLo a s G j = 0 ∨ openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ)) :
    ∃ lo : ℤ, openCornerAmbientLo a s G j ≤ lo ∧ -(fat : ℤ) - (mesh : ℤ) ≤ lo ∧ lo ≤ 0 ∧
      ((lo = 0 ∧ openCornerAmbientLo a s G j = 0) ∨ lo + (fat : ℤ) ≤ 0) ∧
      (lo = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j lo) := by
  by_cases h : openCornerAmbientLo a s G j = 0
  · have hf := Int.natCast_nonneg fat
    have hm := Int.natCast_nonneg mesh
    exact ⟨0, h.le, by omega, le_rfl, Or.inl ⟨rfl, h⟩, Or.inl h.symm⟩
  · let q : ℤ := if s j then a j else -a j
    let v := roundUpMultiple mesh (q + (fat : ℤ))
    obtain ⟨hD, hL, hU⟩ := roundUpMultiple_spec hMesh (q + (fat : ℤ))
    change (mesh : ℤ) ∣ v at hD
    change q + (fat : ℤ) ≤ v at hL
    change v < q + fat + (mesh : ℤ) at hU
    have hn := hNear.resolve_left h
    have hp := Int.natCast_nonneg fat
    refine ⟨q - v, by omega, by omega, by omega, Or.inr (by omega), Or.inr ?_⟩
    cases hs : s j
    · have he : physicalChartCut a s j (q - v) = -v := by
        simp [q, physicalChartCut, hs]
        omega
      rw [he]
      exact hD.neg_right
    · have he : physicalChartCut a s j (q - v) = v := by simp [q, physicalChartCut, hs]
      rwa [he]

/-- The actual selected inner width is bounded using the local padded
track parameters alone. The outer reserve can then be made as long as
needed for the later private-lead search. -/
theorem exists_boundedAlignedNativeLandingEnclosure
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
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo a s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) ∧
      (T : ℤ) ∣ plane ∧ nativeMeshWindow hi f L fat 2 z ∧
      (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z ∧
      R.lower 2 < plane ∧ plane < R.upper 2 ∧
      ((landingDepth : ℤ) + (T : ℤ)) ≤ (if s 2 then plane - R.lower 2 else R.upper 2 - plane) := by
  classical
  intro travel hFar
  obtain ⟨old, hi, hOld, hOut, _, hHi, hPhase, _⟩ :=
    exists_openCornerReceiverReservation a s G f L mesh fat travel outerDepth hMesh hFat hNear hFar
  choose lo hLo hLoBounds hLe hExact hLowPhase using fun j =>
    exists_bounded_nativeNearPlane a s G j mesh fat hMesh (hNear j)
  let R := openCornerBox a s lo hi
  have hR : R.IsNestedIn G := by
    intro j
    have ho := hOld j
    have hlo := hLo j
    have hle := hLe j
    have hhi := (hHi j).1
    have ht := Int.natCast_nonneg travel
    have hnr := Int.natCast_nonneg (openCornerReach f L j)
    have hp := Int.natCast_pos.mpr hFat
    cases hs : s j <;> simp [R, openCornerBox, openCornerAmbientLo, hs] at ho hlo ⊢ <;> omega
  have hRcv : (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G := by
    intro j
    by_cases hj : j = 2
    · subst j
      have hh := hOut 2
      cases hs : s 2 <;> simpa [R, nativeFarReceiver, HalfOpenLatticeBox.axisSlab, openCornerBox, hs] using hh
    · simpa only [nativeFarReceiver, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hR j
  have hSpan (j : Fin 3) : R.upper j - R.lower j ≤
      (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh := by
    have hl := hLoBounds j
    have hh := (hHi j).2
    rw [show R.upper j - R.lower j = hi j - lo j from openCornerBox_width a s lo hi j]
    omega
  let floor := (openCornerPaddedReach f L extra 2 : ℤ) + 2 * (T : ℤ) + fat
  obtain ⟨z, hz, hTop, hPeriod⟩ := exists_nativeMeshCut_inward a s 2 T hT floor
  have hPadded : (openCornerPaddedReach f L extra 2 : ℤ) = (openCornerReach f L 2 : ℤ) := by
    simp [openCornerPaddedReach]
  have hZ : (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z := by
    have ht := Int.natCast_pos.mpr hT
    have hf := Int.natCast_nonneg fat
    dsimp only [floor] at hz
    omega
  have hRemain : z + (landingDepth : ℤ) + (T : ℤ) ≤ hi 2 := by
    have h := (hHi 2).1
    change (openCornerReach f L 2 : ℤ) + ((extra + 4 * T + landingDepth : ℕ) : ℤ) + (fat : ℤ) ≤ hi 2 at h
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
  have hLZ : lo 2 < z := by
    have hn := Int.natCast_nonneg (openCornerPaddedReach f L extra 2)
    have hl := hLe 2
    have ht := Int.natCast_nonneg T
    omega
  have hZH : z < hi 2 := by
    have ht := Int.natCast_pos.mpr hT
    have hd := Int.natCast_nonneg landingDepth
    omega
  refine ⟨lo, hi, z, hR, hRcv, hExact, fun j => (hHi j).1, hSpan, hPhase, hLowPhase, hPeriod, hWindow, hZ, ?_⟩
  cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] <;> omega

end ContinuousRectangleTilings
