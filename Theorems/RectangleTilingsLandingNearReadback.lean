import Theorems.RectangleTilingsAlignedNativeLandingEnclosure

/-! Preserve the true lower wall or the full near clearance on the same mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

private theorem exists_exact_nativeNearPlane
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (j : Fin 3)
    (mesh fat : ℕ) (hMesh : 0 < mesh)
    (hNear : openCornerAmbientLo a s G j = 0 ∨ openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ)) :
    ∃ lo : ℤ, openCornerAmbientLo a s G j ≤ lo ∧ lo ≤ 0 ∧
      ((lo = 0 ∧ openCornerAmbientLo a s G j = 0) ∨ lo + (fat : ℤ) ≤ 0) ∧
      (lo = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j lo) := by
  by_cases h : openCornerAmbientLo a s G j = 0
  · exact ⟨0, h.le, le_rfl, Or.inl ⟨rfl, h⟩, Or.inl h.symm⟩
  · let q : ℤ := if s j then a j else -a j
    let v := roundUpMultiple mesh (q + (fat : ℤ))
    obtain ⟨hD, hL, hU⟩ := roundUpMultiple_spec hMesh (q + (fat : ℤ))
    change (mesh : ℤ) ∣ v at hD
    change q + (fat : ℤ) ≤ v at hL
    change v < q + fat + (mesh : ℤ) at hU
    have hn := hNear.resolve_left h
    have hp := Int.natCast_nonneg fat
    refine ⟨q - v, by omega, by omega, Or.inr (by omega), Or.inr ?_⟩
    cases hs : s j
    · have he : physicalChartCut a s j (q - v) = -v := by
        simp [q, physicalChartCut, hs]
        omega
      rw [he]
      exact hD.neg_right
    · have he : physicalChartCut a s j (q - v) = v := by simp [q, physicalChartCut, hs]
      rwa [he]

/-- Select an actual wide landing with the full near margin unless the
native contact is the literal enclosing wall. The existing far receiver
and internal phase plane are retained. -/
theorem exists_alignedNativeLandingEnclosure_withNearReadback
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
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) ∧
      (T : ℤ) ∣ plane ∧ nativeMeshWindow hi f L fat 2 z ∧
      (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z ∧
      R.lower 2 < plane ∧ plane < R.upper 2 ∧
      ((landingDepth : ℤ) + (T : ℤ)) ≤ (if s 2 then plane - R.lower 2 else R.upper 2 - plane) := by
  classical
  intro travel hFar
  obtain ⟨old, hi, z, hOld, hOut, _, hHi, hPhase, _, hPlane, hWindow, hFarZ, hPL, hPU, hDepth⟩ :=
    exists_alignedNativeLandingEnclosure a s G f L T mesh fat extra landingDepth outerDepth hT hMesh hFat hFT hNear hFar
  choose lo hLo hLe hExact hLowPhase using fun j => exists_exact_nativeNearPlane a s G j mesh fat hMesh (hNear j)
  let R := openCornerBox a s lo hi
  have hR : R.IsNestedIn G := by
    intro j
    have ho := hOld j
    have hlo := hLo j
    have hle := hLe j
    have hhi := hHi j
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
  have hp : 0 < z := by
    have hn := Int.natCast_nonneg (openCornerPaddedReach f L extra 2)
    have ht := Int.natCast_nonneg T
    omega
  have hl := hLe 2
  refine ⟨lo, hi, z, hR, hRcv, hExact, hHi, hPhase, hLowPhase, hPlane, hWindow, hFarZ, ?_, ?_, ?_⟩
  · cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] at hPL ⊢ <;> omega
  · cases hs : s 2 <;> simp [openCornerBox, physicalChartCut, hs] at hPU ⊢ <;> omega
  · cases hs : s 2 <;> simpa [openCornerBox, physicalChartCut, hs] using hDepth

end ContinuousRectangleTilings
