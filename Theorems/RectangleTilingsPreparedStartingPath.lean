import Theorems.RectangleTilingsPreparedStartingReceiverNear
import Theorems.RectangleTilingsPreparedNativePaths

/-! Both positive pieces use the actual G remainder selected by the starting collar. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The prepared starting receiver's exact band, collar and depths
certify both the periodic lower path and an upper native branch whose
input is the actual trimmed G terminal. -/
theorem FixedApertureBentExit.exists_preparedStartingPathCertificates
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (M fat pathWidth wing : ℕ) (plane : ℤ) (w u : Fin 2 → ℕ)
    (hMT : M ∣ T) (hMW : M ∣ wing)
    (hT : max fat pathWidth ≤ T) (hPad : max fat pathWidth ≤ pad)
    (hf : ∀ j, max fat pathWidth ≤ f j) (hFL : ∀ j, f j + max fat pathWidth ≤ L j)
    (hTurn : max fat pathWidth ≤ turnMargin) (hSpan : max fat pathWidth ≤ X.native.span)
    (hW₁ : f 1 + w 0 + fat ≤ L 1) (hW₂ : f 2 + w 1 + fat ≤ L 2) :
    let a := openCornerAnchor F s
    let old := (OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
      (X.native.bentTrackCells X.far 0 : Set (Site 3))
    let before := nativeBeforeLanding R (s 2) plane
    let land := nativeLandingRoom R T wing X.far (s 2) plane
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    (∀ x ∈ old, if s 2 then plane + 1 ≤ x 2 else x 2 + 1 < plane) →
    Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
    (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then ((max fat pathWidth : ℕ) : ℤ) ≤ plane - R.lower 2 else
      ((max fat pathWidth : ℕ) : ℤ) ≤ R.upper 2 - plane) →
    let path := X.nativePathCore R wing plane
    Nonempty (CohortCoreCover M pathWidth path) ∧
      Nonempty (NativeAuxiliaryBranch fat C.remainingG path land) := by
  intro a old before land C hBand hClear hDepth hLand path
  let mode := OpenCornerExteriorMode.startingParked
  let axis : Unit → Fin 3 := fun _ => 1
  let Y : ∀ t : Unit, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) cut :=
    fun _ => X
  have hTag (j : Fin 3) : mode.hasExit j ↔ ∃ t : Unit, axis t = j := by
    fin_cases j <;> simp [mode, axis, OpenCornerExteriorMode.hasExit]
  have hOld :
      ((mode.nativeObstacle a s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (Y t).native.bentTrackCells (Y t).far (openCornerTurnAxis (axis t))}) = old := by
    ext x
    simp [mode, axis, Y, old, openCornerTurnAxis]
  obtain ⟨hLower, _, hUpper⟩ := exists_preparedNativePathCertificates banned mode F R f L s axis (fun _ => cut)
    Y M fat pathWidth wing plane hMT hMW hT hPad hf hFL hTurn (fun _ => hSpan) hTag
    (fun x hx => by
      have h := hBand x (hOld ▸ hx)
      cases hs : s 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega)
    (fun _ => hOld.symm ▸ hClear)
    (fun _ => (Int.ofNat_le.mpr hT).trans hDepth) hLand ()
  exact ⟨hLower, hUpper rfl w u hW₁ hW₂⟩

end ContinuousRectangleTilings
