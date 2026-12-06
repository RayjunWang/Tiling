import Theorems.RectangleTilingsStartingCollarTrimmedInput
import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsStartingCollarNativeClearance
import Theorems.RectangleTilingsNativePathChart

/-! The actual ordinary upper chart of a starting-column cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Glue the two literal trimmed G slabs to the seven native path boxes
at the unchanged physical aperture. The assigned broad landing room
survives as a marked chart cell. -/
theorem FixedApertureBentExit.exists_startingOrdinaryCapChart
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (w u : Fin 2 → ℕ) (fat : ℕ)
    (hT : fat ≤ T) (hPad : fat ≤ pad) (hF : ∀ j, fat ≤ f j) (hX : f 0 + fat ≤ L 0)
    (hY : f 1 + w 0 + fat ≤ L 1) (hZ : f 2 + w 1 + fat ≤ L 2)
    (hSpan : fat ≤ X.native.span) (hTurn : fat ≤ turnMargin) (hWing : wing ≤ X.native.span) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis 1)
    (fat : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (fat : ℤ) ≤ plane - R.lower 2 else (fat : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    ∃ A : ExteriorFatChart fat (C.remainingG ∪ X.nativePathCore R wing plane),
      A.count ≤ 9 ∧ ∃ v : Fin A.count, A.cell v = nativeLandingRoom R T wing X.far (s 2) plane := by
  intro C before enter hBefore hLanding hIn hClear
  let D := X.nativePathChart R wing plane fat (by decide) hT hPad (hF 1) hX hSpan hTurn
    hBefore hLanding hIn hClear
  have hN : D.count = 7 := rfl
  let first : Fin D.count := ⟨0, by rw [hN]; decide⟩
  let last : Fin D.count := ⟨6, by rw [hN]; decide⟩
  let A := X.startingTrimmedGInputChart w u fat hT hF ((Nat.le_add_right _ _).trans hX) hY hZ
  have hA : CohortInputBoxChart (fat : ℤ) C.remainingG (D.cell first) := A
  have hY' : f 1 + w 0 ≤ L 1 := (Nat.le_add_right _ _).trans hY
  have hGap : (0 : ℤ) ≤ (L 1 : ℤ) - f 1 := by
    have hh := Int.ofNat_le.mpr hY'
    have hw := Int.natCast_nonneg (w 0)
    omega
  have hPart := (X.startingCollar_disjoint_and_clear R wing plane hWing w u 0 hY' hGap).1
  have hApart : Disjoint C.remainingG (X.nativePathCore R wing plane) :=
    Finset.disjoint_union_left.mpr ⟨hPart 3, hPart 4⟩
  obtain ⟨Y, hCount, hLast⟩ := CohortInputBoxChart.attach_nativePath D first last hA hApart
  have hLast' : D.cell last = nativeLandingRoom R T wing X.far (s 2) plane := rfl
  exact ⟨Y, by have h := hA.count_le; omega, by simpa only [hLast'] using hLast⟩

end ContinuousRectangleTilings
