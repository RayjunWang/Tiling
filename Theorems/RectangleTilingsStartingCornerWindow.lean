import Theorems.RectangleTilingsStartingCollarResidual
import Theorems.RectangleTilingsNativeFreeCornerWindow

/-! The literal far corner remains free after starting-column protection. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- The free receiver window is a literal one-layer corner of the
native room. The starting wrapper lies entirely before the landing
cut, so the same wide corner works after it is reserved. -/
theorem FixedApertureBentExit.startingFreeCornerWindow_geometry
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (R : HalfOpenLatticeBox 3) (wing : ℕ) (level width : ℤ)
    (hW : 0 < width) (hR : ∀ j ≠ (2 : Fin 3), R.lower j + width ≤ R.upper j)
    (hCutL : R.lower 2 < level) (hCutU : level < R.upper 2)
    (hBand : ∀ x ∈ (OpenCornerExteriorMode.startingParked.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      (X.native.bentTrackCells X.far 0 : Set (Site 3)), if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level)
    (hClear : R.lower 0 + width ≤ (nativeLandingRoom R T wing X.far (s 2) level).lower 0)
    (hLevel : if s 2 then level + (f 2 : ℤ) + w 1 ≤ openCornerAnchor F s 2
      else openCornerAnchor F s 2 + (f 2 : ℤ) + w 1 ≤ level) :
    let W := nativeFreeCornerWindow R (s 2) width
    let U := cohortCommonExterior R Finset.univ (X.startingLandingBoxes w u R wing level)
    W.IsNestedIn R ∧ (∀ j, W.lower j < W.upper j) ∧
      (if s 2 then W.lower 2 = R.lower 2 else W.upper 2 = R.upper 2) ∧
      (∀ j ≠ (2 : Fin 3), W.lower j = R.lower j ∧ W.upper j = R.lower j + width) ∧
      W.finsetCells ⊆ U := by
  intro W U
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  obtain ⟨hn, hp, hf, ht, hBase⟩ := nativeFreeCornerWindow_geometry .startingParked F R f L s
    (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level width hW hR hCutL hCutU
    (by simpa only [hTurn, exists_const] using hBand) (fun _ => hClear)
  refine ⟨hn, hp, hf, ht, ?_⟩
  intro x hx
  change x ∈ cohortCommonExterior R Finset.univ (X.startingLandingBoxes w u R wing level)
  rw [X.startingLandingExterior_eq_sdiff]
  refine Finset.mem_sdiff.mpr ⟨hBase hx, ?_⟩
  intro hw
  have hFace := (W.mem_finsetCells_iff x).mp hx 2
  simp only [StartingColumnCollar.freeWrapper, mem_openCornerRect] at hw
  have hZ := hw.2.2.2
  cases hs : s 2 <;>
    simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, openCornerCoordinate, hs, Nat.cast_add] at hZ hFace hLevel <;>
    omega

end ContinuousRectangleTilings
