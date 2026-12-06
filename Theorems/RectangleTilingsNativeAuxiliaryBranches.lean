import Theorems.RectangleTilingsStartingOrdinaryCapChart

/-! Uniform chart inputs for ordinary and trimmed native branches. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- One actual seven-piece native path, marked at its unchanged input arm
and broad far landing. Its input is the literal F box or two G slabs. -/
structure NativeAuxiliaryBranch (fat : ℕ) (input path : Finset (Site 3))
    (landing : HalfOpenLatticeBox 3) where
  chart : ExteriorFatChart fat path
  first : Fin chart.count
  last : Fin chart.count
  inputChart : CohortInputBoxChart fat input (chart.cell first)
  last_eq : chart.cell last = landing
  count_le : chart.count ≤ 7

/-- Read the actual early native path and its ordinary or collar-trimmed
terminal as one uniform input for the upper auxiliary coating. -/
theorem FixedApertureBentExit.exists_nativeAuxiliaryBranch
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (fat : ℕ)
    (hAxis : axis ≠ 2) (hT : fat ≤ T) (hPad : fat ≤ pad) (hF : ∀ j, fat ≤ f j)
    (hL : ∀ j, f j + fat ≤ L j) (hSpan : fat ≤ X.native.span) (hTurn : fat ≤ turnMargin) :
    let a := openCornerAnchor F s
    let A := openCornerArenas a s f L
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    let path := X.nativePathCore R wing plane
    let landing := nativeLandingRoom R T wing X.far (s 2) plane
    (fat : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (fat : ℤ) ≤ plane - R.lower 2 else (fat : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    Nonempty (NativeAuxiliaryBranch fat (if axis = 0 then A.footprint.finsetCells else A.gTerminal) path landing) ∧
    (axis = 1 → ∀ w u : Fin 2 → ℕ, f 1 + w 0 + fat ≤ L 1 → f 2 + w 1 + fat ≤ L 2 →
      let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
      Nonempty (NativeAuxiliaryBranch fat C.remainingG path landing)) := by
  intro a A before enter path landing hDepth hLanding hSide hSafe
  let B := X.nativePathChart R wing plane fat hAxis hT hPad (hF 1) (hL 0) hSpan hTurn
    hDepth hLanding hSide hSafe
  have hCount : B.count = 7 := rfl
  let first : Fin B.count := ⟨0, by rw [hCount]; decide⟩
  let last : Fin B.count := ⟨6, by rw [hCount]; decide⟩
  have hFirst : B.cell first = X.native.literalArmCore := rfl
  have hLast : B.cell last = landing := rfl
  have hChoice : axis = 0 ∨ axis = 1 := by
    have h : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := by decide
    exact h axis hAxis
  have hWeak (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hL j)
  constructor
  · refine ⟨⟨B, first, last, ?_, hLast, hCount.le⟩⟩
    rw [hFirst]
    by_cases h : axis = 0
    · subst axis
      exact X.literalFInputChart fat hT hF
    · have h1 : axis = 1 := hChoice.resolve_left h
      subst axis
      exact X.literalGInputChart fat hT hF hWeak (hL 1) (hL 2)
  · intro h w u hY hZ C
    refine ⟨⟨B, first, last, ?_, hLast, hCount.le⟩⟩
    rw [hFirst]
    subst axis
    exact X.startingTrimmedGInputChart w u fat hT hF (hWeak 0) hY hZ

end ContinuousRectangleTilings
