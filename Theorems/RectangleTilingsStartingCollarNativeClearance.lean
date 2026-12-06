import Theorems.RectangleTilingsStartingColumnCollarGeometry
import Theorems.RectangleTilingsNativeLandingPlacement
import Theorems.RectangleTilingsNativePathContacts

/-! The starting collar fits before the actual native G escape. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every one of the literal seven G-path boxes is beyond y = L_y.
In particular widening the late room cannot enter an early collar
when the actual outward span pays for the widening. -/
theorem FixedApertureBentExit.startingPathBox_outward
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span) (k : Fin 7) :
    let a := openCornerAnchor F s
    let B := X.nativePathBox R wing plane k
    if s 1 then B.upper 1 ≤ a 1 - (L 1 : ℤ) else a 1 + (L 1 : ℤ) ≤ B.lower 1 := by
  intro a B
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame : X.far 1 = X.native.site 1 := X.same 1 (by rw [hTurn]; decide)
  have hRoom := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
  have hT := Int.natCast_nonneg T
  have hf := Int.natCast_nonneg (f 1)
  have hSpan := Int.ofNat_le.mpr hWing
  change (if s 1 then (placedGridRoom T X.far).upper 1 = a 1 - ((openCornerReach f L 1 : ℤ) + X.native.span)
    else (placedGridRoom T X.far).lower 1 = a 1 + ((openCornerReach f L 1 : ℤ) + X.native.span)) at hRoom
  cases hs : s 1 <;>
    simp only [hs, Bool.false_eq_true, if_false, if_true, placedGridRoom,
      openCornerReach, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add] at hRoom ⊢
  all_goals
    fin_cases k <;>
      simp [B, FixedApertureBentExit.nativePathBox, StackedPhysicalExit.literalArmCore,
        StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, openCornerReach,
        placedGridBend, nativeDeliveryColumn, nativeLandingRoom, HalfOpenLatticeBox.axisSlab,
        hTurn, placedGridRoom, placedGridCore, hs, ← hSame, Nat.cast_add, a] at hRoom ⊢ <;> omega

/-- The full expanded G terminal and its continuation are physically
disjoint. The continuation also keeps the claimed clearance from
the actual persistent F on the original absorption-normal axis. -/
theorem FixedApertureBentExit.startingCollar_disjoint_and_clear
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (hWing : wing ≤ X.native.span)
    (w u : Fin 2 → ℕ) (clearance : ℤ)
    (hY : f 1 + w 0 ≤ L 1) (hClear : clearance ≤ (L 1 : ℤ) - f 1) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    (∀ p, Disjoint (C.upperPiece p).finsetCells (X.nativePathCore R wing plane)) ∧
      ∀ k, (X.nativePathBox R wing plane k).SeparatedBy C.original.footprint clearance := by
  intro C
  let a := openCornerAnchor F s
  let B := X.nativePathBox R wing plane
  have hOut (k : Fin 7) : if s 1 then (B k).upper 1 ≤ a 1 - (L 1 : ℤ)
      else a 1 + (L 1 : ℤ) ≤ (B k).lower 1 := X.startingPathBox_outward R wing plane hWing k
  have hBefore (p : Fin 5) {x : Site 3} (hx : x ∈ (C.upperPiece p).finsetCells) :
      openCornerCoordinate a s x 1 < L 1 := by
    change openCornerCoordinate (openCornerAnchor F s) s x 1 < L 1
    have hy := Int.ofNat_le.mpr hY
    have hw := Int.natCast_nonneg (w 0)
    fin_cases p <;>
      simp [C, StartingColumnCollar.upperPiece, StartingColumnCollar.face, StartingColumnCollar.corner,
        StartingColumnCollar.far, mem_openCornerRect, Nat.cast_add] at hx <;> omega
  refine ⟨?_, ?_⟩
  · intro p
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [← X.nativePathBox_cover R wing plane] at hy
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hy
    have h1 := ((B k).mem_finsetCells_iff x).mp hk 1
    have h2 := hOut k
    have h3 := hBefore p hx
    cases hs : s 1 <;> simp [hs, openCornerCoordinate] at h2 h3 <;> omega
  · intro k
    refine ⟨1, ?_⟩
    have hh := hOut k
    cases hs : s 1 <;>
      simp [C, a, B, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox, hs] at hh ⊢ <;>
      omega

end ContinuousRectangleTilings
