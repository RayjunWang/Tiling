import Theorems.RectangleTilingsNativePathEnclosure
import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsGuardNeighborhood

/-! The direct starting exits avoid the actual remaining G terminal and its bent path. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Every literal starting collar cell lies below its selected y edge
in the corner chart, even on a reflected wall. -/
theorem StartingColumnCollar.directBase_turn_coordinate_lt
    (C : StartingColumnCollar) {x : Site 3} (hx : x ∈ C.directBase) :
    openCornerCoordinate C.anchor C.reflected x 1 <
      (C.footprintWidth 1 : ℤ) + (C.collarWidth 0 : ℤ) := by
  have hw := Int.natCast_nonneg (C.collarWidth 0)
  simp only [directBase, Finset.mem_union, face, corner, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_openCornerRect, Nat.cast_add] at hx
  omega

theorem StartingColumnCollar.remainingG_free_coordinate_lt
    (C : StartingColumnCollar) {x : Site 3} (hx : x ∈ C.remainingG) :
    openCornerCoordinate C.anchor C.reflected x 0 < (C.footprintWidth 0 : ℤ) := by
  simp only [remainingG, Finset.mem_union, far, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_openCornerRect, Nat.cast_add] at hx
  omega

/-- A direct source's clearance from the original footprint excludes
the remaining G slabs, and the turn coordinate excludes the G track.
The actual wide landing only spends the explicitly available wing. -/
theorem StartingColumnCollar.directGuard_disjoint_nativePath
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (R Q : HalfOpenLatticeBox 3) (wing : ℕ) (plane guard clear : ℤ)
    (hClear : guard ≤ clear)
    (hY : (f 1 : ℤ) + (w 0 : ℤ) + guard ≤ L 1)
    (hWing : (L 1 : ℤ) + (wing : ℤ) ≤ (openCornerReach f L 1 : ℤ) + X.native.span + T)
    (hQ : ∀ j, Q.lower j < Q.upper j) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    Q.finsetCells ⊆ C.directBase →
    (if s 0 then Q.upper 0 + clear ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + clear ≤ Q.lower 0) →
    Disjoint (C.remainingG ∪ X.nativePathCore R wing plane) (Q.guardNeighborhood guard).finsetCells := by
  intro a C hIn hAway
  have hLo : Q.lower ∈ Q.finsetCells :=
    (Q.mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, hQ j⟩
  have hHi : (fun j => Q.upper j - 1) ∈ Q.finsetCells :=
    (Q.mem_finsetCells_iff _).mpr fun j => ⟨by have := hQ j; omega, by omega⟩
  have hOutside {x : Site 3} (hx : x ∈ (Q.guardNeighborhood guard).finsetCells) :
      (f 0 : ℤ) ≤ openCornerCoordinate a s x 0 ∧ openCornerCoordinate a s x 1 < (L 1 : ℤ) := by
    have hx := ((Q.guardNeighborhood guard).mem_finsetCells_iff _).mp hx
    have h0 := hx 0
    have h1 := hx 1
    change Q.lower 0 - guard ≤ x 0 ∧ x 0 < Q.upper 0 + guard at h0
    change Q.lower 1 - guard ≤ x 1 ∧ x 1 < Q.upper 1 + guard at h1
    have hl := C.directBase_turn_coordinate_lt (hIn hLo)
    have hu := C.directBase_turn_coordinate_lt (hIn hHi)
    change openCornerCoordinate a s Q.lower 1 < (f 1 : ℤ) + (w 0 : ℤ) at hl
    change openCornerCoordinate a s (fun j => Q.upper j - 1) 1 < (f 1 : ℤ) + (w 0 : ℤ) at hu
    constructor
    · cases hs : s 0 <;>
        simp [C, StartingColumnCollar.original, openCornerArenas, openCornerRect, openCornerBox,
          openCornerCoordinate, hs] at hAway ⊢ <;> omega
    · cases hs : s 1 <;> simp [openCornerCoordinate, hs] at hl hu ⊢ <;> omega
  have hReach : (L 1 : ℤ) ≤ openCornerReach f L 1 := by
    simp [openCornerReach]
  have hEnd := X.native.profile.end_face
  change (if s 1 then (placedGridRoom T X.native.site).upper 1 = X.native.outerLink.lower 1
    else X.native.outerLink.upper 1 = (placedGridRoom T X.native.site).lower 1) at hEnd
  have hSame : X.far 1 = X.native.site 1 := X.same 1 (by decide)
  have hr (q : Site 3) (hq : q 1 = X.native.site 1) {x : Site 3}
      (hx : (placedGridRoom T q).lower 1 ≤ x 1 ∧ x 1 < (placedGridRoom T q).upper 1) :
      (L 1 : ℤ) ≤ openCornerCoordinate a s x 1 := by
    cases hs : s 1 <;>
      simp [placedGridRoom, hq, StackedPhysicalExit.outerLink, openCornerGridExitLink, a,
        openCornerCoordinate, openCornerBox, hs] at hx hEnd ⊢ <;> omega
  have hPath {x : Site 3} (hx : x ∈ X.nativePathCore R wing plane) :
      (L 1 : ℤ) ≤ openCornerCoordinate a s x 1 := by
    simp only [FixedApertureBentExit.nativePathCore, Finset.mem_union, StackedPhysicalExit.bentTrackCells] at hx
    rcases hx with ((h | (((h | h) | h) | h)) | h) | h
    · simpa [StackedPhysicalExit.literalArmCore, a] using ((mem_openCornerBox _ _ _ _ _).mp h 1).1
    · have he := (mem_openCornerBox _ _ _ _ _).mp h 1
      exact hReach.trans (by simpa [StackedPhysicalExit.outerLink, openCornerGridExitLink, a] using he.1)
    · exact hr X.native.site rfl ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1)
    · apply hr X.native.site rfl
      have he := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1
      simpa [openCornerTurnAxis, placedGridBend, HalfOpenLatticeBox.axisSlab] using he
    · exact hr X.far hSame ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1)
    · apply hr X.far hSame
      have he := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1
      have hT := Int.natCast_nonneg T
      simp [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, placedGridRoom, placedGridCore] at he ⊢
      omega
    · have he := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp h 1
      cases hs : s 1 <;>
        simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, placedGridCore, placedGridRoom, a, hSame,
          StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerCoordinate, openCornerBox, hs]
          at he hEnd ⊢ <;> omega
  apply Finset.disjoint_left.mpr
  intro x hx hQx
  have ⟨h0, h1⟩ := hOutside hQx
  rcases Finset.mem_union.mp hx with hG | hP
  · exact (not_lt_of_ge h0) (C.remainingG_free_coordinate_lt hG)
  · exact (not_lt_of_ge (hPath hP)) h1

end ContinuousRectangleTilings

