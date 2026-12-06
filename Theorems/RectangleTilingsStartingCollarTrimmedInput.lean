import Theorems.RectangleTilingsStartingColumnCollarGeometry
import Theorems.RectangleTilingsNativeInputContact

/-! The two far G slabs still attach to the unchanged native entrance. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

namespace StartingColumnCollar

def bufferedWidths (C : StartingColumnCollar) : Fin 3 → ℕ :=
  ![C.footprintWidth 0, C.footprintWidth 1 + C.collarWidth 0, C.footprintWidth 2 + C.collarWidth 1]

theorem buffered_gTerminal_eq_far (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    (openCornerArenas C.anchor C.reflected C.bufferedWidths C.carrierWidth).gTerminal =
      (C.far 0).finsetCells ∪ (C.far 1).finsetCells := by
  have hy := Int.ofNat_le.mpr hY
  have hz := Int.ofNat_le.mpr hZ
  ext u
  simp [bufferedWidths, OpenCornerArenas.gTerminal, openCornerArenas, far, mem_openCornerRect, Nat.cast_add]
  omega

end StartingColumnCollar

/-- After deleting the two direct upper sources and the neutral
corner, the remaining terminal chart has at most two cells. It still
meets the actual unchanged lower G aperture through its full window. -/
def FixedApertureBentExit.startingTrimmedGInputChart
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (fat : ℕ) (hT : fat ≤ T) (hF : ∀ j, fat ≤ f j) (hX : f 0 ≤ L 0)
    (hY : f 1 + w 0 + fat ≤ L 1) (hZ : f 2 + w 1 + fat ≤ L 2) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    CohortInputBoxChart fat ((C.far 0).finsetCells ∪ (C.far 1).finsetCells) X.native.literalArmCore := by
  intro C
  let a := openCornerAnchor F s
  let f' := C.bufferedWidths
  have hy : f 1 + w 0 ≤ L 1 := (Nat.le_add_right _ _).trans hY
  have hz : f 2 + w 1 ≤ L 2 := (Nat.le_add_right _ _).trans hZ
  have hBig (j : Fin 3) : f j ≤ f' j := by
    fin_cases j <;> simp [f', C, StartingColumnCollar.bufferedWidths]
  have hSmall (j : Fin 3) : f' j ≤ L j := by
    fin_cases j
    · exact hX
    · exact hy
    · exact hz
  let W := openCornerGInputChart a s f' L X.native.offset fat hSmall
    (fun j => (hF j).trans (hBig j)) hY hZ (fun j hj => by
      have h := X.native.transverse j hj
      have ht := Nat.mul_le_mul_left 3 hT
      exact (Nat.add_le_add_left ht _).trans (h.trans (hBig j)))
  have hRead : (openCornerArenas a s f' L).gTerminal = (C.far 0).finsetCells ∪ (C.far 1).finsetCells :=
    C.buffered_gTerminal_eq_far hy hz
  refine ⟨W.count, W.count_le, W.box, W.entrance, W.fat, W.disjoint, W.union_eq.trans hRead, ?_, W.connected⟩
  let A := (openCornerArenas a s f' L).gPiece 0
  let D := X.native.literalArmCore
  change FatRectangularFaceAdjacent (fat : ℤ) A D
  refine ⟨1, ?_, ?_⟩
  · cases hs : s 1 <;>
      simp [A, D, StackedPhysicalExit.literalArmCore, openCornerArenas, openCornerRect, openCornerBox, hs, a]
  · intro j hj
    have h := X.native.transverse j hj
    have hFit : (X.native.offset j : ℤ) + 3 * (T : ℤ) ≤ f' j := by
      exact_mod_cast h.trans (hBig j)
    have hOffset := Int.natCast_nonneg (X.native.offset j)
    have hT' := Int.natCast_nonneg T
    have hFat := Int.ofNat_le.mpr hT
    have hLower : A.lower j ≤ D.lower j := by
      cases hs : s j <;> fin_cases j <;> simp_all [A, D, StackedPhysicalExit.literalArmCore,
        openCornerArenas, openCornerRect, openCornerBox, a] <;> omega
    have hUpper : D.upper j ≤ A.upper j := by
      cases hs : s j <;> fin_cases j <;> simp_all [A, D, StackedPhysicalExit.literalArmCore,
        openCornerArenas, openCornerRect, openCornerBox, a]
    rw [min_eq_right hUpper, max_eq_right hLower]
    simp [D, StackedPhysicalExit.literalArmCore, openCornerBox_width, hj]
    omega

end ContinuousRectangleTilings
