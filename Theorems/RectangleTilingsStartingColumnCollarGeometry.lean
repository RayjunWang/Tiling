import Theorems.RectangleTilingsOpenCornerAbsorption
import Theorems.RectangleTilingsPuncturedBackground

/-! Exact two-face collar at a physical column that persists after a starting cut. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

/-- The directions are the paper's free x axis and the two sides of
the actual G terminal. The signs record literal outer wall contacts. -/
structure StartingColumnCollar where
  anchor : Site 3
  reflected : Fin 3 → Bool
  footprintWidth : Fin 3 → ℕ
  carrierWidth : Fin 3 → ℕ
  collarWidth : Fin 2 → ℕ
  extensionWidth : Fin 2 → ℕ

namespace StartingColumnCollar

variable (C : StartingColumnCollar)

def original : OpenCornerArenas := openCornerArenas C.anchor C.reflected C.footprintWidth C.carrierWidth

def normal (k : Fin 2) : Fin 3 := k.succ

/-- The two extended face prisms carry the collar sources. -/
def face : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2),
    openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0 + C.extensionWidth 1 : ℕ)
      0 (C.footprintWidth 1) (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)]

/-- Only these free-side intervals are added to the lower network. -/
def extension : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 0 : ℕ)
      (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ) 0 (C.footprintWidth 2),
    openCornerRect C.anchor C.reflected (C.footprintWidth 0) (C.footprintWidth 0 + C.extensionWidth 1 : ℕ)
      0 (C.footprintWidth 1) (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)]

def corner : HalfOpenLatticeBox 3 :=
  openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0)
    (C.footprintWidth 1) (C.footprintWidth 1 + C.collarWidth 0 : ℕ)
    (C.footprintWidth 2) (C.footprintWidth 2 + C.collarWidth 1 : ℕ)

/-- The two remaining G slabs lie beyond the collar in y or z. -/
def far : Fin 2 → HalfOpenLatticeBox 3 :=
  ![openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0)
      (C.footprintWidth 1 + C.collarWidth 0 : ℕ) (C.carrierWidth 1) 0 (C.carrierWidth 2),
    openCornerRect C.anchor C.reflected 0 (C.footprintWidth 0) 0 (C.footprintWidth 1 + C.collarWidth 0 : ℕ)
      (C.footprintWidth 2 + C.collarWidth 1 : ℕ) (C.carrierWidth 2)]

def upperPiece : Fin 5 → HalfOpenLatticeBox 3 := ![C.face 0, C.face 1, C.corner, C.far 0, C.far 1]

/-- Both reflections retain the exactly expanded G-terminal region.
The unexpanded physical footprint is absent from all five pieces. -/
theorem upperPiece_cover (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    (Finset.univ.biUnion fun k => (C.upperPiece k).finsetCells) =
      C.original.gTerminal ∪ ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells) := by
  have hy := Int.ofNat_le.mpr hY
  have hz := Int.ofNat_le.mpr hZ
  ext u
  simp [Finset.mem_biUnion, Fin.exists_fin_succ, upperPiece, face, corner, far, extension, original,
    OpenCornerArenas.gTerminal, openCornerArenas, mem_openCornerRect, Nat.cast_add]
  omega

theorem upperPiece_disjoint : Pairwise fun k l => Disjoint (C.upperPiece k).finsetCells (C.upperPiece l).finsetCells := by
  intro k l hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  fin_cases k <;> fin_cases l <;> first
    | exact hne rfl
    | simp [upperPiece, face, corner, far, mem_openCornerRect, Nat.cast_add] at hu hv
      omega

theorem face_normal_width (k : Fin 2) :
    (C.face k).upper (normal k) - (C.face k).lower (normal k) = (C.collarWidth k : ℤ) := by
  fin_cases k <;> simp [face, normal, openCornerRect_width, Nat.cast_add]

theorem corner_width_y : C.corner.upper 1 - C.corner.lower 1 = (C.collarWidth 0 : ℤ) := by
  simp [corner, openCornerRect_width, Nat.cast_add]

theorem corner_width_z : C.corner.upper 2 - C.corner.lower 2 = (C.collarWidth 1 : ℤ) := by
  simp [corner, openCornerRect_width, Nat.cast_add]

theorem extension_width_x (k : Fin 2) :
    (C.extension k).upper 0 - (C.extension k).lower 0 = (C.extensionWidth k : ℤ) := by
  fin_cases k <;> simp [extension, openCornerRect_width, Nat.cast_add]

theorem extension_normal_width (k : Fin 2) :
    (C.extension k).upper (normal k) - (C.extension k).lower (normal k) = (C.collarWidth k : ℤ) := by
  fin_cases k <;> simp [extension, normal, openCornerRect_width, Nat.cast_add]

theorem extension_x_in_face (k : Fin 2) :
    (C.face k).lower 0 ≤ (C.extension k).lower 0 ∧ (C.extension k).upper 0 ≤ (C.face k).upper 0 := by
  fin_cases k <;> cases hs : C.reflected 0 <;>
    simp [face, extension, openCornerRect, openCornerBox, hs, Nat.cast_add]

theorem extension_x_meets_footprint (k : Fin 2) :
    if C.reflected 0 then (C.extension k).upper 0 = C.original.footprint.lower 0
    else (C.extension k).lower 0 = C.original.footprint.upper 0 := by
  fin_cases k <;> cases hs : C.reflected 0 <;>
    simp [extension, original, openCornerArenas, openCornerRect, openCornerBox, hs]

theorem face_other_width (k : Fin 2) (j : Fin 3) (hx : j ≠ 0) (hn : j ≠ normal k) :
    (C.face k).upper j - (C.face k).lower j = (C.footprintWidth j : ℤ) := by
  fin_cases k <;> fin_cases j <;> simp_all [face, normal, openCornerRect_width, Nat.cast_add]

/-- The residual auxiliary slabs themselves have the desired spatial
clearance before any auxiliary tiling or port window is chosen. -/
theorem far_separated (k : Fin 2) (margin : ℤ) (hMargin : margin ≤ (C.collarWidth k : ℤ)) :
    (C.far k).SeparatedBy C.original.footprint margin := by
  refine ⟨normal k, ?_⟩
  fin_cases k
  · change margin ≤ (C.collarWidth 0 : ℤ) at hMargin
    cases hs : C.reflected 1 <;>
      simp [far, normal, original, openCornerArenas, openCornerRect, openCornerBox, hs, Nat.cast_add] <;> omega
  · change margin ≤ (C.collarWidth 1 : ℤ) at hMargin
    cases hs : C.reflected 2 <;>
      simp [far, normal, original, openCornerArenas, openCornerRect, openCornerBox, hs, Nat.cast_add] <;> omega

/-- The literal normal endpoints of an exported face support have
the stated margins from both ambient walls, even when F touches a wall. -/
theorem face_normal_margins (B : HalfOpenLatticeBox 3) (k : Fin 2) (margin : ℤ)
    (hIn : C.original.carrier.IsNestedIn B)
    (hNear : margin ≤ (C.footprintWidth (normal k) : ℤ))
    (hFar : margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) :
    B.lower (normal k) + margin ≤ (C.face k).lower (normal k) ∧
      (C.face k).upper (normal k) + margin ≤ B.upper (normal k) := by
  have h := hIn (normal k)
  fin_cases k
  · cases hs : C.reflected 1 <;> simp [face, normal, original, openCornerArenas, openCornerRect,
      openCornerBox, hs, Nat.cast_add] at h hNear hFar ⊢ <;> omega
  · cases hs : C.reflected 2 <;> simp [face, normal, original, openCornerArenas, openCornerRect,
      openCornerBox, hs, Nat.cast_add] at h hNear hFar ⊢ <;> omega

end StartingColumnCollar
end ContinuousRectangleTilings
