import Theorems.RectangleTilingsNativePathContacts
import Theorems.RectangleTilingsCohortUpperInputChart

/-! Attach each original terminal to its actual fixed-aperture core. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

private theorem openCorner_contact_of_full_tangents {a : Site 3} {s : Fin 3 → Bool}
    {lo hi lo' hi' : Site 3} {i : Fin 3} {width : ℤ}
    (hPlane : hi i = lo' i)
    (hFit : ∀ j ≠ i, lo j ≤ lo' j ∧ hi' j ≤ hi j ∧ width ≤ hi' j - lo' j) :
    FatRectangularFaceAdjacent width (openCornerBox a s lo hi) (openCornerBox a s lo' hi') := by
  refine ⟨i, ?_, ?_⟩
  · cases hs : s i
    · exact Or.inl (by simp [openCornerBox, hs, hPlane])
    · exact Or.inr (by simp [openCornerBox, hs, hPlane])
  · intro j hj
    obtain ⟨hL, hU, hW⟩ := hFit j hj
    let A := openCornerBox a s lo hi
    let B := openCornerBox a s lo' hi'
    have hl : A.lower j ≤ B.lower j := by
      cases hs : s j <;> simp [A, B, openCornerBox, hs] <;> omega
    have hu : B.upper j ≤ A.upper j := by
      cases hs : s j <;> simp [A, B, openCornerBox, hs] <;> omega
    rw [min_eq_right hu, max_eq_right hl, openCornerBox_width]
    exact hW

def FixedApertureBentExit.literalFInputChart
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 0 cut)
    (width : ℕ) (hT : width ≤ T) (hF : ∀ j, width ≤ f j) :
    CohortInputBoxChart width (openCornerArenas (openCornerAnchor F s) s f L).footprint.finsetCells
      X.native.literalArmCore := by
  let a := openCornerAnchor F s
  let W := openCornerFInputChart a s f L 0 width hF (fun j hj => by
    have h := X.native.transverse j hj
    simp only [Pi.zero_apply, zero_add]
    omega)
  refine ⟨W.count, W.count_le, W.box, W.entrance, W.fat, W.disjoint, W.union_eq, ?_, W.connected⟩
  change FatRectangularFaceAdjacent (width : ℤ) (openCornerArenas a s f L).footprint X.native.literalArmCore
  unfold StackedPhysicalExit.literalArmCore openCornerArenas openCornerRect
  refine openCorner_contact_of_full_tangents (i := 0) ?_ ?_
  · rfl
  intro j hj
  have h := X.native.transverse j hj
  have h' : ((X.native.offset j : ℕ) : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast h
  have hw := Int.ofNat_le.mpr hT
  have ht := Int.natCast_nonneg (X.native.offset j)
  have hp : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  rcases hj' with he | he <;> subst j
  all_goals simp_all; omega

def FixedApertureBentExit.literalGInputChart
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (width : ℕ) (hT : width ≤ T) (hF : ∀ j, width ≤ f j)
    (hL : ∀ j, f j ≤ L j) (hY : f 1 + width ≤ L 1) (hZ : f 2 + width ≤ L 2) :
    CohortInputBoxChart width (openCornerArenas (openCornerAnchor F s) s f L).gTerminal
      X.native.literalArmCore := by
  let a := openCornerAnchor F s
  let W := openCornerGInputChart a s f L 0 width hL hF hY hZ (fun j hj => by
    have h := X.native.transverse j hj
    simp only [Pi.zero_apply, zero_add]
    omega)
  refine ⟨W.count, W.count_le, W.box, W.entrance, W.fat, W.disjoint, W.union_eq, ?_, W.connected⟩
  change FatRectangularFaceAdjacent (width : ℤ) ((openCornerArenas a s f L).gPiece 0) X.native.literalArmCore
  unfold StackedPhysicalExit.literalArmCore openCornerArenas openCornerRect
  refine openCorner_contact_of_full_tangents (i := 1) ?_ ?_
  · rfl
  intro j hj
  have h := X.native.transverse j hj
  have h' : ((X.native.offset j : ℕ) : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast h
  have hw := Int.ofNat_le.mpr hT
  have ht := Int.natCast_nonneg (X.native.offset j)
  have hp : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hj' : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
  rcases hj' with he | he <;> subst j
  all_goals simp_all; omega

end ContinuousRectangleTilings
