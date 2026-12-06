import Theorems.RectangleTilingsJointNativeOwnerReceivers
import Theorems.RectangleTilingsNativeInnerAtlasCuts

/-! Read the coarse atlas cuts from the same rounded native nodes selected for positivity. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.NativeOwnerReceiver

theorem atlas_readback {Q : Finset (Box 3)} {M a K gap height T mesh outerDepth : ℕ}
    {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}
    (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth anchor side guard)
    (B : HalfOpenLatticeBox 3) (fat : ℕ) (hFat : 0 < fat)
    (hGuard : guard.IsNestedIn B)
    (hCuts : ∀ j, IsCoarseAtlasCut B 0 mesh fat j (guard.lower j) ∧
      IsCoarseAtlasCut B 0 mesh fat j (guard.upper j))
    (hAway : ∀ j, if side j then B.lower j + (fat : ℤ) ≤ guard.lower j
      else guard.upper j + (fat : ℤ) ≤ B.upper j)
    (hWall : ∀ j, (if side j then guard.upper j = B.upper j else guard.lower j = B.lower j) →
      openCornerAmbientLo anchor side guard j = 0)
    (hTangent : ∀ j ≠ (2 : Fin 3), (fat : ℤ) ≤ N.hi j)
    (hNormal : if side 2 then (fat : ℤ) ≤ N.cut - N.box.lower 2 else (fat : ℤ) ≤ N.box.upper 2 - N.cut) :
    N.box.IsNestedIn B ∧
    (∀ j, (fat : ℤ) ≤ N.box.upper j - N.box.lower j) ∧
    (∀ j, IsCoarseAtlasCut B 0 mesh fat j (N.box.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (N.box.upper j)) ∧
    (if N.site.side then B.lower N.site.axis + (fat : ℤ) ≤ N.box.lower N.site.axis
      else N.box.upper N.site.axis + (fat : ℤ) ≤ B.upper N.site.axis) := by
  have hWidth (j : Fin 3) : (fat : ℤ) ≤ N.box.upper j - N.box.lower j := by
    by_cases hj : j = 2
    · subst j
      obtain ⟨hLo, hHi⟩ := N.cut_inside
      change N.box.lower 2 < N.cut at hLo
      change N.cut < N.box.upper 2 at hHi
      cases hs : side 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hNormal <;> omega
    · have hl := N.lo_nonpos j
      have hh := hTangent j hj
      have hw : N.box.upper j - N.box.lower j = N.hi j - N.lo j :=
        openCornerBox_width anchor side N.lo N.hi j
      omega
  have hWidth' (j : Fin 3) : (fat : ℤ) ≤ N.hi j - N.lo j :=
    (openCornerBox_width anchor side N.lo N.hi j) ▸ hWidth j
  have hInside : N.box.IsNestedIn B := fun j =>
    ⟨(hGuard j).1.trans (N.nested j).1, (N.nested j).2.1, (N.nested j).2.2.trans (hGuard j).2.2⟩
  refine ⟨hInside, hWidth,
    nativeInnerEnclosure_atlasCuts_zero B guard anchor side N.lo N.hi mesh fat hFat hGuard hCuts hAway hWall
      N.lo_nonpos hWidth' N.high_grid N.low_grid N.nested, ?_⟩
  rw [N.axis_eq, N.side_eq]
  have h := hAway 2
  have hn := N.nested 2
  change guard.lower 2 ≤ N.box.lower 2 ∧ N.box.lower 2 ≤ N.box.upper 2 ∧ N.box.upper 2 ≤ guard.upper 2 at hn
  cases hs : side 2 <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

end ContinuousRectangleTilings.NativeOwnerReceiver
