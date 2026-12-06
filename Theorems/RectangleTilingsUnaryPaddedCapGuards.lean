import Theorems.RectangleTilingsPhaseCapExactGridReserve
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Literal cap cuts and transverse wall guards for the selected rods. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem SelectedLiteralPhaseWindow.paddedContinuingCaps_of_wallClearance
    {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}
    (W : SelectedLiteralPhaseWindow A r pad) (raw E : HalfOpenLatticeBox 3)
    (own : Fin 3) (growth rim clearance : ℕ)
    (hRaw : raw.IsNestedIn A) (hInner : raw.IsNestedIn E) (hOuter : E.IsNestedIn A)
    (hDepth : pad + (M : ℕ) + growth ≤ clearance) (hRim : rim + growth ≤ clearance)
    (hWidth : ((pad + (M : ℕ) : ℕ) : ℤ) ≤ raw.upper r.1 - raw.lower r.1)
    (hGrow : ∀ j, raw.lower j - E.lower j < (growth : ℤ) ∧ E.upper j - raw.upper j < (growth : ℤ))
    (hTrans : ∀ j ≠ own, A.lower j + (clearance : ℤ) ≤ raw.lower j ∧
      raw.upper j + (clearance : ℤ) ≤ A.upper j)
    (hBefore : raw.lower own = A.lower own ∨ (clearance : ℤ) ≤ raw.lower own - A.lower own)
    (hAfter : raw.upper own = A.upper own ∨ (clearance : ℤ) ≤ A.upper own - raw.upper own) :
    (∀ j, (E.lower j = A.lower j ∨ (rim : ℤ) ≤ E.lower j - A.lower j) ∧
      (E.upper j = A.upper j ∨ (rim : ℤ) ≤ A.upper j - E.upper j)) ∧
    (∀ j ≠ own, A.lower j + (rim : ℤ) ≤ E.lower j ∧ E.upper j + (rim : ℤ) ≤ A.upper j) ∧
    (((E.upper r.1 ≤ A.lower r.1 ∨ W.start ≤ E.lower r.1) ∨
      E.lower r.1 ≤ A.lower r.1 ∧ W.start ≤ E.upper r.1) ∧
    ((E.upper r.1 ≤ W.finish ∨ A.upper r.1 ≤ E.lower r.1) ∨
      E.lower r.1 ≤ W.finish ∧ A.upper r.1 ≤ E.upper r.1)) := by
  have hR : (rim : ℤ) + (growth : ℤ) ≤ clearance := by exact_mod_cast hRim
  have hWall (j : Fin 3) : (raw.lower j = A.lower j ∨ (rim : ℤ) + (growth : ℤ) ≤ raw.lower j - A.lower j) ∧
      (raw.upper j = A.upper j ∨ (rim : ℤ) + (growth : ℤ) ≤ A.upper j - raw.upper j) := by
    by_cases hj : j = own
    · subst j
      exact ⟨hBefore.imp id (hR.trans ·), hAfter.imp id (hR.trans ·)⟩
    · obtain ⟨hl, hu⟩ := hTrans j hj
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  refine ⟨?_, ?_, W.rounded_cover_or_avoid raw E own growth clearance hDepth hInner hOuter hWidth
    (hGrow r.1) hTrans hBefore hAfter⟩
  · intro j
    have h := HalfOpenLatticeBox.expanded_preserves_walls (Int.natCast_nonneg rim) hRaw hInner hOuter hGrow hWall j
    exact ⟨h.2.1.imp id LT.lt.le, h.2.2.imp id LT.lt.le⟩
  · intro j hj
    have h := hTrans j hj
    have hg := hGrow j
    omega

end ContinuousRectangleTilings

