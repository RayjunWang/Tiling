import Theorems.RectangleTilingsRunFragmentStretchBound
import Theorems.RectangleTilingsDirectionalAdmissibility

/-! Exact stretch preserves the protected gaps of an original source
packet, including after extrusion and reversal of the movie direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.stretchedLatticeBox
    {d : ℕ} {A B : HalfOpenLatticeBox d} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap)
    (φ : Fin d → ℤ → ℤ) (hMono : ∀ j, StrictMono (φ j)) :
    (stretchedLatticeBox φ A).SeparatedBy (stretchedLatticeBox φ B) gap := by
  obtain ⟨j, hLeft | hRight⟩ := h
  · have h := intervalLength_le_of_strictMono _ (hMono j) (show A.upper j ≤ B.lower j by omega)
    refine ⟨j, Or.inl ?_⟩
    change φ j (A.upper j) + gap ≤ φ j (B.lower j)
    omega
  · have h := intervalLength_le_of_strictMono _ (hMono j) (show B.upper j ≤ A.lower j by omega)
    refine ⟨j, Or.inr ?_⟩
    change φ j (B.upper j) + gap ≤ φ j (A.lower j)
    omega

theorem HalfOpenLatticeBox.SeparatedBy.extrudedBox
    {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (normal : Fin 4) (a b : ℤ) (lengthA lengthB : ℕ) :
    (ContinuousRectangleTilings.extrudedBox normal a lengthA A).SeparatedBy
      (ContinuousRectangleTilings.extrudedBox normal b lengthB B) gap := by
  obtain ⟨j, h⟩ := h
  refine ⟨normal.succAbove j, ?_⟩
  simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using h

end ContinuousRectangleTilings

