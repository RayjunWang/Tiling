import Theorems.RectangleTilingsWholeWrapperAmbient
import Theorems.RectangleTilingsNativePhysicalHoleClearance

/-! Whole old holes satisfy the actual marked-chart clearance condition. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.holeClear_in_markedChart
    {κ : Type} {mesh bound capDepth normalPeriod : ℕ}
    {ambient : HalfOpenLatticeBox 3} {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region) (hFat : 0 < fat)
    (hInside : region ⊆ ambient.finsetCells) (mark : κ → Fin A.count)
    (hCell : ∀ i, A.cell (mark i) = room i) (clearance : ℕ) (hClearance : clearance ≤ mesh) :
    ∀ i, A.HoleClear clearance (mark i) (physical i) := by
  intro i
  apply A.holeClear_of_ambient_margins hFat ambient hInside clearance (mark i) (physical i)
  · intro j
    rw [hCell i]
    exact (G.lowerClear i j).imp id (fun h => (Int.ofNat_le.mpr hClearance).trans h)
  · intro j
    rw [hCell i]
    exact (G.upperClear i j).imp id (fun h => (Int.ofNat_le.mpr hClearance).trans h)

end ContinuousRectangleTilings
