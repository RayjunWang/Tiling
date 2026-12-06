import Theorems.RectangleTilingsWholeFingerHoleClearance

/-! A bounded old receiver inventory may share one native source room.
Only actual ambient face contacts must be inherited by each old fragment. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem RawWholeFingerGeometry.subholeClear_in_markedChart
    {κ : Type} {mesh bound capDepth normalPeriod : ℕ}
    {ambient : HalfOpenLatticeBox 3} {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region) (hFat : 0 < fat)
    (hInside : region ⊆ ambient.finsetCells) (i : κ) (mark : Fin A.count)
    (hCell : A.cell mark = room i) (H : HalfOpenLatticeBox 3) (hNested : H.IsNestedIn (physical i))
    (hLower : ∀ j, (physical i).lower j = ambient.lower j → H.lower j = (physical i).lower j)
    (hUpper : ∀ j, (physical i).upper j = ambient.upper j → H.upper j = (physical i).upper j)
    (clear : ℕ) (hClear : clear ≤ mesh) : A.HoleClear clear mark H := by
  apply A.holeClear_of_ambient_margins hFat ambient hInside clear mark H
  · intro j
    rw [hCell]
    rcases G.lowerClear i j with ⟨he, hb⟩ | hg
    · exact Or.inl ⟨(hLower j (he.trans hb)).trans he, hb⟩
    · right
      have hc := Int.ofNat_le.mpr hClear
      have hn := (hNested j).1
      omega
  · intro j
    rw [hCell]
    rcases G.upperClear i j with ⟨he, hb⟩ | hg
    · exact Or.inl ⟨(hUpper j (he.trans hb)).trans he, hb⟩
    · right
      have hc := Int.ofNat_le.mpr hClear
      have hn := (hNested j).2.2
      omega

end ContinuousRectangleTilings
