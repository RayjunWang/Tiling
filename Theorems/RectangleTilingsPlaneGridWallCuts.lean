import Theorems.RectangleTilingsPlaneGridWindowRetention

/-! A common fixed residue grid in the interior is compatible with
arbitrary literal ambient walls. Only the first and last actual cut
gaps need their fixed minimum clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ContinuousRectangleTilings

theorem fixedGridWallCuts_gap (mesh : ℕ) (lo hi phase : ℤ) (levels : Finset ℤ)
    (hSpan : (mesh : ℤ) ≤ hi - lo)
    (hTag : ∀ x ∈ levels, x = lo ∨ x = hi ∨
      lo + (mesh : ℤ) ≤ x ∧ x + (mesh : ℤ) ≤ hi ∧ x ≡ phase [ZMOD (mesh : ℤ)]) :
    ∀ x y, x ∈ levels → y ∈ levels → x < y → (mesh : ℤ) ≤ y - x := by
  intro x y hx hy hxy
  have hm : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
  rcases hTag x hx with rfl | rfl | ⟨hxl, hxu, hxp⟩ <;>
    rcases hTag y hy with rfl | rfl | ⟨hyl, hyu, hyp⟩
  all_goals first | omega | exact Int.le_of_dvd (sub_pos.mpr hxy) (Int.modEq_iff_dvd.mp (hxp.trans hyp.symm))

theorem planeRibEndpointLevels_wallGrid_gap {ι : Type} (mesh : ℕ)
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2) (phase : Site 2)
    (hSpan : ∀ j, (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hCuts : ∀ p ∈ I, ∀ j, ∀ x, (x = (rib p).lower j ∨ x = (rib p).upper j) →
      x = B.lower j ∨ x = B.upper j ∨
        B.lower j + (mesh : ℤ) ≤ x ∧ x + (mesh : ℤ) ≤ B.upper j ∧
          x ≡ phase j [ZMOD (mesh : ℤ)]) :
    ∀ j x y, x ∈ planeRibEndpointLevels B I rib j → y ∈ planeRibEndpointLevels B I rib j →
      x < y → (mesh : ℤ) ≤ y - x := by
  intro j
  apply fixedGridWallCuts_gap mesh (B.lower j) (B.upper j) (phase j) _ (hSpan j)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr (Or.inl rfl)
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  apply hCuts p hp j x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

end ContinuousRectangleTilings
