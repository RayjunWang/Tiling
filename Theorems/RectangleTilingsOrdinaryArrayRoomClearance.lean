import Theorems.RectangleTilingsPhysicalCohortConverter
import Theorems.RectangleTilingsNetworkAnnularShell
import Theorems.RectangleTilingsFatFaceClearance
import Theorems.RectangleTilingsDiagonalFootprintPlacement

/-! The full selected cohort room protects the exact newborn array inside it. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators

/-- The same finite birth array can be placed diagonally in its marked
room before choosing shoulders. Its literal cut height and charge survive. -/
theorem exists_diagonal_relocation
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {old : HalfOpenLatticeBox 3} {scale oldGap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input old scale oldGap front bound)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) (gap : ℕ)
    (hRoom : ∀ j, (footprintPackingWidth (M : ℕ) scale gap X.count : ℤ) ≤ room.upper j - room.lower j) :
    ∃ Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound,
      ∃ hCount : Y.count = X.count,
        (∀ p : Fin Y.count,
          (Y.array p).tile = (X.array (Fin.cast hCount p)).tile ∧
          (Y.array p).height = (X.array (Fin.cast hCount p)).height ∧
          ∀ j, (Y.array p).anchor j ≡ (X.array (Fin.cast hCount p)).anchor j [ZMOD (M : ℤ)]) ∧
        (∀ (p q : Fin Y.count), p.val < q.val → ∀ j,
          (arrayFootprint movie (Y.array p) scale).upper j + (gap : ℤ) ≤
            (arrayFootprint movie (Y.array q) scale).lower j) := by
  classical
  obtain ⟨placed, hAtoms, hFit, hOrder, hTile, hCharge⟩ :=
    exists_positiveDiagonalFootprintPlacement M movie hM X.count scale gap hScale room X.array hRoom
  have hPair (p q : Fin X.count) (hne : p ≠ q) :
      (arrayFootprint movie (placed p) scale).SeparatedBy (arrayFootprint movie (placed q) scale) (gap : ℤ) := by
    rcases lt_or_gt_of_ne (fun he : p.val = q.val => hne (Fin.ext he)) with hp | hp
    · exact ⟨0, Or.inl (hOrder p q hp 0)⟩
    · exact ⟨0, Or.inr (hOrder q p hp 0)⟩
  have hOldPair : (↑(Finset.univ : Finset (Fin X.count)) : Set (Fin X.count)).PairwiseDisjoint
      (fun j => (arrayFootprint movie (X.array j) scale).finsetCells) :=
    fun _ _ _ _ hn => (X.separated _ _ hn).disjoint_finsetCells (Int.natCast_nonneg oldGap)
  have hOldCharge :
      (∑ p : Fin X.count, footprintCharge M movie (X.array p)) = finiteRegionCharge (periodPalette M) input := by
    have hRead := X.periodCharge
    unfold finiteRegionCharge at hRead ⊢
    rw [Finset.sum_biUnion hOldPair] at hRead
    rw [← hRead]
    apply Finset.sum_congr rfl
    intro p _
    exact (arrayFootprint_charge M movie (X.array p) scale hScale).symm
  let Y : PhysicalCohortArrayPattern P M movie input room scale gap front bound :=
    ⟨X.count, X.count_le, placed, fun p => (hAtoms p).2.1.trans (X.height p), hFit, hPair, hTile,
      hCharge.trans hOldCharge⟩
  exact ⟨Y, rfl, hAtoms, hOrder⟩

theorem separatedBy_of_disjoint_fullRoom
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {core room : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input core scale gap front bound)
    {rim : ℤ} (hRim : 0 < rim) (hMargins : AnnularRoomMargins room core rim)
    (S : HalfOpenLatticeBox 3) (hPos : ∀ j, S.lower j < S.upper j)
    (hDis : Disjoint S.finsetCells room.finsetCells)
    (p : Fin X.count) :
    S.SeparatedBy (arrayFootprint movie (X.array p) scale) (rim + (gap : ℤ)) := by
  have hRoomPos (j : Fin 3) : room.lower j < room.upper j := by
    have hm := hMargins.nested hRim.le j
    have hc := hMargins j none
    simp only [annularGridInterval] at hc
    omega
  have hCell : Disjoint S.cells room.cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hDis ((S.mem_finsetCells_iff x).mpr hx) ((room.mem_finsetCells_iff x).mpr hy)
  obtain ⟨j, hj | hj⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hPos hRoomPos hCell
  · have hLower := hMargins j (some false)
    have hArray := (X.clearance p j).1
    simp only [annularGridInterval] at hLower
    exact ⟨j, Or.inl (by omega)⟩
  · have hUpper := hMargins j (some true)
    have hArray := (X.clearance p j).2
    simp only [annularGridInterval] at hUpper
    exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern
