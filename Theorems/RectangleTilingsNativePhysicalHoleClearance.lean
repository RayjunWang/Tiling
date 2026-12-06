import Theorems.RectangleTilingsNativeRoomSelection
import Theorems.RectangleTilingsPositiveExteriorFaceHoles

/-! Internal physical holes inherit legal chart clearance from selected rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.closedFace_of_ambient {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (v : Fin A.count) (axis : Fin 3) (upper : Bool)
    (hFace : if upper then (A.cell v).upper axis = ambient.upper axis
      else (A.cell v).lower axis = ambient.lower axis) : A.closedFace v axis upper := by
  intro w _
  have hPos (j : Fin 3) : (A.cell w).lower j < (A.cell w).upper j := by have hh := A.width w j; omega
  have hb := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset w).trans hInside) axis
  have hp := hPos axis
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> intro he <;> omega

theorem ExteriorFatChart.holeClear_of_ambient_margins {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (ambient : HalfOpenLatticeBox 3)
    (hInside : region ⊆ ambient.finsetCells) (clearance : ℕ) (v : Fin A.count) (H : HalfOpenLatticeBox 3)
    (hLower : ∀ j, (H.lower j = (A.cell v).lower j ∧ (A.cell v).lower j = ambient.lower j) ∨
      (clearance : ℤ) ≤ H.lower j - (A.cell v).lower j)
    (hUpper : ∀ j, (H.upper j = (A.cell v).upper j ∧ (A.cell v).upper j = ambient.upper j) ∨
      (clearance : ℤ) ≤ (A.cell v).upper j - H.upper j) : A.HoleClear clearance v H := by
  intro j
  constructor
  · rcases hLower j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j false hB⟩
    · exact Or.inr hg
  · rcases hUpper j with ⟨he, hB⟩ | hg
    · exact Or.inl ⟨he, A.closedFace_of_ambient hFat ambient hInside v j true hB⟩
    · exact Or.inr hg

/-- The original physical holes, with all endpoints unchanged, are legal
old holes in their retained native cells. Literal outer contact uses a
proved closed face; every internal side keeps the selected room margin. -/
theorem NativeRoomGeometry.holeClear_in_markedChart {κ : Type} {C bound : ℕ}
    {ambient : HalfOpenLatticeBox 3} {port room : κ → HalfOpenLatticeBox 3}
    (G : NativeRoomGeometry C bound ambient port room)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region) (hFat : 0 < fat)
    (hInside : region ⊆ ambient.finsetCells) (mark : κ → Fin A.count)
    (hCell : ∀ i, A.cell (mark i) = room i) (clearance : ℕ) (hClearance : clearance ≤ C) :
    ∀ i, A.HoleClear clearance (mark i) (port i) := by
  intro i
  apply A.holeClear_of_ambient_margins hFat ambient hInside clearance (mark i) (port i)
  · intro j
    rw [hCell i]
    exact (G.lowerPort i j).imp id (fun h => (Int.ofNat_le.mpr hClearance).trans h)
  · intro j
    rw [hCell i]
    exact (G.upperPort i j).imp id (fun h => (Int.ofNat_le.mpr hClearance).trans h)

theorem ExteriorFatChart.mark_injective_of_disjoint_cells {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) {κ : Type}
    (room : κ → HalfOpenLatticeBox 3) (mark : κ → Fin A.count)
    (hCell : ∀ i, A.cell (mark i) = room i)
    (hPair : Pairwise fun i k => Disjoint (room i).finsetCells (room k).finsetCells) : Function.Injective mark := by
  intro i k hik
  by_contra hne
  have hEq : room i = room k := (hCell i).symm.trans ((congrArg A.cell hik).trans (hCell k))
  have hPos (j : Fin 3) : (room i).lower j < (room i).upper j := by
    have hh := A.width (mark i) j
    rw [hCell i] at hh
    omega
  have hp : (room i).lower ∈ (room i).finsetCells :=
    ((room i).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hPos j⟩)
  exact Finset.disjoint_left.mp (hPair hne) hp (hEq ▸ hp)

end ContinuousRectangleTilings
