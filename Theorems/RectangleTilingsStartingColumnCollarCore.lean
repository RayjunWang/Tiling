import Theorems.RectangleTilingsStartingColumnCollarGeometry
import Theorems.RectangleTilingsCohortCoreCover

/-! Positivity of the added lower extensions and of the direct upper corner. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

variable (C : StartingColumnCollar)

theorem extension_subset_face (k : Fin 2) : (C.extension k).finsetCells ⊆ (C.face k).finsetCells := by
  intro u hu
  fin_cases k <;>
    simp [extension, face, mem_openCornerRect] at hu ⊢ <;> omega

theorem faces_disjoint : Pairwise fun k l => Disjoint (C.face k).finsetCells (C.face l).finsetCells := by
  intro k l hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  fin_cases k <;> fin_cases l <;> first
    | exact hne rfl
    | simp [face, mem_openCornerRect] at hx hy
      omega

theorem face_corner_disjoint (k : Fin 2) : Disjoint (C.face k).finsetCells C.corner.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  fin_cases k <;> simp [face, corner, mem_openCornerRect] at hx hy <;> omega

def extensionsCoreCover (M width : ℕ) (hExt : ∀ k, M ∣ C.extensionWidth k)
    (hCollar : ∀ k, M ∣ C.collarWidth k)
    (hFat : ∀ k j, (width : ℤ) ≤ (C.extension k).upper j - (C.extension k).lower j) :
    CohortCoreCover M width ((C.extension 0).finsetCells ∪ (C.extension 1).finsetCells) := by
  have hNormal (k : Fin 2) : (M : ℤ) ∣ (C.extension k).upper (normal k) - (C.extension k).lower (normal k) := by
    rw [C.extension_normal_width]
    exact Int.natCast_dvd_natCast.mpr (hCollar k)
  have hX (k : Fin 2) : (M : ℤ) ∣ (C.extension k).upper 0 - (C.extension k).lower 0 := by
    rw [C.extension_width_x]
    exact Int.natCast_dvd_natCast.mpr (hExt k)
  refine CohortCoreCover.ofIndexed C.extension hFat ?_
    (fun k l h => (C.faces_disjoint h).mono (C.extension_subset_face k) (C.extension_subset_face l)) ?_
  · intro k
    fin_cases k
    · refine ⟨2, fun j hj => ?_⟩
      fin_cases j <;> first | exact hX 0 | exact hNormal 0 | exact (hj rfl).elim
    · refine ⟨1, fun j hj => ?_⟩
      fin_cases j <;> first | exact hX 1 | exact hNormal 1 | exact (hj rfl).elim
  · ext u
    simp [Finset.mem_biUnion, Fin.exists_fin_succ]

def cornerCoreCover (M width : ℕ) (hCollar : ∀ k, M ∣ C.collarWidth k)
    (hFat : ∀ j, (width : ℤ) ≤ C.corner.upper j - C.corner.lower j) :
    CohortCoreCover M width C.corner.finsetCells := by
  refine CohortCoreCover.ofIndexed (fun _ : Unit => C.corner) (fun _ => hFat) ?_
    (fun u v h => (h (Subsingleton.elim u v)).elim) (by simp)
  intro _
  refine ⟨0, fun j hj => ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · change (M : ℤ) ∣ C.corner.upper 1 - C.corner.lower 1
    rw [C.corner_width_y]
    exact Int.natCast_dvd_natCast.mpr (hCollar 0)
  · change (M : ℤ) ∣ C.corner.upper 2 - C.corner.lower 2
    rw [C.corner_width_z]
    exact Int.natCast_dvd_natCast.mpr (hCollar 1)

/-- Removing both collar prisms and the corner leaves exactly the same
auxiliary charge. All three are genuine period-bar tilable base pieces. -/
theorem collar_charge_zero (M : ℕ+)
    (hCollar : ∀ k, (M : ℕ) ∣ C.collarWidth k)
    (hFace : ∀ k j, (C.face k).lower j ≤ (C.face k).upper j)
    (hCorner : ∀ j, C.corner.lower j ≤ C.corner.upper j) :
    finiteRegionCharge (periodPalette M) (((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells) = 0 := by
  have hP (k : Fin 2) : FiniteRegionTiling (periodPalette M) (C.face k).finsetCells := by
    apply (C.face k).exists_periodBarTiling M (normal k) (hFace k)
    rw [C.face_normal_width]
    exact Int.natCast_dvd_natCast.mpr (hCollar k)
  have hK : FiniteRegionTiling (periodPalette M) C.corner.finsetCells := by
    apply C.corner.exists_periodBarTiling M 1 hCorner
    rw [C.corner_width_y]
    exact Int.natCast_dvd_natCast.mpr (hCollar 0)
  have h01 : FiniteRegionTiling (periodPalette M) ((C.face 0).finsetCells ∪ (C.face 1).finsetCells) :=
    (hP 0).union (hP 1) (C.faces_disjoint (show (0 : Fin 2) ≠ 1 by decide))
  exact (h01.union hK (Finset.disjoint_union_left.mpr
    ⟨C.face_corner_disjoint 0, C.face_corner_disjoint 1⟩)).charge_eq_zero

end ContinuousRectangleTilings.StartingColumnCollar
