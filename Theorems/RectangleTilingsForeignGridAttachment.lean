import Theorems.RectangleTilingsLocalCohortOutlet
import Theorems.RectangleTilingsPrivateWrapperForeignExterior

/-! Actual coarse-grid neighbors at a free enclosure face. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

def enclosureFaceNeighborSite (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) : Site 3 :=
  Function.update E.lower axis (if reflected then E.lower axis - 1 else E.upper axis)

theorem enclosureFaceNeighborSite_avoids (E R : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hPos : ∀ j, E.lower j < E.upper j)
    (hSep : E.SeparatedBy R 1) : enclosureFaceNeighborSite E axis reflected ∉ R.finsetCells := by
  intro hu
  obtain ⟨j, hs | hs⟩ := hSep
  all_goals
    have hr := ((R.mem_finsetCells_iff _).mp hu) j
    have hp := hPos j
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [enclosureFaceNeighborSite, Function.update_self,
        Bool.false_eq_true, if_false, if_true] at hr <;> omega
    · simp only [enclosureFaceNeighborSite, Function.update_of_ne hj] at hr
      omega

theorem enclosureFaceNeighborSite_mem_exterior {ι : Type*}
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (r : ι) (hr : r ∈ I) (E : HalfOpenLatticeBox 3) (hE : obstacle r = E)
    (axis : Fin 3) (reflected : Bool) (hNested : E.IsNestedIn ambient)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hFace : if reflected then ambient.lower axis < E.lower axis else E.upper axis < ambient.upper axis)
    (hClear : ∀ t ∈ I, t ≠ r → E.SeparatedBy (obstacle t) 1) :
    enclosureFaceNeighborSite E axis reflected ∈ cohortCommonExterior ambient I obstacle := by
  classical
  let u := enclosureFaceNeighborSite E axis reflected
  have hU (j : Fin 3) : ambient.lower j ≤ u j ∧ u j < ambient.upper j := by
    by_cases hj : j = axis
    · subst j
      cases reflected <;> simp only [u, enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true,
        if_false, if_true] at hFace ⊢ <;> have hn := hNested axis <;> have hp := hPos axis <;> omega
    · simpa only [u, enclosureFaceNeighborSite, Function.update_of_ne hj] using
        And.intro (hNested j).1 ((hPos j).trans_le (hNested j).2.2)
  have hCollar : u ∈ {x | ∀ j, max (ambient.lower j) (E.lower j - 1) ≤ x j ∧
      x j < min (ambient.upper j) (E.upper j + 1)} := by
    intro j
    have hj := hU j
    by_cases he : j = axis
    · subst j
      cases reflected <;> simp only [u, enclosureFaceNeighborSite, Function.update_self,
        Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
        have hp := hPos axis <;> constructor
      all_goals first | exact max_le (by omega) (by omega) | exact lt_min (by omega) (by omega)
    · simp only [u, enclosureFaceNeighborSite, Function.update_of_ne he]
      exact ⟨max_le (hNested j).1 (by omega),
        lt_min ((hPos j).trans_le (hNested j).2.2) (by have h := hPos j; omega)⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨(ambient.mem_finsetCells_iff _).mpr hU, ?_⟩
  intro h
  obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp h
  by_cases he : t = r
  · subst t
    rw [hE] at hu
    have hp := ((E.mem_finsetCells_iff _).mp hu) axis
    cases reflected <;> simp only [u, enclosureFaceNeighborSite, Function.update_self,
      Bool.false_eq_true, if_false, if_true] at hp <;> omega
  · exact Set.disjoint_left.mp (clipped_collar_avoids_box ambient E (obstacle t) (hClear t ht he))
      hCollar (((obstacle t).mem_finsetCells_iff _).mp hu)

theorem ExteriorFatChart.enclosure_face_grid_neighbor {coarse : ℤ} {U : Finset (Site 3)}
    (A : ExteriorFatChart coarse U) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hEndpoints : ∀ j, E.lower j ∈ levels j ∧ E.upper j ∈ levels j)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hSite : enclosureFaceNeighborSite E axis reflected ∈ U) :
    ∃ v, (if reflected then E.lower axis = (A.cell v).upper axis
      else E.upper axis = (A.cell v).lower axis) ∧
      ∀ j ≠ axis, coarse ≤ min (E.upper j) ((A.cell v).upper j) - max (E.lower j) ((A.cell v).lower j) := by
  classical
  rw [← A.cover] at hSite
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hSite
  have hu := ((A.cell v).mem_finsetCells_iff _).mp hv
  refine ⟨v, ?_, ?_⟩
  · cases reflected
    · have h := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, Bool.false_eq_true, if_false] at h
      change (A.cell v).lower axis ≤ E.upper axis ∧ E.upper axis < (A.cell v).upper axis at h
      have hl := (hGrid v).level_outside (hEndpoints axis).2
      simp only [Bool.false_eq_true, if_false]
      omega
    · have h := hu axis
      simp only [enclosureFaceNeighborSite, Function.update_self, if_true] at h
      change (A.cell v).lower axis ≤ E.lower axis - 1 ∧ E.lower axis - 1 < (A.cell v).upper axis at h
      have hl := (hGrid v).level_outside (hEndpoints axis).1
      simp only [if_true]
      omega
  · intro j hj
    have h := hu j
    simp only [enclosureFaceNeighborSite, Function.update_of_ne hj] at h
    have hlo := (hGrid v).level_outside (hEndpoints j).1
    have hhi := (hGrid v).level_outside (hEndpoints j).2
    have hlEq : (A.cell v).lower j = E.lower j := by omega
    have huLe : (A.cell v).upper j ≤ E.upper j := by have hp := hPos j; omega
    rw [min_eq_right huLe, hlEq, max_self]
    simpa only [hlEq] using A.width v j

/-- A literal free enclosure face attaches the constant-size raw annulus
to its actual coarse neighbor. No raw endpoint is inserted into the
coarse cut list, and reflected lower faces use the same checked proof. -/
theorem ExteriorFatChart.attachable_foreign_patch {coarse : ℤ} {U region : Finset (Site 3)}
    (A : ExteriorFatChart coarse U) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (fat : ℕ) (patch : ExteriorFatChart fat region)
    (E : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hFat : 0 < fat) (hNested : region ⊆ E.finsetCells)
    (hEndpoints : ∀ j, E.lower j ∈ levels j ∧ E.upper j ∈ levels j)
    (hPos : ∀ j, E.lower j < E.upper j)
    (hSite : enclosureFaceNeighborSite E axis reflected ∈ U)
    (hWide : ((patch.count * fat : ℕ) : ℤ) < coarse)
    (hFree : ∀ x ∈ E.finsetCells, (if reflected then x axis = E.lower axis
      else x axis + 1 = E.upper axis) → x ∈ region) :
    ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) (patch.cell w) := by
  obtain ⟨v, hMeet, hWindow⟩ := A.enclosure_face_grid_neighbor levels hGrid E axis reflected hEndpoints hPos hSite
  obtain ⟨w, hContact⟩ := patch.face_of_wide_partial_interface E (A.cell v) axis reflected hFat hNested hMeet
    (fun j hj => hWide.trans_le (hWindow j hj)) hFree (hPos axis)
  exact ⟨v, w, hContact⟩

end ContinuousRectangleTilings
