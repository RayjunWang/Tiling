import Theorems.RectangleTilingsBoundaryReceiverTemplates

/-! Literal cap prisms are read from the actual boundary cells of a bulk chart. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

def boundaryFaceSite (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) : ℤ :=
  if reflected then ambient.upper axis - 1 else ambient.lower axis

def boundaryCapSources {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (lo hi : ℤ) : Finset (Site 3) :=
  (boundaryHostCells A ambient axis reflected).biUnion fun v => ((A.cell v).axisSlab axis lo hi).finsetCells

theorem ExteriorFatChart.boundaryHost_update_mem {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (v : Fin A.count) (hv : v ∈ boundaryHostCells A ambient axis reflected) (u : Site 3) :
    Function.update u axis (boundaryFaceSite ambient axis reflected) ∈ (A.cell v).finsetCells ↔
      ∀ j ≠ axis, (A.cell v).lower j ≤ u j ∧ u j < (A.cell v).upper j := by
  have hFace := (mem_boundaryHostCells A ambient axis reflected v).mp hv
  have hw := A.width v axis
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h j hj
    simpa only [Function.update_of_ne hj] using h j
  · intro h j
    by_cases hj : j = axis
    · subst j
      simp only [Function.update_self, boundaryFaceSite]
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace ⊢ <;> omega
    · simpa only [Function.update_of_ne hj] using h j hj

theorem ExteriorFatChart.boundaryCapSources_mem {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (axis : Fin 3) (reflected : Bool) (lo hi : ℤ) (u : Site 3) :
    u ∈ boundaryCapSources A ambient axis reflected lo hi ↔
      lo ≤ u axis ∧ u axis < hi ∧
        Function.update u axis (boundaryFaceSite ambient axis reflected) ∈ region := by
  classical
  constructor
  · intro hu
    obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hl, hh, ht⟩ := ((A.cell v).mem_axisSlab_finsetCells axis lo hi u).mp hu
    exact ⟨hl, hh, A.cell_subset v ((A.boundaryHost_update_mem hCoarse ambient axis reflected v hv u).mpr ht)⟩
  · rintro ⟨hl, hh, ht⟩
    rw [← A.cover] at ht
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ht
    have hPos (j) : (A.cell v).lower j < (A.cell v).upper j := by have hw := A.width v j; omega
    have hBounds := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((A.cell_subset v).trans hInside) axis
    have hn := ((A.cell v).mem_finsetCells_iff _).mp hv axis
    simp only [Function.update_self] at hn
    have hSelected : v ∈ boundaryHostCells A ambient axis reflected := by
      apply (mem_boundaryHostCells A ambient axis reflected v).mpr
      cases reflected <;> simp only [boundaryFaceSite, Bool.false_eq_true, if_false, if_true] at hn ⊢ <;> omega
    exact Finset.mem_biUnion.mpr ⟨v, hSelected,
      ((A.cell v).mem_axisSlab_finsetCells axis lo hi u).mpr
        ⟨hl, hh, (A.boundaryHost_update_mem hCoarse ambient axis reflected v hSelected u).mp hv⟩⟩

theorem ExteriorFatChart.boundaryCapSources_pairwise_disjoint {coarse : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart coarse region) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (lo hi : ℤ) :
    (boundaryHostCells A ambient axis reflected : Set (Fin A.count)).PairwiseDisjoint
      (fun v => ((A.cell v).axisSlab axis lo hi).finsetCells) := by
  classical
  intro v hv w hw hne
  apply Finset.disjoint_left.mpr
  intro u hu hvu
  have hu' := ((A.cell v).mem_axisSlab_finsetCells axis lo hi u).mp hu
  have hv' := ((A.cell w).mem_axisSlab_finsetCells axis lo hi u).mp hvu
  exact Set.disjoint_left.mp (A.disjoint hne)
    (((A.cell v).mem_finsetCells_iff _).mp ((A.boundaryHost_update_mem hCoarse ambient axis reflected v hv u).mpr hu'.2.2))
    (((A.cell w).mem_finsetCells_iff _).mp ((A.boundaryHost_update_mem hCoarse ambient axis reflected w hw u).mpr hv'.2.2))

end ContinuousRectangleTilings
