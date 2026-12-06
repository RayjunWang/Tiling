import Theorems.RectangleTilingsProjectedRodExterior
import Theorems.RectangleTilingsAttachExteriorCharts

/-! A connected coarse exterior for tubes meeting literal native room faces. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- A straight tube ends at an ambient face or at the actual face of
a removed node. Only the tube core's transverse window must fit in the
node; the positive lateral collar remains outside that node. -/
structure TubeEndAttachment {ι : Type} (S : Finset ι) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : HalfOpenLatticeBox 3) (axis : Fin 3) : Prop where
  lower : outer.lower axis = B.lower axis ∨ ∃ i ∈ S,
    (node i).upper axis = outer.lower axis ∧ (node i).lower axis < (node i).upper axis ∧
    ∀ j ≠ axis, (node i).lower j ≤ core.lower j ∧ core.upper j ≤ (node i).upper j
  upper : outer.upper axis = B.upper axis ∨ ∃ i ∈ S,
    (node i).lower axis = outer.upper axis ∧ (node i).lower axis < (node i).upper axis ∧
    ∀ j ≠ axis, (node i).lower j ≤ core.lower j ∧ core.upper j ≤ (node i).upper j

theorem TubeEndAttachment.endSites_disjoint {ι : Type} {S : Finset ι} {B : HalfOpenLatticeBox 3}
    {node : ι → HalfOpenLatticeBox 3} {outer core : HalfOpenLatticeBox 3} {axis : Fin 3}
    (A : TubeEndAttachment S B node outer core axis) :
    Disjoint (B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells})
      (StraightCorridorShell.endSites outer core axis) := by
  apply Set.disjoint_left.mpr
  intro u hu he
  obtain ⟨he | he, ht⟩ := he
  · rcases A.lower with hb | ⟨i, hi, hFace, hPos, hTrans⟩
    · have hh := (hu.1 axis).1
      omega
    · apply hu.2 ⟨i, hi, ?_⟩
      intro j
      by_cases hj : j = axis
      · subst j
        omega
      · exact ⟨(hTrans j hj).1.trans (ht j hj).1,
          (ht j hj).2.trans_le (hTrans j hj).2⟩
  · rcases A.upper with hb | ⟨i, hi, hFace, hPos, hTrans⟩
    · have hh := (hu.1 axis).2
      omega
    · apply hu.2 ⟨i, hi, ?_⟩
      intro j
      by_cases hj : j = axis
      · subst j
        omega
      · exact ⟨(hTrans j hj).1.trans (ht j hj).1,
          (ht j hj).2.trans_le (hTrans j hj).2⟩

/-- Remove actual separated native rooms and then their straight tube
cores. The shared native endpoint faces are allowed to touch the tubes.
Their end-neighbor exclusion follows from `TubeEndAttachment`. -/
theorem attachedTubeNetwork_exterior_connected {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ)
    (hNodeNest : ∀ i ∈ S, (node i).IsNestedIn B)
    (hNodePos : ∀ i ∈ S, ∀ j, (node i).lower j < (node i).upper j)
    (hNonspan : ∀ i ∈ S, ProjectedRodExterior.NonspanningTwo B (node i))
    (hNodePair : (S : Set ι).Pairwise fun i k => (node i).SeparatedBy (node k) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOuterNest : ∀ e ∈ T, (outer e).IsNestedIn B)
    (hOuterNode : ∀ e ∈ T, ∀ i ∈ S, Disjoint (outer e).cells (node i).cells)
    (hEnds : ∀ e ∈ T, TubeEndAttachment S B node (outer e) (core e) (axis e))
    (hTubePair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells) :
    RegionPathConnected WireGridAdjacent
      (B.cells \ ({u | ∃ i ∈ S, u ∈ (node i).cells} ∪ {u | ∃ e ∈ T, u ∈ (core e).cells})) := by
  have hBase := ProjectedRodExterior.connected_exterior S B node hNodeNest hNodePos hNonspan hNodePair
  have hBaseEq : (cohortCommonExterior B S node : Set (Site 3)) =
      B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells} := by
    ext u
    simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  rw [hBaseEq] at hBase
  have hLateral (e : ε) (he : e ∈ T) : (outer e).cells \ (core e).cells ⊆
      B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells} := by
    intro u hu
    refine ⟨fun j => ⟨(hOuterNest e he j).1.trans (hu.1 j).1,
      (hu.1 j).2.trans_le (hOuterNest e he j).2.2⟩, ?_⟩
    rintro ⟨i, hi, hui⟩
    exact Set.disjoint_left.mp (hOuterNode e he i hi) hu.1 hui
  have hResult := StraightCorridorShell.ambient_sdiff_finite_cores_connected T outer core axis g
    hShell hg hBase hLateral (fun e he => (hEnds e he).endSites_disjoint)
    (fun e he f hf hne => Set.disjoint_left.mpr fun _ hu hf' =>
      Set.disjoint_left.mp (hTubePair e he f hf hne) hu.1 hf')
  have hEq : (B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells}) \ {u | ∃ e ∈ T, u ∈ (core e).cells} =
      B.cells \ ({u | ∃ i ∈ S, u ∈ (node i).cells} ∪ {u | ∃ e ∈ T, u ∈ (core e).cells}) := by
    ext u
    simp only [Set.mem_diff, Set.mem_union]
    tauto
  rwa [hEq] at hResult

/-- The actual endpoint grid gives a finite fat chart of the common
exterior. Node/tube contacts need no artificial positive gap. -/
theorem exists_attachedTubeNetwork_fatChart {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ)
    (hNodeNest : ∀ i ∈ S, (node i).IsNestedIn B)
    (hNodePos : ∀ i ∈ S, ∀ j, (node i).lower j < (node i).upper j)
    (hNonspan : ∀ i ∈ S, ProjectedRodExterior.NonspanningTwo B (node i))
    (hNodePair : (S : Set ι).Pairwise fun i k => (node i).SeparatedBy (node k) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOuterNest : ∀ e ∈ T, (outer e).IsNestedIn B)
    (hOuterNode : ∀ e ∈ T, ∀ i ∈ S, Disjoint (outer e).cells (node i).cells)
    (hEnds : ∀ e ∈ T, TubeEndAttachment S B node (outer e) (core e) (axis e))
    (hTubePair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells)
    (levels : Fin 3 → Finset ℤ) (N fat : ℕ)
    (hN : ∀ j, (levels j).card ≤ N)
    (hAmbient : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodeCuts : ∀ i ∈ S, ∀ j, (node i).lower j ∈ levels j ∧ (node i).upper j ∈ levels j)
    (hCoreCuts : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x)
    (hNE : (B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)).Nonempty) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)),
      A.count ≤ (N * N) ^ 3 ∧ ∀ v, (A.cell v).IsGridCell levels := by
  classical
  let obstacle : ι ⊕ ε → HalfOpenLatticeBox 3 := Sum.elim node core
  let U := S.disjSum T
  have hExact : cohortCommonExterior B U obstacle =
      B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
        T.biUnion fun e => (core e).finsetCells) := by
    ext u
    simp [cohortCommonExterior, U, obstacle]
  have hSet : (cohortCommonExterior B U obstacle : Set (Site 3)) =
      B.cells \ ({u | ∃ i ∈ S, u ∈ (node i).cells} ∪ {u | ∃ e ∈ T, u ∈ (core e).cells}) := by
    rw [hExact]
    ext u
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  have hConn := attachedTubeNetwork_exterior_connected S T B node outer core axis g
    hNodeNest hNodePos hNonspan hNodePair hShell hg hOuterNest hOuterNode hEnds hTubePair
  rw [← hSet] at hConn
  obtain ⟨n, cell, root, hn, hCover, hDisjoint, hWidth, hGrid, hConnected⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels B U obstacle N fat hN hAmbient
      (by intro i hi; cases i with
          | inl i => exact hNodeCuts i (Finset.inl_mem_disjSum.mp hi)
          | inr e => exact hCoreCuts e (Finset.inr_mem_disjSum.mp hi))
      hGap hConn (hExact ▸ hNE)
  exact ⟨⟨n, cell, root, hCover.trans hExact, hDisjoint, hWidth, hConnected⟩, hn, hGrid⟩

end ContinuousRectangleTilings
