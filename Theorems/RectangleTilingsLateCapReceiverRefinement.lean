import Theorems.RectangleTilingsLateCapReceiverCells
import Theorems.RectangleTilingsPrivateWrapperHoles

/-! Insert actual late cap receiver cells and preserve every unselected native mark. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.refine_lateCapReceivers_preserving
    {region : Finset (Site 3)} {coarse fat : ℕ} (A : ExteriorFatChart coarse region)
    (hFat : 0 < fat) (hCoarse : 27 * (27 * fat + 1) < coarse)
    (selected : Finset (Fin A.count))
    (receiver late : Fin A.count → HalfOpenLatticeBox 3)
    (axis : Fin A.count → Fin 3) (reflected : Fin A.count → Bool)
    (hGeometry : ∀ v ∈ selected, LateCapReceiverCellGeometry (27 * fat + 1)
      (A.cell v) (receiver v) (late v) (axis v) (reflected v))
    (hClosed : ∀ v ∈ selected, A.closedFace v (axis v) (reflected v)) :
    ∃ C : ExteriorFatChart fat (region \ selected.biUnion (fun v => (late v).finsetCells)),
      C.count ≤ 27 * A.count ∧
      (∀ v, v ∉ selected → ∃ w, C.cell w = A.cell v) ∧
      (∀ v ∈ selected, ∀ c, AnnularGridValid (A.cell v) (late v) c →
        ∃ w, C.cell w = annularGridCell (A.cell v) (late v) c) ∧
      ∀ v ∈ selected, ∃ w, C.cell w = annularGridCell (A.cell v) (late v)
        (lateCapReceiverTailChoice (axis v) (reflected v)) := by
  classical
  let mid := 27 * fat + 1
  have hMid : 0 < mid := by dsimp [mid]; omega
  have hCoarseMid : (mid : ℤ) ≤ coarse := by exact_mod_cast (by dsimp [mid]; omega : mid ≤ coarse)
  let pieces (v : Fin A.count) := if v ∈ selected then (A.cell v).finsetCells \ (late v).finsetCells
    else (A.cell v).finsetCells
  have hLocal (v : Fin A.count) :
      ∃ P : ExteriorFatChart mid (pieces v), P.count ≤ 27 ∧
        (v ∉ selected → ∃ w, P.cell w = A.cell v) ∧
        (v ∈ selected → ∀ c, AnnularGridValid (A.cell v) (late v) c →
          ∃ w, P.cell w = annularGridCell (A.cell v) (late v) c) := by
    by_cases hv : v ∈ selected
    · obtain ⟨P, hCount, hCells⟩ := (hGeometry v hv).exists_annularPatch hMid
      have hPiece : pieces v = (A.cell v).finsetCells \ (late v).finsetCells := if_pos hv
      let Q : ExteriorFatChart mid (pieces v) :=
        ⟨P.count, P.cell, P.root, P.cover.trans hPiece.symm, P.disjoint, P.width, P.connected⟩
      exact ⟨Q, hCount, fun hn => (hn hv).elim, fun _ => hCells⟩
    · have hWidth (j) : (mid : ℤ) ≤ (A.cell v).upper j - (A.cell v).lower j :=
        hCoarseMid.trans (A.width v j)
      let P := ExteriorFatChart.singleBox mid (A.cell v) hWidth
      have hPiece : pieces v = (A.cell v).finsetCells := if_neg hv
      let Q : ExteriorFatChart mid (pieces v) :=
        ⟨P.count, P.cell, P.root, P.cover.trans hPiece.symm, P.disjoint, P.width, P.connected⟩
      exact ⟨Q, by change 1 ≤ 27; decide, fun _ => ⟨P.root, rfl⟩, fun hp => (hv hp).elim⟩
  choose patch hCount hPreserve hAnnular using hLocal
  have hInside (v) : pieces v ⊆ (A.cell v).finsetCells := by
    by_cases hv : v ∈ selected <;> simp only [pieces, hv, if_true, if_false]
    · exact Finset.sdiff_subset
    · exact Finset.Subset.refl _
  have hFree (v) (j : Fin 3) (side : Bool) : A.closedFace v j (!side) ∨
      ∀ x ∈ (A.cell v).finsetCells,
        (if side then x j = (A.cell v).lower j else x j + 1 = (A.cell v).upper j) → x ∈ pieces v := by
    by_cases hv : v ∈ selected
    · by_cases hj : j = axis v
      · subst j
        by_cases hs : side = reflected v
        · right
          simpa only [pieces, if_pos hv] using (hGeometry v hv).free_face hMid (axis v) side (Or.inr hs)
        · left
          have hb : (!side) = reflected v := by
            cases side <;> cases hr : reflected v
            · exact (hs hr.symm).elim
            · rfl
            · rfl
            · exact (hs hr.symm).elim
          simpa only [hb] using hClosed v hv
      · right
        simpa only [pieces, if_pos hv] using (hGeometry v hv).free_face hMid j side (Or.inl hj)
    · right
      intro x hx _
      simpa only [pieces, if_neg hv] using hx
  obtain ⟨C₀, hNewCount, hNewCells⟩ := A.refine_receiverCells_preserving hFat hCoarse pieces patch hCount hInside hFree
  let holes (v : Fin A.count) := if v ∈ selected then (late v).finsetCells else ∅
  have hHoleSubset (v) : holes v ⊆ (A.cell v).finsetCells := by
    by_cases hv : v ∈ selected
    · simpa only [holes, if_pos hv] using (hGeometry v hv).nested.finsetCells_subset
    · simp only [holes, if_neg hv, Finset.empty_subset]
  have hDisjoint : Pairwise fun v w => Disjoint (A.cell v).finsetCells (A.cell w).finsetCells := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (A.disjoint hvw)
      (((A.cell v).mem_finsetCells_iff x).mp hx) (((A.cell w).mem_finsetCells_iff x).mp hy)
  have hHoles : (Finset.univ.biUnion holes) = selected.biUnion (fun v => (late v).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      by_cases hs : v ∈ selected
      · exact ⟨v, hs, by simpa only [holes, if_pos hs] using hv⟩
      · simpa only [holes, if_neg hs, Finset.notMem_empty] using hv
    · rintro ⟨v, hv, hx⟩
      exact ⟨v, by simpa only [holes, if_pos hv] using hx⟩
  have hRegion : (Finset.univ.biUnion pieces) = region \ selected.biUnion (fun v => (late v).finsetCells) := by
    have hP (v) : pieces v = (A.cell v).finsetCells \ holes v := by
      by_cases hv : v ∈ selected <;> simp [pieces, holes, hv]
    rw [Finset.biUnion_congr rfl (fun v _ => hP v), PrivateWrapper.biUnion_sdiff_owned _ _ hDisjoint hHoleSubset,
      A.cover, hHoles]
  let C : ExteriorFatChart fat (region \ selected.biUnion (fun v => (late v).finsetCells)) :=
    ⟨C₀.count, C₀.cell, C₀.root, C₀.cover.trans hRegion, C₀.disjoint, C₀.width, C₀.connected⟩
  refine ⟨C, hNewCount, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw⟩ := hPreserve v hv
    obtain ⟨z, hz⟩ := hNewCells v w
    exact ⟨z, hz.trans hw⟩
  · intro v hv c hc
    obtain ⟨w, hw⟩ := hAnnular v hv c hc
    obtain ⟨z, hz⟩ := hNewCells v w
    exact ⟨z, hz.trans hw⟩
  · intro v hv
    obtain ⟨w, hw⟩ := hAnnular v hv _ ((hGeometry v hv).tail_valid hMid)
    obtain ⟨z, hz⟩ := hNewCells v w
    exact ⟨z, hz.trans hw⟩

end ContinuousRectangleTilings
