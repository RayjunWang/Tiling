import Theorems.RectangleTilingsForeignAnnularChart
import Theorems.RectangleTilingsForeignGridAttachment
import Theorems.RectangleTilingsProtectedPuncturePartition

/-! Attach literal raw-rod annuli to one coarse exterior chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_attachForeignAnnuli_with_cells {V ι : Type} [Fintype V]
    (fat : ℕ) (hFat : 0 < fat) (coarse : ℤ) (hCoarse : (27 * fat : ℕ) < coarse)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (E R : ι → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ)
    (background : ExteriorFatChart coarse (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (E r).finsetCells)))
    (hGrid : ∀ v, (background.cell v).IsGridCell levels)
    (hEndpoints : ∀ r ∈ I, ∀ j, (E r).lower j ∈ levels j ∧ (E r).upper j ∈ levels j)
    (hNest : ∀ r ∈ I, (E r).IsNestedIn B)
    (hR : ∀ r ∈ I, (R r).IsNestedIn (E r))
    (hInner : ∀ r ∈ I, ∀ j, (fat : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j - (E r).lower j = 0 ∨
      (fat : ℤ) ≤ (R r).lower j - (E r).lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (E r).upper j - (R r).upper j = 0 ∨
      (fat : ℤ) ≤ (E r).upper j - (R r).upper j)
    (hNonspan : ∀ r ∈ I, ProjectedRodExterior.NonspanningTwo (E r) (R r))
    (hPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1)
    (hClear : ∀ r ∈ I, ∀ v, (E r).SeparatedBy (W v) 1)
    (hFace : ∀ r ∈ I, ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < (E r).lower axis ∧ (E r).lower axis < (R r).lower axis else
      (R r).upper axis < (E r).upper axis ∧ (E r).upper axis < B.upper axis) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ background.count + 27 * I.card ∧
      ∀ r ∈ I, ∀ c, AnnularGridValid (E r) (R r) c →
        ∃ v, A.cell v = annularGridCell (E r) (R r) c := by
  classical
  let wholeW := Finset.univ.biUnion fun v => (W v).finsetCells
  let pieces (r : ↥I) := (E r.val).finsetCells \ (R r.val).finsetCells
  have hFat' : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have hFineCoarse : (fat : ℤ) ≤ coarse := by
    have hf := Int.natCast_nonneg fat
    push_cast at hCoarse
    omega
  have hPatch (r : ↥I) : ∃ A : ExteriorFatChart fat (pieces r), A.count ≤ 27 ∧
      ∀ c, AnnularGridValid (E r.val) (R r.val) c →
        ∃ v, A.cell v = annularGridCell (E r.val) (R r.val) c :=
    exists_foreignAnnularChart_with_cells (E r.val) (R r.val) fat hFat' (hR r.val r.property)
      (hInner r.val r.property) (hLower r.val r.property) (hUpper r.val r.property) (hNonspan r.val r.property)
  choose patch hPatchCount hPatchCells using hPatch
  have hPos (r : ι) (hr : r ∈ I) (j : Fin 3) : (E r).lower j < (E r).upper j := by
    have hn := hR r hr j
    have hi := hInner r hr j
    omega
  have hES (r : ι) (hr : r ∈ I) : (E r).finsetCells ⊆ B.finsetCells \ wholeW := by
    intro u hu
    have he := ((E r).mem_finsetCells_iff _).mp hu
    refine Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff _).mpr (fun j =>
      ⟨(hNest r hr j).1.trans (he j).1, (he j).2.trans_le (hNest r hr j).2.2⟩), ?_⟩
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp ((hClear r hr v).disjoint_finsetCells (by norm_num)) hu hv
  have hRE (r : ι) (hr : r ∈ I) : (R r).finsetCells ⊆ (E r).finsetCells := by
    intro u hu
    rw [HalfOpenLatticeBox.mem_finsetCells_iff] at hu ⊢
    intro j
    exact ⟨(hR r hr j).1.trans (hu j).1, (hu j).2.trans_le (hR r hr j).2.2⟩
  have hPairE : (I : Set ι).PairwiseDisjoint (fun r => (E r).finsetCells) := by
    intro r hr t ht hrt
    exact (hPair hr ht hrt).disjoint_finsetCells (by norm_num)
  have hOuter (r : ↥I) : Disjoint (B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells)) (pieces r) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r.val, r.property, (Finset.mem_sdiff.mp hv).1⟩))
  have hLocalPair : Pairwise fun r t : ↥I => Disjoint (pieces r) (pieces t) := by
    intro r t hrt
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hPairE r.property t.property (fun h => hrt (Subtype.ext h)))
      (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1
  have hAttach (r : ↥I) : ∃ v w, FatRectangularFaceAdjacent fat (background.cell v) ((patch r).cell w) := by
    obtain ⟨axis, reflected, hF⟩ := hFace r.val r.property
    have hOuterFace : if reflected then B.lower axis < (E r.val).lower axis else (E r.val).upper axis < B.upper axis := by
      cases reflected
      · exact hF.2
      · exact hF.1
    have hSiteE := enclosureFaceNeighborSite_mem_exterior B I E r.val r.property (E r.val) rfl axis reflected
      (hNest r.val r.property) (hPos r.val r.property) hOuterFace
      (fun t ht htr => hPair r.property ht (Ne.symm htr))
    have hSite : enclosureFaceNeighborSite (E r.val) axis reflected ∈
        B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells) := by
      obtain ⟨hB, hNo⟩ := Finset.mem_sdiff.mp hSiteE
      refine Finset.mem_sdiff.mpr ⟨hB, ?_⟩
      intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
        exact enclosureFaceNeighborSite_avoids (E r.val) (W v) axis reflected (hPos r.val r.property)
          (hClear r.val r.property v) hv
      · exact hNo hu
    apply background.attachable_foreign_patch levels hGrid fat (patch r) (E r.val) axis reflected hFat
      Finset.sdiff_subset (hEndpoints r.val r.property) (hPos r.val r.property) hSite
    · have hCount := hPatchCount r
      have hm : ((patch r).count * fat : ℕ) ≤ 27 * fat := Nat.mul_le_mul_right fat hCount
      exact (Int.ofNat_le.mpr hm).trans_lt hCoarse
    · intro x hx hLayer
      apply Finset.mem_sdiff.mpr ⟨hx, ?_⟩
      intro hRaw
      have hRawAxis := (((R r.val).mem_finsetCells_iff _).mp hRaw) axis
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hF hLayer <;> omega
  obtain ⟨A, hCount, _, hCells⟩ :=
    (background.weakenFat hFineCoarse).attach_preserving pieces patch hOuter hLocalPair hAttach
  have hPieces : Finset.univ.biUnion pieces = I.biUnion fun r => (E r).finsetCells \ (R r).finsetCells := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ => ⟨r.val, r.property, hr⟩,
      fun ⟨r, hr, hu⟩ => ⟨⟨r, hr⟩, hu⟩⟩
  have hRegion : (B.finsetCells \ (wholeW ∪ I.biUnion fun r => (E r).finsetCells)) ∪ Finset.univ.biUnion pieces =
      B.finsetCells \ (wholeW ∪ I.biUnion fun r => (R r).finsetCells) := by
    rw [hPieces]
    exact protected_enclosure_partition B.finsetCells wholeW I (fun r => (E r).finsetCells)
      (fun r => (R r).finsetCells) hES hRE hPairE
  have hSum : ∑ r : ↥I, (patch r).count ≤ 27 * I.card := by
    have h := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset ↥I)) => hPatchCount r)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm] using h
  have countCast {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U) :
      (h ▸ C).count = C.count := by cases h; rfl
  refine ⟨hRegion ▸ A, ?_, ?_⟩
  · rw [countCast]
    simpa only [ExteriorFatChart.weakenFat] using hCount.trans_le (Nat.add_le_add_left hSum background.count)
  · intro r hr c hc
    obtain ⟨v, hv⟩ := hPatchCells ⟨r, hr⟩ c hc
    obtain ⟨w, hw⟩ := hCells ⟨r, hr⟩ v
    have preserve {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U)
        (j : Fin C.count) : (h ▸ C).cell (Fin.cast (countCast h C).symm j) = C.cell j := by
      cases h
      rfl
    exact ⟨_, (preserve hRegion A w).trans (hw.trans hv)⟩

theorem exists_attachForeignAnnuli {V ι : Type} [Fintype V]
    (fat : ℕ) (hFat : 0 < fat) (coarse : ℤ) (hCoarse : (27 * fat : ℕ) < coarse)
    (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
    (I : Finset ι) (E R : ι → HalfOpenLatticeBox 3)
    (levels : Fin 3 → Finset ℤ)
    (background : ExteriorFatChart coarse (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (E r).finsetCells)))
    (hGrid : ∀ v, (background.cell v).IsGridCell levels)
    (hEndpoints : ∀ r ∈ I, ∀ j, (E r).lower j ∈ levels j ∧ (E r).upper j ∈ levels j)
    (hNest : ∀ r ∈ I, (E r).IsNestedIn B)
    (hR : ∀ r ∈ I, (R r).IsNestedIn (E r))
    (hInner : ∀ r ∈ I, ∀ j, (fat : ℤ) ≤ (R r).upper j - (R r).lower j)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j - (E r).lower j = 0 ∨
      (fat : ℤ) ≤ (R r).lower j - (E r).lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (E r).upper j - (R r).upper j = 0 ∨
      (fat : ℤ) ≤ (E r).upper j - (R r).upper j)
    (hNonspan : ∀ r ∈ I, ProjectedRodExterior.NonspanningTwo (E r) (R r))
    (hPair : (I : Set ι).Pairwise fun r t => (E r).SeparatedBy (E t) 1)
    (hClear : ∀ r ∈ I, ∀ v, (E r).SeparatedBy (W v) 1)
    (hFace : ∀ r ∈ I, ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < (E r).lower axis ∧ (E r).lower axis < (R r).lower axis else
      (R r).upper axis < (E r).upper axis ∧ (E r).upper axis < B.upper axis) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \
      ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)),
      A.count ≤ background.count + 27 * I.card := by
  obtain ⟨A, hCount, _⟩ := exists_attachForeignAnnuli_with_cells fat hFat coarse hCoarse
    B W I E R levels background hGrid hEndpoints hNest hR hInner hLower hUpper hNonspan hPair hClear hFace
  exact ⟨A, hCount⟩

end ContinuousRectangleTilings
