import Theorems.RectangleTilingsPartitionFatChart
import Theorems.RectangleTilingsNativeAnnulusArbitraryEnclosure
import Theorems.RectangleTilingsNativeCapCornerSelection

/-! Fill the old native escape and its new annulus as one literal prism.
The source room is retained as one cell, and every annular cell is retained.
In particular the outer endpoint phase need not equal the old native phase. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem exists_enlargedNativePrismChart_of_annulus
    (start : ℤ) (height mesh fat : ℕ) (T E : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hFat : 0 < fat) (hFH : fat ≤ height)
    (hTFat : ∀ j, (fat : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hHull : (hull mesh T q y).IsNestedIn E)
    (hLive : ∀ k ∈ TerminalEscapePartition.live mesh T q y, ∀ j,
      (fat : ℤ) ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j -
        (TerminalEscapePartition.primitive mesh T q y k).lower j)
    (C : ExteriorFatChart fat (nativeCapAnnulus start height mesh T E q y))
    (hGrid : ∀ v, (C.cell v).IsGridCell
      (bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y)))
    (hGap : ∀ j l u,
      l ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      u ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      l < u → (fat : ℤ) ≤ u - l) :
    ∃ A : ExteriorFatChart fat (tailPrismBox start height E).finsetCells,
      A.count ≤ 7 + C.count ∧
      ∃ source : Fin A.count, A.cell source = tailPrismBox start height T ∧
      ∃ e : Fin C.count ↪ Fin A.count,
        (∀ v, A.cell (e v) = C.cell v) ∧ (∀ v, source ≠ e v) := by
  classical
  let L := TerminalEscapePartition.live mesh T q y
  let oldBox (i : ↥L) := nativeCapObstacle start height mesh T q y i.val
  let box : ↥L ⊕ Fin C.count → HalfOpenLatticeBox 3 := Sum.elim oldBox C.cell
  have hF : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have hOrdered (j : Fin 2) : T.lower j ≤ T.upper j := by have := hTFat j; omega
  have hSource : (.inl 0 : TerminalEscapePartition.Index) ∈ L := by
    apply (TerminalEscapePartition.mem_live _ _ _ _ _).mpr
    intro j
    rw [TerminalEscapePartition.primitive_source]
    have := hTFat j
    omega
  let source : ↥L := ⟨.inl 0, hSource⟩
  have hOldCover : Finset.univ.biUnion (fun i : ↥L => (oldBox i).finsetCells) =
      tailPrismCells start height (cells mesh T q y) := by
    rw [← TerminalEscapePartition.live_cover mesh T q y hOrdered hX]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, oldBox, nativeCapObstacle,
      ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨i, hl, hu, hp⟩
      exact ⟨hl, hu, i.val, i.property, hp⟩
    · rintro ⟨hl, hu, i, hi, hp⟩
      exact ⟨⟨i, hi⟩, hl, hu, hp⟩
  have hOldSub (i : ↥L) : (oldBox i).finsetCells ⊆
      tailPrismCells start height (cells mesh T q y) := by
    rw [← hOldCover]
    exact Finset.subset_biUnion_of_mem (fun i : ↥L => (oldBox i).finsetCells) (Finset.mem_univ i)
  have hEscape : cells mesh T q y ⊆ E.finsetCells :=
    (hull_contains mesh T q y).trans hHull.finsetCells_subset
  have hCover : Finset.univ.biUnion (fun i => (box i).finsetCells) =
      (tailPrismBox start height E).finsetCells := by
    rw [← nativeCapAnnulus_union_escape start height mesh T E q y hEscape,
      ← hOldCover]
    conv_rhs => lhs; rw [← C.cover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact Or.inr ⟨i, hi⟩
      | inr i => exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨.inr i, hi⟩
      · exact ⟨.inl i, hi⟩
  have hOldPair : Pairwise fun i j : ↥L => Disjoint (oldBox i).finsetCells (oldBox j).finsetCells := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hp := TerminalEscapePartition.primitive_disjoint mesh T q y (hOrdered 1) hX hne
    change z ∈ (tailPrismBox start height (TerminalEscapePartition.primitive mesh T q y i.val)).finsetCells at hzi
    change z ∈ (tailPrismBox start height (TerminalEscapePartition.primitive mesh T q y j.val)).finsetCells at hzj
    rw [← tailPrismCells_box] at hzi hzj
    exact Finset.disjoint_left.mp hp ((mem_tailPrismCells _ _ _ z).mp hzi).2.2
      ((mem_tailPrismCells _ _ _ z).mp hzj).2.2
  have hCross (i : ↥L) (v : Fin C.count) : Disjoint (oldBox i).finsetCells (C.cell v).finsetCells :=
    (nativeCapAnnulus_disjoint_escape start height mesh T E q y).symm.mono (hOldSub i) (C.cell_subset v)
  have hPair : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hOldPair (fun he => hij (congrArg Sum.inl he))
      | inr j => exact hCross i j
    | inr i =>
      cases j with
      | inl j => exact (hCross j i).symm
      | inr j =>
        apply Finset.disjoint_left.mpr
        intro u hu hv
        exact Set.disjoint_left.mp (C.disjoint (fun he => hij (congrArg Sum.inr he)))
          (((C.cell i).mem_finsetCells_iff _).mp hu) (((C.cell j).mem_finsetCells_iff _).mp hv)
  have hWidth (i : ↥L ⊕ Fin C.count) (j : Fin 3) : (fat : ℤ) ≤ (box i).upper j - (box i).lower j := by
    cases i with
    | inl i =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [box, oldBox, Sum.elim_inl, nativeCapObstacle, tailPrismBox, Fin.cons_zero,
          add_sub_cancel_left] using Int.ofNat_le.mpr hFH
      · exact hLive i.val i.property j
    | inr i => exact C.width i j
  let levels := bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y)
  have hCuts (i : ↥L ⊕ Fin C.count) (j : Fin 3) :
      (box i).lower j ∈ levels j ∧ (box i).upper j ∈ levels j := by
    cases i with
    | inl i =>
      have hl : (oldBox i).lower j ∈ Finset.univ.biUnion
          (fun k => {(nativeCapObstacle start height mesh T q y k).lower j,
            (nativeCapObstacle start height mesh T q y k).upper j}) :=
        Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      have hu : (oldBox i).upper j ∈ Finset.univ.biUnion
          (fun k => {(nativeCapObstacle start height mesh T q y k).lower j,
            (nativeCapObstacle start height mesh T q y k).upper j}) :=
        Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)⟩
    | inr i => exact ⟨(hGrid i j).1, (hGrid i j).2.1⟩
  have hConn : RegionPathConnected WireGridAdjacent
      ((tailPrismBox start height E).finsetCells : Set (Site 3)) := by
    intro u v hu hv
    have hp := (tailPrismBox start height E).unit_connected
      (((tailPrismBox start height E).mem_finsetCells_iff _).mp hu)
      (((tailPrismBox start height E).mem_finsetCells_iff _).mp hv)
    apply Relation.ReflTransGen.mono ?_ hp
    rintro x z ⟨hx, hz, j, hStep, hOther⟩
    exact ⟨((tailPrismBox start height E).mem_finsetCells_iff _).mpr hx,
      ((tailPrismBox start height E).mem_finsetCells_iff _).mpr hz,
      j, hStep.imp Eq.symm Eq.symm, hOther⟩
  obtain ⟨A, hCount, e, hCell⟩ := exists_partitionFatChart (.inl source) fat hFat _ box
    hCover hPair hWidth levels hCuts hGap hConn
  have hCard : Fintype.card ↥L ≤ 7 := by
    simpa only [Fintype.card_coe] using TerminalEscapePartition.live_card_le mesh T q y
  refine ⟨A, ?_, e (.inl source), ?_, ⟨fun v => e (.inr v), ?_⟩, ?_, ?_⟩
  · rw [hCount, Fintype.card_sum, Fintype.card_fin]
    omega
  · simpa only [box, Sum.elim_inl, oldBox, source, nativeCapObstacle,
      TerminalEscapePartition.primitive_source] using hCell (.inl source)
  · intro v w he
    exact Sum.inr_injective (e.injective he)
  · intro v
    exact hCell (.inr v)
  · intro v he
    exact Sum.inl_ne_inr (e.injective he)

theorem exists_enlargedNativePrismChart (start : ℤ) (height mesh fat normalRoom sideRoom : ℕ)
    (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool)
    (hMesh : 0 < mesh) (hFat : 0 < fat) (hSide : 0 < sideRoom)
    (hFM : fat ≤ mesh) (hFH : fat ≤ height) (hNH : normalRoom ≤ height)
    (hT : T.IsNestedIn E) (hTFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j)
    (hLowerGap : ∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j)
    (hUpperGap : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j)
    (hTGrid : HasRegularEndpoints B mesh T)
    (hQGrid : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hYGrid : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hEWidth : ∀ j, (sideRoom : ℤ) ≤ E.upper j - E.lower j)
    (hCorner : ∀ j, if corner j then E.lower j + (sideRoom : ℤ) ≤ (hull mesh T q y).lower j
      else (hull mesh T q y).upper j + (sideRoom : ℤ) ≤ E.upper j)
    (hLive : ∀ k ∈ TerminalEscapePartition.live mesh T q y, ∀ j,
      (fat : ℤ) ≤ (TerminalEscapePartition.primitive mesh T q y k).upper j -
        (TerminalEscapePartition.primitive mesh T q y k).lower j) :
    ∃ A : ExteriorFatChart fat (tailPrismBox start height E).finsetCells,
      A.count ≤ 7 + ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3 ∧
      ∃ source target : Fin A.count, source ≠ target ∧
        A.cell source = tailPrismBox start height T ∧
        (A.cell target).IsNestedIn (tailPrismBox start height E) ∧
        (if reflected then (A.cell target).lower 0 = start else (A.cell target).upper 0 = start + height) ∧
        (normalRoom : ℤ) ≤ (A.cell target).upper 0 - (A.cell target).lower 0 ∧
        (∀ j : Fin 2, (if corner j then (A.cell target).lower j.succ = E.lower j
          else (A.cell target).upper j.succ = E.upper j) ∧
          (sideRoom : ℤ) ≤ (A.cell target).upper j.succ - (A.cell target).lower j.succ) := by
  classical
  obtain ⟨C, hCount, hGrid, v, hNest, hFace, hNormal, hLateral⟩ :=
    exists_nativeAnnulusChart_arbitrary_enclosure start height mesh fat normalRoom sideRoom T E B q y D R reflected corner
      hMesh hFat hSide hFM hFH hNH hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner
  have hOrdered (j : Fin 2) := (hT j).2.1
  have hHull := hull_nested mesh T E q y hMesh hT
    (fun j => ⟨(hQInside j).1.le, (hQInside j).2.le⟩) hyInside
  have hTF (j : Fin 2) : (fat : ℤ) ≤ T.upper j - T.lower j :=
    (Int.ofNat_le.mpr hFM).trans (hTFat j)
  have hEF (j : Fin 2) : (fat : ℤ) ≤ E.upper j - E.lower j := by
    have hn := hT j
    have hw := hTF j
    omega
  have hGap : ∀ j l u,
      l ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      u ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j →
      l < u → (fat : ℤ) ≤ u - l := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro l u hl hu hlu
      have hl' := (nativeCapLevels_normal start height mesh T E q y l).mp hl
      have hu' := (nativeCapLevels_normal start height mesh T E q y u).mp hu
      have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hFH
      rcases hl' with rfl | rfl <;> rcases hu' with rfl | rfl <;> omega
    · exact nativeCapLevels_lateral_gap hMesh hFM hTGrid hQGrid hYGrid hOrdered hHull
        hLowerGap hUpperGap hEF k
  obtain ⟨A, hA, source, hSource, e, hCell, hNe⟩ :=
    exists_enlargedNativePrismChart_of_annulus start height mesh fat T E q y hFat hFH hTF hX
      hHull hLive C hGrid hGap
  refine ⟨A, hA.trans (Nat.add_le_add_left hCount 7), source, e v, hNe v, hSource, ?_⟩
  simpa only [hCell] using And.intro hNest (And.intro hFace (And.intro hNormal hLateral))

end ContinuousRectangleTilings
