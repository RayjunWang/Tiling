import Theorems.RectangleTilingsHeterogeneousProducerOuterGeometry
import Theorems.RectangleTilingsLiteralProducerSliceExterior
import Theorems.RectangleTilingsRegisteredProducerOuterSlices
import Theorems.RectangleTilingsRegularCollectorEndpoints
import Theorems.RectangleTilingsSelectedCollectorRegularity

/-! Select the actual second collector from original producer windows.
Both spine ends, every primitive's regular endpoints, and all real-ambient
slice paths are constructed simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedLiteralProducerOuterGeometry
    {P : Finset (Box 3)} {M a : ℕ}
    {κ ι χ : Type} [Fintype κ] {producerK producerGap : κ → ℕ}
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (X : ∀ i, ExteriorReceiver P M a (producerK i) (producerGap i) (R (own i)))
    (window : κ → HalfOpenLatticeBox 2)
    (mesh : ℕ+) (frameBound rodBound height N K gap margin length : ℕ)
    (A B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (hBase : B.IsNestedIn A) (hInset : ∀ j, A.lower j < B.lower j ∧ B.upper j < A.upper j)
    (hAxis : ∀ i, (X i).axis = 0)
    (hWindowPositive : ∀ (i : κ) (j : Fin 2), (window i).lower j < (window i).upper j)
    (hFrameBound : ∀ (i : κ) (j : Fin 2),
      (window i).upper j - (window i).lower j ≤ (frameBound : ℤ))
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K)
    (hLength : (mesh : ℕ) ∣ length) (hMargin : (mesh : ℕ) ≤ margin)
    (hMarginPeriod : (mesh : ℕ) ∣ margin) (hGap : 1 ≤ gap)
    (hSourceNormal : ∀ i, lower ≤ (X i).sourceCollarStart height ∧
      (X i).sourceCollarStart height + (height : ℤ) ≤ upper)
    (hWindowInside : ∀ i, (window i).IsNestedIn B)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hColumnRoom : ∀ j, 2 * (lookupWidth N (N + K) mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap : ℤ) + mesh + 2 * margin ≤ B.upper j - B.lower j)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ B.upper 1 - B.lower 1)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap + mesh + 2 * margin ≤ B.upper 1 - B.lower 1)
    (hFrameCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (producerWindowSeed (X i) (window i)).SeparatedBy (R r)
        (RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
          gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hFramePair : Pairwise fun i k => (producerWindowSeed (X i) (window i)).SeparatedBy (producerWindowSeed (X k) (window k))
      (2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin +
        gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ upper - lower)
    (hEndRoom : ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0)
    (hLateral : ∀ j, ((frameBound + 4 * (mesh : ℕ) + rodBound : ℕ) : ℤ) +
      2 * RodTerminalEscapes.radius N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1
      (PrivateWrapper.selectedHullBound N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (I : Finset χ) (producer : χ → LiteralProducer A)
    (hRegistered : ∀ i ∈ I, ∀ Q ∈ (producer i).registry, ∃ r ∈ J, R r = Q)
    (hProducerPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Q ∈ (producer i).registry,
      ∀ U ∈ (producer j).registry, Q.SeparatedBy U 1) :
    ∃ T : κ → HalfOpenLatticeBox 2,
      (∀ i, HasRegularEndpoints B mesh (T i)) ∧
      (∀ i, (window i).IsNestedIn (T i)) ∧
      let start := fun i => (X i).sourceCollarStart height
    ∃ (q : κ → Site 2) (y : κ → ℤ) (level spineY left right : ℤ),
      PrivateWrapper.SelectedPlacement J T R normal own start (fun _ => height) B lower upper phase
        N K mesh (frameBound + 4 * (mesh : ℕ) + rodBound) mesh gap margin length q y level spineY ∧
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
          (primitive mesh (T i) (q i) (y i) v).lower j) ∧
      RegularCutAt B mesh 0 left ∧ RegularCutAt B mesh 0 right ∧
      PrivateWrapper.leftEdge B margin ≤ left ∧ right ≤ PrivateWrapper.rightEdge B margin ∧
      (mesh : ℤ) ≤ right - left ∧
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) ∧
      (∀ v, HasRegularEndpoints B mesh (RodPrivateColumns.transverse
        (PrivateWrapper.cell mesh T q y start (fun _ => height) level length left right spineY v))) ∧
      (∀ u ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY,
        lower ≤ u 0 ∧ u 0 < upper) ∧
      Disjoint (PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY)
        (J.biUnion fun r => (R r).finsetCells) ∧
      ∀ z, RegionPathConnected LatticeUnitAdjacent
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          I.biUnion (fun i => (producer i).cells)}) ∧
        (A.cells \ {p | liftSite z p ∈ PrivateWrapper.arena mesh T q y start (fun _ => height) level length left right spineY ∪
          I.biUnion (fun i => (producer i).cells)}).Nonempty := by
  classical
  obtain ⟨T, hRegular, hCovered, q, y, level, spineY, left, right, S, hLive,
      hLeftReg, hRightReg, hLeft, hRight, hSpan, hQ, hCellsReg, hRange, hAvoid, _⟩ :=
    exists_selectedHeterogeneousProducerOuterGeometry J ∅ R normal own X window mesh frameBound rodBound
      height N K gap margin length A B lower upper phase hBase hInset hAxis hWindowPositive hFrameBound
      hN hK hLength hMargin hMarginPeriod hGap hSourceNormal hWindowInside hRodWidth hColumnRoom
      hEscapeRoom hSpineRoom hFrameCarrier hFramePair hMovieRoom hEndRoom hLateral hBackboneRoom
      (Finset.empty_subset _) (by simp) (by simp) (by simp) (by simp)
  have hMarginPos : 0 < margin := mesh.pos.trans_le hMargin
  have hLeftPos : B.lower 0 < left := by
    have hm : (0 : ℤ) < margin := Int.natCast_pos.mpr hMarginPos
    dsimp only [PrivateWrapper.leftEdge] at hLeft
    omega
  have hWidth : left < right := by
    have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
    omega
  have hOwn : ∀ i r, r ∈ J → r = own i →
      (R r).upper 0 ≤ (X i).sourceCollarStart height ∨
        (X i).sourceCollarStart height + (height : ℤ) ≤ (R r).lower 0 := by
    intro i r _ he
    subst r
    exact ((X i).sourceCollar_normal_geometry height).1
  exact ⟨T, hRegular, hCovered, q, y, level, spineY, left, right, S, hLive,
    hLeftReg, hRightReg, hLeft, hRight, hSpan, hQ, hCellsReg, hRange, hAvoid,
    S.all_slices_with_literal_producers_outer_base_edges A hBase hInset left right hLeft hRight hQ
      hLeftPos hWidth mesh.pos hMarginPos hGap hLateral hBackboneRoom I producer hRegistered hOwn hProducerPair⟩

end ContinuousRectangleTilings
