import Theorems.RectangleTilingsLiteralProducerCellGuards
import Theorems.RectangleTilingsSelectedSpineCells
import Theorems.RectangleTilingsSelectedSpineForeignClearance
import Theorems.RectangleTilingsCompletedWholeNativeSpine

/-! Fill the chosen spine, then read the same finite catalogue for the
two phase cuts, the original fine lateral cuts, and continuing rods. -/

set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical

structure PositivePhaseSpine {ν : Type} [Fintype ν] (P : Finset (Box 3))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (period fine : ℕ) (phase : Site 3)
    (physical outside : Finset (Site 3)) (W : ν → HalfOpenLatticeBox 3) : Prop where
  normal : ∀ i, (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
    (W i).lower 0 ≡ lo [ZMOD (period : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (period : ℤ)]
  fineCuts : ∀ i j, j ≠ 0 →
    (W i).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
    (W i).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine
  physicalInWrapper : physical ⊆ phaseCapCells A 0 lo hi ∪ Finset.univ.biUnion (fun i => (W i).finsetCells)
  physicalInAmbient : physical ⊆ A.finsetCells
  positive : FiniteRegionTiling P (((phaseCapCells A 0 lo hi ∪
    Finset.univ.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside)
  slice : ∀ z, lo ≤ z → z < hi →
    let view := (tailLatticeBox A).cells \ {p | liftSite z p ∈ Finset.univ.biUnion (fun i => (W i).finsetCells)}
    RegionPathConnected LatticeUnitAdjacent view ∧ view.Nonempty

theorem TwoAxisCondition.positivePhaseSpine_of_selectedMixedCollector
    {P : Finset (Box 3)} {κ σ ι ν : Type} [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2) (lo hi phase0 : ℤ) (phase : Site 3)
    (hA : ∀ j, A.lower j ≤ A.upper j) (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0)
    (hPhase : hi ≡ lo [ZMOD (M : ℤ)]) (hPhase0 : phase0 ≡ lo [ZMOD (M : ℤ)])
    (mesh : ℕ+) (fine : ℕ) (hMesh : (M : ℕ) ∣ (mesh : ℕ)) (hFine : fine ∣ (mesh : ℕ))
    (hB : B.IsNestedIn (tailLatticeBox A))
    (hWalls : ∀ j : Fin 2, (fine : ℤ) ≤ B.lower j - A.lower j.succ ∧
      (fine : ℤ) ≤ A.upper j.succ - B.upper j)
    (hBPhase : ∀ j : Fin 2, B.lower j ≡ phase j.succ [ZMOD (fine : ℤ)] ∧
      B.upper j ≡ phase j.succ [ZMOD (fine : ℤ)])
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ ⊕ σ → ι)
    (T : κ ⊕ σ → HalfOpenLatticeBox 2) (q : κ ⊕ σ → Site 2) (y start : κ ⊕ σ → ℤ)
    (height : κ ⊕ σ → ℕ) (N K width gap margin length : ℕ) (level left right spineY : ℤ)
    (S : PrivateWrapper.SelectedPlacement J T R normal own start height B lo hi phase0
      N K mesh width mesh gap margin length q y level spineY)
    (hLeft : B.lower 0 ≤ left) (hRight : right ≤ B.upper 0) (hSpine : (mesh : ℤ) ≤ right - left)
    (hHeight : ∀ i, (mesh : ℕ) ≤ height i) (hLength : (mesh : ℕ) ≤ length) (hGap : (mesh : ℕ) ≤ gap)
    (hSource : ∀ i, lo ≤ start i ∧ start i + (height i : ℤ) ≤ hi)
    (hSourcePhase : ∀ i, start i ≡ phase0 [ZMOD (M : ℤ)] ∧
      start i + (height i : ℤ) ≡ phase0 [ZMOD (M : ℤ)])
    (hLive : ∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
      (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j -
        (primitive mesh (T i) (q i) (y i) v).lower j)
    (native : κ → HalfOpenLatticeBox 3) (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (nativeProducer : κ → LiteralProducer (tailLatticeBox A))
    (capProducer : σ → LiteralProducer (tailLatticeBox A))
    (I : Finset ν) (E : ν → HalfOpenLatticeBox 3) (helper : ν → Fin 3)
    (hE : ∀ i ∈ I, (E i).IsNestedIn A)
    (hEPeriod : ∀ i ∈ I, helper i ≠ 0 ∧ (M : ℤ) ∣ (E i).upper (helper i) - (E i).lower (helper i))
    (hEPair : (I : Set ν).PairwiseDisjoint fun i => (E i).finsetCells)
    (ordinary : Finset (Site 3)) (old nativeOutput : κ → Finset (Site 3))
    (corner capOutput : σ → Finset (Site 3)) :
    let spine := PrivateWrapper.cell mesh T q y start height level length left right spineY
    let arena := PrivateWrapper.arena mesh T q y start height level length left right spineY
    let producer := Sum.elim nativeProducer capProducer
    let family := Sum.elim (fun i => (native i).finsetCells)
      (fun i => Finset.univ.biUnion fun v => (relay i v).finsetCells)
    let others := I.biUnion (fun r => (E r).finsetCells)
    let output := Sum.elim nativeOutput capOutput
    let physical := Finset.univ.biUnion old
    let W := wholeNativeSpineCell spine native relay lo hi
    (∀ v, HasRegularEndpoints B mesh (tailLatticeBox (spine v))) →
    (∀ u ∈ arena, lo ≤ u 0 ∧ u 0 < hi) →
    Disjoint arena (J.biUnion fun r => (R r).finsetCells) →
    others ⊆ J.biUnion (fun r => (R r).finsetCells) →
    (∀ i r, r ∈ I → Disjoint (producer i).cells (E r).finsetCells) →
    (∀ i, (producer i).cells = family i) →
    (∀ i Q, Q ∈ (producer i).registry → ∃ r ∈ J, R r = Q) →
    (∀ i j, i ≠ j → ∀ Q ∈ (producer i).registry, ∀ U ∈ (producer j).registry, Q.SeparatedBy U 1) →
    (∀ z, RegionPathConnected LatticeUnitAdjacent
      ((tailLatticeBox A).cells \ {p | liftSite z p ∈ arena ∪ Finset.univ.biUnion (fun i => (producer i).cells)}) ∧
      ((tailLatticeBox A).cells \ {p | liftSite z p ∈ arena ∪ Finset.univ.biUnion (fun i => (producer i).cells)}).Nonempty) →
    (∀ i, (native i).IsNestedIn A ∧
      max lo ((native i).lower 0) ≤ min hi ((native i).upper 0) ∧
      max lo ((native i).lower 0) ≡ lo [ZMOD (M : ℤ)] ∧ min hi ((native i).upper 0) ≡ lo [ZMOD (M : ℤ)]) →
    (∀ i v, (relay i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (relay i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (relay i v).upper 0 ≡ lo [ZMOD (M : ℤ)]) →
    (∀ i j, j ≠ 0 →
      (native i).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (native i).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine) →
    (∀ i v j, j ≠ 0 →
      (relay i v).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (relay i v).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine) →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = phaseCapCells A 0 lo hi \
      (others ∪ Finset.univ.biUnion (fun i => (native i).finsetCells)) →
    Disjoint ordinary (Finset.univ.biUnion corner) → FiniteRegionTiling P ordinary →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ (native i).finsetCells) →
    (∀ i, FiniteRegionTiling P (((native i).finsetCells \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ Finset.univ.biUnion (fun v => (relay i v).finsetCells)) ∪ capOutput i)) →
    (∀ i, output i ⊆ arena) → (Pairwise fun i j => Disjoint (output i) (output j)) →
    (finiteRegionCharge P (arena \ Finset.univ.biUnion output) = 0 →
      FiniteRegionTiling P (arena \ Finset.univ.biUnion output)) →
    PositivePhaseSpine P A lo hi M fine phase physical others W := by
  intro spine arena producer family others output physical W hGrid hRange hApart hOthers hSep hCells hRegistry hPair
    hPath hNative hRelay hNativeGrid hRelayGrid hZero hCover hOrdDis hOrd hCornerPair hOld hLocal hCap hOut hOutPair hFill
  have hF : Finset.univ.biUnion (fun i => (producer i).cells) =
      (Finset.univ.biUnion fun i => (native i).finsetCells) ∪
        Finset.univ.biUnion (fun i => Finset.univ.biUnion fun v => (relay i v).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, hCells]
    constructor
    · rintro ⟨i | i, h⟩
      · exact Or.inl ⟨i, h⟩
      · obtain ⟨v, hv⟩ := Finset.mem_biUnion.mp h |>.imp (fun v hv => hv.2)
        exact Or.inr ⟨i, v, hv⟩
    · rintro (⟨i, h⟩ | ⟨i, v, h⟩)
      · exact ⟨.inl i, h⟩
      · exact ⟨.inr i, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, h⟩⟩
  have hFA : Disjoint arena (Finset.univ.biUnion fun i => (producer i).cells) := by
    apply hApart.mono_right
    intro u hu
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨Q, hQ, hu⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hu)
    obtain ⟨r, hr, he⟩ := hRegistry i Q hQ
    exact Finset.mem_biUnion.mpr ⟨r, hr, he.symm ▸ hu⟩
  have hFO : Disjoint (Finset.univ.biUnion fun i => (producer i).cells) others := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hSep i r hr) hu hv
  have hFP : Pairwise fun i j => Disjoint (family i) (family j) := by
    intro i j hij
    rw [← hCells i, ← hCells j]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨Q, hQ, hu⟩ := Finset.mem_biUnion.mp ((producer i).cells_subset_registry hu)
    obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp ((producer j).cells_subset_registry hv)
    exact Finset.disjoint_left.mp ((hPair i j hij Q hQ U hU).disjoint_finsetCells (by decide)) hu hv
  rw [hF] at hFA hFO hPath
  have hClear := Finset.disjoint_union_left.mpr ⟨hApart.mono_right hOthers, hFO⟩
  have hCore := S.selectedSpineCells_normal_phases A M hMesh hPhase0 left right hLeft hRight hB hSpine
    hHeight hLength hGap hSource hSourcePhase hLive hRange
  obtain ⟨hNormal, hPhys, hPhysA, hPositive, hSlice⟩ :=
    hP.complete_wholeNativeSpine_three M hM A lo hi hA hLo hSpan hHi hPhase spine native relay
      hCore hNative hRelay I E helper hE hEPeriod hEPair ordinary old nativeOutput corner capOutput
      hFA hClear hZero hCover hOrdDis hOrd hFP hCornerPair hOld hLocal hCap hOut hOutPair hFill hPath
  exact ⟨hNormal, wholeNativeSpineCatalogue_fineGrid A B lo hi phase spine native relay mesh fine
    (fun j => (hB j).2.1) hWalls hBPhase hFine hGrid hNativeGrid hRelayGrid,
    hPhys, hPhysA, hPositive, hSlice⟩

end ContinuousRectangleTilings

