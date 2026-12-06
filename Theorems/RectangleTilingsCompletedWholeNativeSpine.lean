import Theorems.RectangleTilingsWholeNativeSpineFineGrid
import Theorems.RectangleTilingsWholeNativePhaseCapSpine
import Theorems.RectangleTilingsPhaseCapContinuingCharge
import Theorems.RectangleTilingsLiteralProducerCatalogue

/-! Read the filled literal spine as the projected wrapper and as its
exact all-slice exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical
open TerminalEscapes

theorem TwoAxisCondition.complete_wholeNativeSpine_three {P : Finset (Box 3)}
    {ζ κ σ ι : Type} [Fintype ζ] [Fintype κ] [Fintype σ]
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (hA : ∀ j, A.lower j ≤ A.upper j)
    (hLo : A.lower 0 ≤ lo) (hSpan : lo ≤ hi) (hHi : hi ≤ A.upper 0) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (spine : ζ → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (relay : σ → Fin 4 → HalfOpenLatticeBox 3)
    (hCore : ∀ i, (spine i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (spine i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (spine i).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (hNative : ∀ i, (native i).IsNestedIn A ∧
      max lo ((native i).lower 0) ≤ min hi ((native i).upper 0) ∧
      max lo ((native i).lower 0) ≡ lo [ZMOD (M : ℤ)] ∧ min hi ((native i).upper 0) ≡ lo [ZMOD (M : ℤ)])
    (hRelay : ∀ i v, (relay i v).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (relay i v).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (relay i v).upper 0 ≡ lo [ZMOD (M : ℤ)])
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (helper : ι → Fin 3)
    (hE : ∀ i ∈ I, (E i).IsNestedIn A)
    (hEPeriod : ∀ i ∈ I, helper i ≠ 0 ∧ (M : ℤ) ∣ (E i).upper (helper i) - (E i).lower (helper i))
    (hEPair : (I : Set ι).PairwiseDisjoint fun i => (E i).finsetCells)
    (ordinary : Finset (Site 3)) (old nativeOutput : κ → Finset (Site 3))
    (corner capOutput : σ → Finset (Site 3)) :
    let W := wholeNativeSpineCell spine native relay lo hi
    let arena := Finset.univ.biUnion (fun i => (spine i).finsetCells)
    let nativeCells := fun i => (native i).finsetCells
    let natives := Finset.univ.biUnion nativeCells
    let relayCells := fun i => Finset.univ.biUnion (fun v => (relay i v).finsetCells)
    let tails := Finset.univ.biUnion relayCells
    let middle := Finset.univ.biUnion (fun i => (W i).finsetCells)
    let outside := I.biUnion (fun i => (E i).finsetCells)
    let caps := phaseCapCells A 0 lo hi
    let wrapper := caps ∪ middle
    let physical := Finset.univ.biUnion old
    let output := Sum.elim nativeOutput capOutput
    let view (z : ℤ) (U : Finset (Site 3)) := (tailLatticeBox A).cells \ {p | liftSite z p ∈ U}
    Disjoint arena (natives ∪ tails) → Disjoint (arena ∪ (natives ∪ tails)) outside →
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    ordinary ∪ Finset.univ.biUnion corner = caps \ (outside ∪ natives) →
    Disjoint ordinary (Finset.univ.biUnion corner) →
    FiniteRegionTiling P ordinary →
    (Pairwise fun i j : κ ⊕ σ => Disjoint (Sum.elim nativeCells relayCells i) (Sum.elim nativeCells relayCells j)) →
    (Pairwise fun i j => Disjoint (corner i) (corner j)) →
    (∀ i, old i ⊆ nativeCells i) →
    (∀ i, FiniteRegionTiling P ((nativeCells i \ old i) ∪ nativeOutput i)) →
    (∀ i, FiniteRegionTiling P ((corner i ∪ relayCells i) ∪ capOutput i)) →
    (∀ i, output i ⊆ arena) → (Pairwise fun i j => Disjoint (output i) (output j)) →
    (finiteRegionCharge P (arena \ Finset.univ.biUnion output) = 0 →
      FiniteRegionTiling P (arena \ Finset.univ.biUnion output)) →
    (∀ z, RegionPathConnected LatticeUnitAdjacent (view z (arena ∪ (natives ∪ tails))) ∧
      (view z (arena ∪ (natives ∪ tails))).Nonempty) →
    (∀ i, (W i).IsNestedIn (A.axisSlab 0 lo hi) ∧
      (W i).lower 0 ≡ lo [ZMOD (M : ℤ)] ∧ (W i).upper 0 ≡ lo [ZMOD (M : ℤ)]) ∧
    physical ⊆ wrapper ∧ physical ⊆ A.finsetCells ∧
    FiniteRegionTiling P ((wrapper \ physical) \ outside) ∧
    ∀ z, lo ≤ z → z < hi → RegionPathConnected LatticeUnitAdjacent (view z middle) ∧ (view z middle).Nonempty := by
  intro W arena nativeCells natives relayCells tails middle outside caps wrapper physical output view
    hApart hAvoid hZero hCover hOrdDis hOrd hPair hCornerPair hOld hLocal hCap hOut hOutPair hFill hPath
  obtain ⟨hW, hMid, hWrap⟩ := wholeNativeSpineCatalogue_readback A lo hi hLo hSpan hHi
    spine native relay M hCore hNative hRelay
  change middle = arena ∪ (natives.filter (fun z => lo ≤ z 0 ∧ z 0 < hi) ∪ tails) at hMid
  change wrapper = caps ∪ (arena ∪ (natives ∪ tails)) at hWrap
  have hArena : arena ⊆ middle := by
    rw [hMid]
    exact Finset.subset_union_left
  have hTails : tails ⊆ middle := by
    rw [hMid]
    exact Finset.subset_union_right.trans Finset.subset_union_right
  have hMiddle : middle ⊆ arena ∪ (natives ∪ tails) := by
    rw [hMid]
    exact Finset.union_subset_union Finset.Subset.rfl
      (Finset.union_subset_union (Finset.filter_subset _ _) Finset.Subset.rfl)
  have hForeign := hP.phaseCaps_inter_continuing_charge_zero M hM A 0 lo hi hSpan I E helper hE hEPeriod
    hEPair middle (hAvoid.mono_left hMiddle)
  have hPhysNative : physical ⊆ natives := by
    intro u hu
    obtain ⟨i, _, ho⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hOld i ho⟩
  have hPhys : physical ⊆ wrapper := by
    rw [hWrap]
    exact hPhysNative.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hPhysA : physical ⊆ A.finsetCells := by
    intro u hu
    obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp (hPhysNative hu)
    exact (hNative i).1.finsetCells_subset he
  have hPositive := hP.close_wholeNativePhaseCapSpine_three M hM A lo hi hA hLo hSpan hHi hPhase
    Finset.univ W (fun i _ => (hW i).1) (fun i _ => (hW i).2) arena outside ordinary
    nativeCells old nativeOutput corner relayCells capOutput hWrap hArena hTails hApart hAvoid hZero hForeign
    hCover hOrdDis hOrd hPair hCornerPair hOld hLocal hCap hOut hOutPair hFill
  refine ⟨hW, hPhys, hPhysA, hPositive, ?_⟩
  intro z hlo hhi
  have he : view z middle = view z (arena ∪ (natives ∪ tails)) := by
    rw [hMid]
    ext p
    have hL : liftSite z p 0 = z := rfl
    change (p ∈ (tailLatticeBox A).cells ∧ liftSite z p ∉ arena ∪ (natives.filter _ ∪ tails)) ↔
      (p ∈ (tailLatticeBox A).cells ∧ liftSite z p ∉ arena ∪ (natives ∪ tails))
    simp only [Finset.mem_union, Finset.mem_filter, hL, hlo, hhi, and_self, and_true]
  exact he.symm ▸ hPath z

end ContinuousRectangleTilings

