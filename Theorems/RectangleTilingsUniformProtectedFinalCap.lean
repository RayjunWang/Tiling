import Theorems.RectangleTilingsProtectedFinalArrayCapStage
import Theorems.RectangleTilingsOuterCapGridEndpointArrays

/-! Guarded final caps with the machine's actual prescribed endpoint slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem UniformProtectedCollaredCapAtScale.finalInEndpointCell
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {guard : ℤ}
    {pad C minimum capHeight scale : ℕ}
    (build : UniformProtectedCollaredCapAtScale P M movie guard pad C minimum capHeight scale)
    (hScale : 0 < scale) (space countBound oldBound arrayGap : ℕ) :
    ∃ clearance room slotWidth arrayBound portBound : ℕ,
    ∀ {ι : Type} (B machine cell : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3)
      (gridWidth : ℕ),
    cell.IsNestedIn B → (∀ j, (slotWidth : ℤ) ≤ cell.upper j - cell.lower j) →
    I.card ≤ countBound → (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ I, (F p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (F p).upper j - (F p).lower j ∧
      (F p).upper j - (F p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j,
      ((F p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (F p).lower j - B.lower j) ∧
      ((F p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (F p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (F p).SeparatedBy (F q) (clearance : ℤ)) →
    let physical := I.biUnion fun p => (F p).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (start : ℤ) (height : ℕ), capHeight ≤ height →
    cell.IsNestedIn (arrayGridStrip machine 0 gridWidth (height % (M : ℕ) + 1)) →
    cell.IsNestedIn (arrayGridStrip machine 1 gridWidth 0) →
    ∃ A : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ ports : LiteralMoviePorts M movie start (C + (M : ℕ)) portBound false channels,
      A.carriers.card ≤ arrayBound ∧ (∀ p ∈ A.carriers, A.height p = height) ∧
      A.OutputRoomSlots M machine gridWidth arrayGap ∧
      (A.carriers : Set (ArrayCarrier P)).Pairwise (fun p q =>
        (arrayFootprint movie (A.atom p) scale).SeparatedBy
          (arrayFootprint movie (A.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
      Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
      (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
      (∀ p j, movie.succAbove j = ports.normal p →
        ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
        ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
      PositiveArrayStage B.finsetCells A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height := by
  classical
  obtain ⟨clearance, room, slotWidth, arrayBound, portBound, cap⟩ := build space countBound oldBound arrayGap
  refine ⟨clearance, room, slotWidth, arrayBound, portBound, ?_⟩
  intro ι B machine cell I F gridWidth hCell hSlot hCount hRoom hNested hWidths hBoundary hSep physical hCharge
    start height hHeight hRow hCol
  obtain ⟨n, hn, a, U, S, hType, hApart, hCellMargin, hBaseMargin, _, hMin, hSepS, hClear, hPad, hDis, hSub, hTile⟩ :=
    cap B cell I F hCell hSlot hCount hRoom hNested hWidths hBoundary hSep hCharge start height hHeight
  have hPhysical : physical ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr (fun p hp => (hNested p hp).finsetCells_subset)
  have hApart' : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun p => (arrayFootprint movie (a p) scale).finsetCells) :=
    fun _ _ _ _ h => (hApart h).disjoint_finsetCells (Int.natCast_nonneg _)
  have hBase (p : Fin n) (_ : p ∈ (Finset.univ : Finset (Fin n))) :
      (arrayFootprint movie (a p) scale).finsetCells ⊆ B.finsetCells := by
    apply HalfOpenLatticeBox.IsNestedIn.finsetCells_subset
    intro j
    obtain ⟨hl, hu⟩ := hBaseMargin p j
    change B.lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j at hl
    change (arrayFootprint movie (a p) scale).upper j + (arrayGap : ℤ) ≤ B.upper j at hu
    change B.lower j ≤ (arrayFootprint movie (a p) scale).lower j ∧
      (arrayFootprint movie (a p) scale).lower j ≤ (arrayFootprint movie (a p) scale).upper j ∧
      (arrayFootprint movie (a p) scale).upper j ≤ B.upper j
    exact ⟨by omega, arrayFootprint_ordered movie (a p) scale j, by omega⟩
  have hRead : arrayInputPrefix Finset.univ movie scale start a =
      extrudedRegion movie start height (Finset.univ.biUnion fun p => (arrayFootprint movie (a p) scale).finsetCells) := by
    rw [arrayInputPrefix, extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    rw [hType p]
  obtain ⟨A, T, _, hFrom, hCard, ⟨e, hT⟩, hStage⟩ := exists_protectedFinalArrayCapStage
    Finset.univ a B.finsetCells physical start height (C + (M : ℕ)) portBound U S hScale hPhysical
    (fun p _ => hType p) hApart' hBase (by rwa [hRead]) (by rwa [hRead]) (by rwa [hRead])
  have heightA (p : ArrayCarrier P) (hp : p ∈ A.carriers) : A.height p = height := by
    obtain ⟨r, _, hr⟩ := hFrom p hp
    exact (congrArg Atom.height hr).trans (hType r)
  refine ⟨A, _, T, ?_, heightA, ?_, ?_, ?_, ?_, ?_, ?_, hStage⟩
  · simpa only [hCard, Finset.card_univ, Fintype.card_fin] using hn
  · apply A.outputRoomSlots_of_room M machine cell gridWidth arrayGap (height % (M : ℕ))
      (fun p hp => congrArg (fun h => h % (M : ℕ)) (heightA p hp)) hRow hCol
    intro p hp
    obtain ⟨r, _, hr⟩ := hFrom p hp
    rw [hr]
    exact hCellMargin r
  · intro p hp q hq hne
    obtain ⟨r, _, hr⟩ := hFrom p hp
    obtain ⟨s, _, hs⟩ := hFrom q hq
    rw [hr, hs]
    apply hApart
    intro he
    subst s
    have heq := congrArg (fun atom : Atom P => (atom.tile, atom.anchor)) (hr.trans hs.symm)
    exact hne (by simpa [ArrayBoundary.atom] using heq)
  · intro p j hj
    obtain ⟨_, hn, hw⟩ := hT p
    rw [hw j]
    exact hMin (e p) j (by simpa only [hn] using hj)
  · intro p q hne
    rw [(hT p).1, (hT q).1]
    exact hSepS (fun he => hne (e.injective he))
  · intro p q hq
    rw [(hT p).1]
    exact hClear (e p) q hq
  · intro p j hj
    obtain ⟨hFoot, hn, _⟩ := hT p
    rw [hFoot]
    exact hPad (e p) j (hj.trans hn)

end ContinuousRectangleTilings
