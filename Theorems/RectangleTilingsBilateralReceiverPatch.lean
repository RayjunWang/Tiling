import Theorems.RectangleTilingsLateCapReceiverCells

/-! One actual receiver patch handles both movie faces of the same host cell. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

def bilateralReceiverMiddle (host inner : HalfOpenLatticeBox 3) (lowerDepth upperDepth : ℕ) : HalfOpenLatticeBox 3 :=
  inner.axisSlab 0 (host.lower 0 + (lowerDepth : ℤ)) (host.upper 0 - upperDepth)

def bilateralReceiverPrefix (host inner : HalfOpenLatticeBox 3) (reflected : Bool) (depth : ℕ) : HalfOpenLatticeBox 3 :=
  inner.axisSlab 0 (if reflected then host.upper 0 - (depth : ℤ) else host.lower 0)
    (if reflected then host.upper 0 else host.lower 0 + (depth : ℤ))

theorem exists_bilateralReceiverPatch (host inner : HalfOpenLatticeBox 3) (lowerDepth upperDepth : ℕ)
    (fat : ℤ) (hFat : 0 < fat) (hNest : inner.IsNestedIn host)
    (hNormal : inner.lower 0 = host.lower 0 ∧ inner.upper 0 = host.upper 0)
    (hInner : ∀ j, fat ≤ inner.upper j - inner.lower j)
    (hLower : ∀ j ≠ 0, fat ≤ inner.lower j - host.lower j)
    (hUpper : ∀ j ≠ 0, fat ≤ host.upper j - inner.upper j)
    (hMiddle : fat ≤ host.upper 0 - (upperDepth : ℤ) - (host.lower 0 + lowerDepth)) :
    let low := bilateralReceiverPrefix host inner false lowerDepth
    let high := bilateralReceiverPrefix host inner true upperDepth
    let middle := bilateralReceiverMiddle host inner lowerDepth upperDepth
    ∃ A : ExteriorFatChart fat (host.finsetCells \ (low.finsetCells ∪ high.finsetCells)),
      A.count ≤ 28 ∧ ∃ mark : Fin A.count, A.cell mark = middle := by
  classical
  intro low high middle
  have hPos (j) : inner.lower j < inner.upper j := by have hh := hInner j; omega
  have hGapLower (j) : inner.lower j - host.lower j = 0 ∨ fat ≤ inner.lower j - host.lower j := by
    by_cases hj : j = 0
    · subst j; exact Or.inl (by rw [hNormal.1]; omega)
    · exact Or.inr (hLower j hj)
  have hGapUpper (j) : host.upper j - inner.upper j = 0 ∨ fat ≤ host.upper j - inner.upper j := by
    by_cases hj : j = 0
    · subst j; exact Or.inl (by rw [hNormal.2]; omega)
    · exact Or.inr (hUpper j hj)
  have hNonspan : ProjectedRodExterior.NonspanningTwo host inner :=
    ⟨1, 2, by decide, Or.inl (by have hh := hLower 1 (by decide); omega),
      Or.inl (by have hh := hLower 2 (by decide); omega)⟩
  obtain ⟨annulus, hAnnulusCount, hAnnulusCells⟩ := exists_foreignAnnularChart_with_cells host inner fat hFat
    hNest hInner hGapLower hGapUpper hNonspan
  have hMiddleNest : middle.IsNestedIn inner := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [middle, bilateralReceiverMiddle, HalfOpenLatticeBox.axisSlab, Function.update_self]
      rw [hNormal.1, hNormal.2]
      exact ⟨by omega, by omega, by omega⟩
    · simpa only [middle, bilateralReceiverMiddle, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
        And.intro (le_refl (inner.lower j)) (And.intro (hPos j).le (le_refl (inner.upper j)))
  have hMiddleWidth (j) : fat ≤ middle.upper j - middle.lower j := by
    by_cases hj : j = 0
    · subst j
      exact hMiddle
    · simpa only [middle, bilateralReceiverMiddle, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hInner j
  let c : Fin 3 → Option Bool := Function.update (fun _ => none) 1 (some false)
  have hCValid : AnnularGridValid host inner c := by
    refine ⟨fun j => ?_, ⟨1, by simp [c]⟩⟩
    by_cases hj : j = 1
    · subst j
      change host.lower 1 < inner.lower 1
      have hh := hLower 1 (by decide)
      omega
    · simpa only [annularGridCell, c, Function.update_of_ne hj, annularGridInterval] using hPos j
  obtain ⟨v, hv⟩ := hAnnulusCells c hCValid
  have hAdjacent : FatRectangularFaceAdjacent fat (annulus.cell v) middle := by
    rw [hv]
    refine ⟨1, Or.inl ?_, ?_⟩
    · simp [annularGridCell, c, annularGridInterval, middle, bilateralReceiverMiddle, HalfOpenLatticeBox.axisSlab]
    · intro j hj
      fin_cases j
      · change fat ≤ min (inner.upper 0) (host.upper 0 - (upperDepth : ℤ)) -
          max (inner.lower 0) (host.lower 0 + (lowerDepth : ℤ))
        rw [hNormal.1, hNormal.2]
        rw [min_eq_right (by omega), max_eq_right (by omega)]
        exact hMiddle
      · exact (hj rfl).elim
      · change fat ≤ min (inner.upper 2) (inner.upper 2) - max (inner.lower 2) (inner.lower 2)
        simpa only [min_self, max_self] using hInner 2
  let pieces (_ : Unit) := middle.finsetCells
  let patch (_ : Unit) := ExteriorFatChart.singleBox fat middle hMiddleWidth
  have hOuter (_ : Unit) : Disjoint (host.finsetCells \ inner.finsetCells) (pieces ()) := by
    apply Finset.disjoint_left.mpr
    intro u hu hm
    exact (Finset.mem_sdiff.mp hu).2 (hMiddleNest.finsetCells_subset hm)
  have hPair : Pairwise fun i j : Unit => Disjoint (pieces i) (pieces j) := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have hAttach (i : Unit) : ∃ v w, FatRectangularFaceAdjacent fat (annulus.cell v) ((patch i).cell w) :=
    ⟨v, (patch i).root, hAdjacent⟩
  obtain ⟨A, hCount, _, hCells⟩ := annulus.attach_preserving pieces patch hOuter hPair hAttach
  have hLowSub : low.IsNestedIn inner := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [low, bilateralReceiverPrefix, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab,
        Function.update_self, hNormal.1, hNormal.2]
      exact ⟨le_rfl, by omega, by omega⟩
    · simp only [low, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      exact ⟨le_rfl, (hPos j).le, le_rfl⟩
  have hHighSub : high.IsNestedIn inner := by
    intro j
    by_cases hj : j = 0
    · subst j
      simp only [high, bilateralReceiverPrefix, if_true, HalfOpenLatticeBox.axisSlab,
        Function.update_self, hNormal.1, hNormal.2]
      exact ⟨by omega, by omega, le_rfl⟩
    · simp only [high, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      exact ⟨le_rfl, (hPos j).le, le_rfl⟩
  have hMiddleEq : inner.finsetCells \ (low.finsetCells ∪ high.finsetCells) = middle.finsetCells := by
    ext u
    have hInnerMem : u ∈ inner.finsetCells ↔ host.lower 0 ≤ u 0 ∧ u 0 < host.upper 0 ∧
        ∀ j ≠ 0, inner.lower j ≤ u j ∧ u j < inner.upper j := by
      have hh := inner.mem_axisSlab_finsetCells 0 (inner.lower 0) (inner.upper 0) u
      rw [HalfOpenLatticeBox.axisSlab_eq_self] at hh
      simpa only [hNormal.1, hNormal.2] using hh
    simp only [Finset.mem_sdiff, Finset.mem_union, low, high, middle, bilateralReceiverPrefix,
      bilateralReceiverMiddle, inner.mem_axisSlab_finsetCells, Bool.false_eq_true, if_false, if_true, hInnerMem]
    constructor
    · rintro ⟨⟨hl, hu, ht⟩, hn⟩
      refine ⟨?_, ?_, ht⟩
      · by_contra! hh
        exact hn (Or.inl ⟨hl, hh, ht⟩)
      · by_contra! hh
        exact hn (Or.inr ⟨hh, hu, ht⟩)
    · rintro ⟨hl, hu, ht⟩
      refine ⟨⟨by omega, by omega, ht⟩, ?_⟩
      rintro (⟨_, hh, _⟩ | ⟨hh, _, _⟩) <;> omega
  have hRegion : (host.finsetCells \ inner.finsetCells) ∪ Finset.univ.biUnion pieces =
      host.finsetCells \ (low.finsetCells ∪ high.finsetCells) := by
    have hPieces : Finset.univ.biUnion pieces = middle.finsetCells := by simp [pieces]
    rw [hPieces, ← hMiddleEq]
    ext u
    have hIH : u ∈ inner.finsetCells → u ∈ host.finsetCells := fun hu => hNest.finsetCells_subset hu
    have hHI : u ∈ low.finsetCells ∪ high.finsetCells → u ∈ inner.finsetCells := by
      intro hu
      exact (Finset.mem_union.mp hu).elim (fun hh => hLowSub.finsetCells_subset hh) (fun hh => hHighSub.finsetCells_subset hh)
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with ha | hm
      · obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hh, fun h => hn (hHI h)⟩
      · obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hm
        exact Finset.mem_sdiff.mpr ⟨hIH hi, hn⟩
    · intro hu
      obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hu
      by_cases hi : u ∈ inner.finsetCells
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh, hi⟩)
  have countCast {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U) :
      (h ▸ C).count = C.count := by cases h; rfl
  have preserve {U U' : Finset (Site 3)} (h : U = U') (C : ExteriorFatChart fat U)
      (j : Fin C.count) : (h ▸ C).cell (Fin.cast (countCast h C).symm j) = C.cell j := by cases h; rfl
  obtain ⟨mark, hMark⟩ := hCells () (patch ()).root
  refine ⟨hRegion ▸ A, ?_, ?_, ?_⟩
  · rw [countCast]
    have hSum : ∑ i : Unit, (patch i).count = 1 := by simp [patch, ExteriorFatChart.singleBox]
    rw [hSum] at hCount
    omega
  · exact Fin.cast (countCast hRegion A).symm mark
  · exact (preserve hRegion A mark).trans hMark

end ContinuousRectangleTilings
