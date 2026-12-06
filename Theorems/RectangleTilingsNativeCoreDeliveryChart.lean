import Theorems.RectangleTilingsNativeCoreDelivery
import Theorems.RectangleTilingsNativeTrackCuts
import Theorems.RectangleTilingsProjectedMarkedOutlet

/-! Exact local chart with delivered cores and a wide marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeDeliveryChartBoxes {I : Type} {T minSpan extra : ℕ} (mode : OpenCornerExteriorMode)
    (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3) :
    ((Fin 3 ⊕ (I × Fin 4)) ⊕ I) → HalfOpenLatticeBox 3 :=
  Sum.elim (nativeBentChartBoxes mode F f L s axis E far) (fun t => nativeDeliveryColumn A T (far t) (s 2))

theorem nativeDeliveryChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode)
    (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3) :
    (cohortCommonExterior A Finset.univ (nativeDeliveryChartBoxes mode F A f L s axis E far) : Set (Site 3)) =
      A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t)) ∨
          x ∈ (nativeDeliveryColumn A T (far t) (s 2)).cells}) := by
  classical
  let B := nativeBentChartBoxes mode F f L s axis E far
  let core (t : I) := nativeDeliveryColumn A T (far t) (s 2)
  have hSplit : (cohortCommonExterior A Finset.univ (Sum.elim B core) : Set (Site 3)) =
      (cohortCommonExterior A Finset.univ B : Set (Site 3)) \ {x | ∃ t, x ∈ (core t).cells} := by
    ext x
    simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
      true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, fun ⟨t, ht⟩ => h ⟨Sum.inl t, ht⟩⟩, fun ⟨t, ht⟩ => h ⟨Sum.inr t, ht⟩⟩
    · rintro ⟨⟨hx, h₁⟩, h₂⟩
      refine ⟨hx, ?_⟩
      rintro ⟨t, ht⟩
      cases t with
      | inl t => exact h₁ ⟨t, ht⟩
      | inr t => exact h₂ ⟨t, ht⟩
  change (cohortCommonExterior A Finset.univ (Sum.elim B core) : Set (Site 3)) = _
  rw [hSplit, nativeBentChart_remove_exact]
  ext x
  simp only [core, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe]
  aesop

/-- Additional core delivery cuts use inset mesh levels or preserve a
literal enclosure plane. They need no new separation from native cuts. -/
theorem nativeDeliveryChartLevels_gap {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hAxis : ∀ t, axis t ≠ 2)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let A := openCornerBox (openCornerAnchor F s) s lo hi
    let boxes := nativeDeliveryChartBoxes mode F A f L s axis (fun t => (X t).native) (fun t => (X t).far)
    let levels := bentTrackChartLevels A boxes
    ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x := by
  intro A boxes levels
  apply bentTrackChartLevels_extended_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    (fun t => nativeDeliveryColumn A T (X t).far (s 2)) lo hi fat hT hg hPad hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
  intro t j p hp
  by_cases hj : j = 2
  · subst j
    cases hs : s 2
    · simp only [hs, nativeDeliveryColumn, nativeDeliveryEnd, Bool.false_eq_true, if_false,
        HalfOpenLatticeBox.axisSlab, Function.update_self] at hp
      rcases hp with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨t, hAxis t, Or.inr h⟩))
      · exact Or.inr (Or.inl h)
    · simp only [hs, nativeDeliveryColumn, nativeDeliveryEnd, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_self] at hp
      rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨t, hAxis t, Or.inl h⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨t, hAxis t, ?_⟩))
    simpa only [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, if_neg hj] using hp

def reflectedFarCorner (A : HalfOpenLatticeBox 3) (s : Fin 3 → Bool) : Site 3 :=
  fun j => if s j then A.lower j else A.upper j - 1

/-- Build the constrained local chart and retain the actual corner
cell used for a late-spaced outgoing packet. Its three side lengths
are the literal distances to the nearest endpoint levels. -/
theorem exists_wideMarkedExteriorGrid_with_cells {I : Type} [Fintype I]
    (A : HalfOpenLatticeBox 3) (box : I → HalfOpenLatticeBox 3) (s : Fin 3 → Bool)
    (fat : ℕ) (room : Fin 3 → ℕ) (hFat : 0 < fat) (K : ℕ) (hCount : Fintype.card I ≤ K) :
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (box t).lower 0 else (box t).upper 0 < A.upper 0) →
    (∀ j, A.lower j < A.upper j) →
    RegionPathConnected WireGridAdjacent (U : Set (Site 3)) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ ((2 + 2 * K) * (2 + 2 * K)) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  classical
  intro levels U hGap hRoom hBefore hAPos hConn
  have hN (j : Fin 3) : (levels j).card ≤ 2 + 2 * K := by
    have h := bentTrackChartLevels_card A box j
    change (levels j).card ≤ _ at h
    omega
  have hLevels (j : Fin 3) : A.lower j ∈ levels j ∧ A.upper j ∈ levels j := by
    simp [levels, bentTrackChartLevels]
  have hObs (t : I) (_ : t ∈ Finset.univ) (j : Fin 3) :
      (box t).lower j ∈ levels j ∧ (box t).upper j ∈ levels j := by
    have hl : (box t).lower j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have hu : (box t).upper j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)⟩
  let x := reflectedFarCorner A s
  have hx : x ∈ U := by
    refine Finset.mem_sdiff.mpr ⟨(A.mem_finsetCells_iff x).mpr ?_, ?_⟩
    · intro j
      have hj := hAPos j
      cases hs : s j <;> simp [x, reflectedFarCorner, hs] <;> omega
    · intro hOut
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hOut
      have ht₀ := ((box t).mem_finsetCells_iff x).mp ht 0
      have hB := hBefore t
      cases hs : s 0 <;> simp [x, reflectedFarCorner, hs] at ht₀ hB <;> omega
  obtain ⟨n, cell, root, hBound, hCover, hDisj, hWidths, hGrid, hPaths⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels A Finset.univ box (2 + 2 * K) fat
      hN hLevels hObs hGap hConn ⟨x, hx⟩
  let C : ExteriorFatChart fat U := ⟨n, cell, root, hCover, hDisj, hWidths, hPaths⟩
  have hx' : x ∈ (Finset.univ.biUnion fun v => (cell v).finsetCells) := hCover.symm ▸ hx
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx'
  have hPos (j : Fin 3) : (cell v).lower j < (cell v).upper j := by
    have hw := hWidths v j
    have hf := Int.natCast_pos.mpr hFat
    omega
  have hBounds := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
    ((C.cell_subset v).trans (show U ⊆ A.finsetCells from Finset.sdiff_subset))
  have hEdge (j : Fin 3) : if s j then (cell v).lower j = A.lower j else (cell v).upper j = A.upper j := by
    have h := ((cell v).mem_finsetCells_iff x).mp hv j
    obtain ⟨hl, hu⟩ := hBounds j
    cases hs : s j <;> simp [x, reflectedFarCorner, hs] at h ⊢ <;> omega
  refine ⟨C, hBound, hGrid, v, fun j => ⟨(hBounds j).1, (hPos j).le, (hBounds j).2⟩, hEdge, ?_⟩
  intro j
  have he := hEdge j
  have hg := hGrid v j
  have hp := hPos j
  cases hs : s j
  · simp only [hs, Bool.false_eq_true, if_false] at he
    have h := hRoom j ((cell v).lower j) hg.1
    simp only [hs, Bool.false_eq_true, if_false] at h
    change (room j : ℤ) ≤ (cell v).upper j - (cell v).lower j
    exact he.symm ▸ h (he ▸ hp)
  · simp only [hs, if_true] at he
    have h := hRoom j ((cell v).upper j) hg.2.1
    simp only [hs, if_true] at h
    change (room j : ℤ) ≤ (cell v).upper j - (cell v).lower j
    exact he.symm ▸ h (he ▸ hp)

theorem exists_wideMarkedExteriorGrid {I : Type} [Fintype I]
    (A : HalfOpenLatticeBox 3) (box : I → HalfOpenLatticeBox 3) (s : Fin 3 → Bool)
    (fat : ℕ) (room : Fin 3 → ℕ) (hFat : 0 < fat) (K : ℕ) (hCount : Fintype.card I ≤ K) :
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (box t).lower 0 else (box t).upper 0 < A.upper 0) →
    (∀ j, A.lower j < A.upper j) →
    RegionPathConnected WireGridAdjacent (U : Set (Site 3)) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ ((2 + 2 * K) * (2 + 2 * K)) ^ 3 ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro levels U hGaps hRoom hBefore hPos hConn
  obtain ⟨C, hCount, _, hMark⟩ := exists_wideMarkedExteriorGrid_with_cells A box s fat room hFat K hCount
    hGaps hRoom hBefore hPos hConn
  exact ⟨C, hCount, hMark⟩

theorem exists_nativeDelivery_fatChart {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (fat : ℕ) (room : Fin 3 → ℕ) (hFat : 0 < fat) (hCount : Fintype.card I ≤ 2) :
    let box := nativeDeliveryChartBoxes mode F A f L s axis E far
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, let j : Fin 3 := 0
      if s j then A.lower j < (box t).lower j else (box t).upper j < A.upper j) →
    (∀ j, A.lower j < A.upper j) →
    RegionPathConnected WireGridAdjacent
      (A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t)) ∨
          x ∈ (nativeDeliveryColumn A T (far t) (s 2)).cells})) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ (28 * 28) ^ 3 ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro box levels U hGap hRoom hBefore hAPos hConn
  have hCount' : Fintype.card ((Fin 3 ⊕ (I × Fin 4)) ⊕ I) ≤ 13 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  exact exists_wideMarkedExteriorGrid A box s fat room hFat 13 hCount'
    hGap hRoom hBefore hAPos (by
      change RegionPathConnected WireGridAdjacent (U : Set (Site 3))
      rw [show (U : Set (Site 3)) = _ from nativeDeliveryChart_remove_exact mode F A f L s axis E far]
      exact hConn)

end ContinuousRectangleTilings
