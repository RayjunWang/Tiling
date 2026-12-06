import Theorems.RectangleTilingsNativeCoreDeliveryChart
import Theorems.RectangleTilingsNativeLandingRooms

/-! Exact exterior chart of widened native handoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeLandingChartBoxes {I : Type} {T minSpan extra : ℕ} (mode : OpenCornerExteriorMode)
    (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3) (wing : ℕ) (cut : ℤ) :
    ((Fin 3 ⊕ (I × Fin 4)) ⊕ (I × Bool)) → HalfOpenLatticeBox 3 :=
  Sum.elim (nativeBentChartBoxes mode F f L s axis E far) (fun p =>
    if p.2 then nativeLandingRoom A T wing (far p.1) (s 2) cut
    else nativeDeliveryColumn (nativeBeforeLanding A (s 2) cut) T (far p.1) (s 2))

theorem nativeLandingChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) :
    let before := nativeBeforeLanding A (s 2) cut
    let old := (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3))
    (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes mode F A f L s axis E far wing cut) : Set (Site 3)) =
      old \ {x | ∃ t, x ∈ (nativeLandingRoom A T wing (far t) (s 2) cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (far t) (s 2)).cells} := by
  classical
  intro before old
  ext x
  simp only [old, cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨hx, fun ⟨t, ht⟩ => h ⟨Sum.inl t, ht⟩⟩, ?_⟩
    rintro ⟨t, ht | ht⟩
    · exact h ⟨Sum.inr (t, true), ht⟩
    · exact h ⟨Sum.inr (t, false), ht⟩
  · rintro ⟨⟨hx, h₁⟩, h₂⟩
    refine ⟨hx, ?_⟩
    rintro ⟨t, ht⟩
    cases t with
    | inl t => exact h₁ ⟨t, ht⟩
    | inr t =>
      rcases t with ⟨t, b⟩
      cases b
      · exact h₂ ⟨t, Or.inr ht⟩
      · exact h₂ ⟨t, Or.inl ht⟩

/-- Build all cells of the widened native chart from the literal
endpoint grid. Its bound is independent of all delivery lengths and
landing widths. The marked cell is on the actual outbound face. -/
theorem exists_nativeLanding_fatChart_with_cells {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) (fat : ℕ) (room : Fin 3 → ℕ)
    (hFat : 0 < fat) (hCount : Fintype.card I ≤ 2) :
    let box := nativeLandingChartBoxes mode F A f L s axis E far wing cut
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    let before := nativeBeforeLanding A (s 2) cut
    let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (box t).lower 0 else (box t).upper 0 < A.upper 0) →
    (∀ j, A.lower j < A.upper j) → 0 < T →
    RegionPathConnected WireGridAdjacent (A.cells \ N) →
    (∀ x ∈ N, if s 2 then cut + 1 ≤ x 2 else x 2 + 1 < cut) →
    A.lower 2 < cut → cut < A.upper 2 →
    (∀ t j, j ≠ (2 : Fin 3) → A.lower j < (nativeLandingRoom A T wing (far t) (s 2) cut).lower j ∧
      (nativeLandingRoom A T wing (far t) (s 2) cut).upper j < A.upper j) →
    (Pairwise fun t u => (nativeLandingRoom A T wing (far t) (s 2) cut).SeparatedBy
      (nativeLandingRoom A T wing (far u) (s 2) cut) 1) →
    (∀ t, (placedGridRoom T (far t)).IsNestedIn before) →
    (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (far t) (s 2)).2 - (nativeDeliveryEnd before T (far t) (s 2)).1) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (far t) (s 2)).cells N) →
    (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), far t j ≠ far u j) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ (32 * 32) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro box levels U before N hGap hWide hBefore hPos hT hConn hBand hCutL hCutU
    hSide hPair hRoom hDepth hSafe hPrivate
  have hCard : Fintype.card ((Fin 3 ⊕ (I × Fin 4)) ⊕ (I × Bool)) ≤ 15 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool]
    omega
  have hOwn (t : I) : (placedGridRoom T (far t)).cells ⊆ N := by
    intro x hx
    refine Or.inr ⟨t, ?_⟩
    exact Finset.mem_union_right _ (((placedGridRoom T (far t)).mem_finsetCells_iff x).mpr hx)
  have hConnected : RegionPathConnected WireGridAdjacent (U : Set (Site 3)) := by
    have h := nativeLandingRooms_exterior_connected (Finset.univ : Finset I) A T wing (s 2)
      cut far N hT hConn hBand ⟨hCutL, hCutU⟩ (fun j => (hPos j).le)
      (fun t _ j hj => hSide t j hj) (fun _ _ _ _ h => hPair h)
      (fun t _ => hRoom t) (fun t _ => hDepth t) (fun t _ => hOwn t)
      (fun t _ => hSafe t) (fun _ _ _ _ h => hPrivate h)
    have hSet : (U : Set (Site 3)) =
        ((A.cells \ N) \ {x | ∃ t, x ∈ (nativeLandingRoom A T wing (far t) (s 2) cut).cells ∨
          x ∈ (nativeDeliveryColumn before T (far t) (s 2)).cells}) := by
      exact (nativeLandingChart_remove_exact mode F A f L s axis E far wing cut).trans
        (congrArg (fun S : Set (Site 3) => S \ _) (nativeBentChart_remove_exact mode F f L s axis E far A))
    rw [hSet]
    simpa only [Finset.mem_univ, true_and] using h
  exact exists_wideMarkedExteriorGrid_with_cells A box s fat room hFat 15 hCard hGap hWide hBefore hPos hConnected

theorem exists_nativeLanding_fatChart {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F A : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool)
    (axis : I → Fin 3) (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut : ℤ) (fat : ℕ) (room : Fin 3 → ℕ)
    (hFat : 0 < fat) (hCount : Fintype.card I ≤ 2) :
    let box := nativeLandingChartBoxes mode F A f L s axis E far wing cut
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    let before := nativeBeforeLanding A (s 2) cut
    let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (box t).lower 0 else (box t).upper 0 < A.upper 0) →
    (∀ j, A.lower j < A.upper j) → 0 < T →
    RegionPathConnected WireGridAdjacent (A.cells \ N) →
    (∀ x ∈ N, if s 2 then cut + 1 ≤ x 2 else x 2 + 1 < cut) →
    A.lower 2 < cut → cut < A.upper 2 →
    (∀ t j, j ≠ (2 : Fin 3) → A.lower j < (nativeLandingRoom A T wing (far t) (s 2) cut).lower j ∧
      (nativeLandingRoom A T wing (far t) (s 2) cut).upper j < A.upper j) →
    (Pairwise fun t u => (nativeLandingRoom A T wing (far t) (s 2) cut).SeparatedBy
      (nativeLandingRoom A T wing (far u) (s 2) cut) 1) →
    (∀ t, (placedGridRoom T (far t)).IsNestedIn before) →
    (∀ t, (T : ℤ) ≤ (nativeDeliveryEnd before T (far t) (s 2)).2 - (nativeDeliveryEnd before T (far t) (s 2)).1) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (far t) (s 2)).cells N) →
    (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), far t j ≠ far u j) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ (32 * 32) ^ 3 ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro box levels U before N hGap hWide hBefore hPos hT hConn hBand hCutL hCutU
    hSide hPair hRoom hDepth hSafe hPrivate
  obtain ⟨C, hN, _, hMark⟩ := exists_nativeLanding_fatChart_with_cells mode F A f L s axis E far wing cut
    fat room hFat hCount hGap hWide hBefore hPos hT hConn hBand hCutL hCutU hSide hPair hRoom hDepth hSafe hPrivate
  exact ⟨C, hN, hMark⟩

/-- A widened room adds only mesh cuts in the reserved outward
windows. Its shared physical cut is never rounded again. -/
theorem nativeLandingChartLevels_withRaw_gap {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing fat : ℕ) (z : ℤ)
    (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hAxis : ∀ t, axis t ≠ 2)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j)
    (hWing : T ∣ wing) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let boxes := nativeLandingChartBoxes mode F A f L s axis (fun t => (X t).native) (fun t => (X t).far) wing p
    let levels := bentTrackChartLevels A boxes
    ((T : ℤ) ∣ p) → nativeMeshWindow hi f L fat 2 z →
    (∀ t j, j ≠ (2 : Fin 3) →
      let B := nativeLandingRoom A T wing (X t).far (s 2) p
      let oriented (x : ℤ) := if s j then a j - x else x - a j
      nativeMeshWindow hi f L fat j (oriented (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (oriented (B.upper j))) →
    ∀ j x y, x ∈ levels j ∪ nativeRawPhysicalLevels a s f L j →
      y ∈ levels j ∪ nativeRawPhysicalLevels a s f L j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A p boxes levels hMesh hZ hLanding
  let B (k : I × Bool) := if k.2 then nativeLandingRoom A T wing (X k.1).far (s 2) p
    else nativeDeliveryColumn (nativeBeforeLanding A (s 2) p) T (X k.1).far (s 2)
  apply bentTrackChartLevels_extended_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    B lo hi fat hT hg hPad hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
  rintro ⟨t, b⟩ j x hx
  have hVertical :
      ((T : ℤ) ∣ p) ∧ ∃ q : ℤ, p = physicalChartCut a s 2 q ∧ nativeMeshWindow hi f L fat 2 q :=
    ⟨hMesh, z, rfl, hZ⟩
  cases b <;> by_cases hj : j = 2
  · subst j
    cases hs : s 2 <;>
      simp only [B, hs, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd, Bool.false_eq_true,
        if_false, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self] at hx
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨t, hAxis t, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr hVertical))
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr hVertical))
      · exact Or.inr (Or.inr (Or.inl ⟨t, hAxis t, Or.inl rfl⟩))
  · refine Or.inr (Or.inr (Or.inl ⟨t, hAxis t, ?_⟩))
    simpa only [B, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      Bool.false_eq_true, if_false, if_neg hj] using hx
  · subst j
    cases hs : s 2 <;>
      simp only [B, hs, nativeLandingRoom, Bool.false_eq_true, if_false, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_self] at hx
    · rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr hVertical))
      · exact Or.inr (Or.inl rfl)
    · rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hVertical))
  · have hR : ((T : ℤ) ∣ ((X t).far j) * gridPitch T) := by
      refine ⟨4 * (X t).far j, ?_⟩
      simp only [gridPitch]
      ring
    have hD : ((T : ℤ) ∣ x) := by
      simp only [B, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
        placedGridCore, if_true] at hx
      rcases hx with rfl | rfl
      · exact dvd_sub (dvd_add hR (dvd_refl _)) (Int.natCast_dvd_natCast.mpr hWing)
      · exact dvd_add (dvd_add hR (dvd_mul_left _ _)) (Int.natCast_dvd_natCast.mpr hWing)
    have hW : nativeMeshWindow hi f L fat j (if s j then a j - x else x - a j) := by
      change x = (B (t, true)).lower j ∨ x = (B (t, true)).upper j at hx
      rcases hx with rfl | rfl
      · exact (hLanding t j hj).1
      · exact (hLanding t j hj).2
    refine Or.inr (Or.inr (Or.inr ⟨hD, (if s j then a j - x else x - a j), ?_, hW⟩))
    cases hs : s j <;> simp [a, physicalChartCut, hs]

theorem nativeLandingChartLevels_gap {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing fat : ℕ) (z : ℤ)
    (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hAxis : ∀ t, axis t ≠ 2)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j)
    (hWing : T ∣ wing) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let p := physicalChartCut a s 2 z
    let boxes := nativeLandingChartBoxes mode F A f L s axis (fun t => (X t).native) (fun t => (X t).far) wing p
    let levels := bentTrackChartLevels A boxes
    ((T : ℤ) ∣ p) → nativeMeshWindow hi f L fat 2 z →
    (∀ t j, j ≠ (2 : Fin 3) →
      let B := nativeLandingRoom A T wing (X t).far (s 2) p
      let oriented (x : ℤ) := if s j then a j - x else x - a j
      nativeMeshWindow hi f L fat j (oriented (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (oriented (B.upper j))) →
    ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A p boxes levels hMesh hZ hLanding j x y hx hy hxy
  exact nativeLandingChartLevels_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    lo hi wing fat z hT hg hPad hAxis hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi hWing
    hMesh hZ hLanding j x y (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy

end ContinuousRectangleTilings
