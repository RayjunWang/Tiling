import Theorems.RectangleTilingsStartingCollarExteriorConnectivity
import Theorems.RectangleTilingsNativeLandingChart
import Theorems.RectangleTilingsNativeLandingPlacement

/-! The literal wide-landing grid with the reserved starting-column wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

abbrev StartingLandingIndex := Unit ⊕ ((Fin 3 ⊕ (Unit × Fin 4)) ⊕ (Unit × Bool))

/-- One additional literal box is sufficient. Its periodic complement
will be filled separately from the native projected chart. -/
def FixedApertureBentExit.startingLandingBoxes
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (A : HalfOpenLatticeBox 3) (wing : ℕ) (level : ℤ) :
    StartingLandingIndex → HalfOpenLatticeBox 3 :=
  let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
  Sum.elim (fun _ => C.freeWrapper)
    (nativeLandingChartBoxes .startingParked F A f L s (fun _ => 1)
      (fun _ => X.native) (fun _ => X.far) wing level)

/-- The broad private landing shares the original room and keeps the
wrapped exterior connected. The chart has a uniform number of cells
and records every literal cut, including the wrapper. -/
theorem FixedApertureBentExit.exists_startingLandingFatChart
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing fat : ℕ) (level : ℤ)
    (hT : 0 < T) (hSpan : 0 < X.native.span) (hFat : 0 < fat)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2)
    (hW : ∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j)
    (hLevel : if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ openCornerAnchor F s 2
      else openCornerAnchor F s 2 + (f 2 : ℤ) + w 1 < level)
    (room : Fin 3 → ℕ) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let boxes := X.startingLandingBoxes w u A wing level
    let levels := bentTrackChartLevels A boxes
    let U := cohortCommonExterior A Finset.univ boxes
    let before := nativeBeforeLanding A (s 2) level
    let old := (OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
      (X.native.bentTrackCells X.far 0 : Set (Site 3))
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
      (placedGridRoom T X.native.site).upper k + 1 ≤ A.upper k) →
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
      (placedGridRoom T X.far).upper k + 1 ≤ A.upper k) →
    (∀ x ∈ old, if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level) →
    A.lower 2 < level → level < A.upper 2 →
    (∀ j ≠ (2 : Fin 3), A.lower j < (nativeLandingRoom A T wing X.far (s 2) level).lower j ∧
      (nativeLandingRoom A T wing X.far (s 2) level).upper j < A.upper j) →
    (placedGridRoom T X.far).IsNestedIn before →
    (T : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells old →
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    (∀ j x, x ∈ levels j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x) →
    (∀ t, if s 0 then A.lower 0 < (boxes t).lower 0 else (boxes t).upper 0 < A.upper 0) →
    ∃ C : ExteriorFatChart fat U, C.count ≤ (22 * 22) ^ 3 ∧
      (∀ t, (C.cell t).IsGridCell levels) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn A ∧
        (∀ j, if s j then (C.cell v).lower j = A.lower j else (C.cell v).upper j = A.upper j) ∧
        (∀ j, (room j : ℤ) ≤ (C.cell v).upper j - (C.cell v).lower j) := by
  intro a A boxes levels U before old hNear hFar hOldBand hCutL hCutU hSide hRoom hDepth hSafe hGap hWide hBefore
  classical
  let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
  let W := (C.freeWrapper.finsetCells : Set (Site 3))
  let obs := old ∪ W
  have hPos (j : Fin 3) : A.lower j < A.upper j := by
    have hl := hLo j
    have hh := hHi j
    have hp := Int.natCast_nonneg (openCornerReach f L j)
    rw [← sub_pos, openCornerBox_width]
    omega
  have hBase : RegionPathConnected WireGridAdjacent (A.cells \ obs) := by
    have hh := X.startingWrapperExterior_connected w u lo hi hT hSpan hL hf hLo hHi hY hZ hW hNear hFar
    have hObs : obs = (OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
        (W ∪ (X.native.bentTrackCells X.far 0 : Set (Site 3))) := by
      ext x
      simp only [obs, old, Set.mem_union]
      tauto
    rw [hObs]
    exact hh
  have hCoords {x : Site 3} (hx : x ∈ W) :
      openCornerCoordinate a s x 1 < ((f 1 + w 0 : ℕ) : ℤ) ∧
      openCornerCoordinate a s x 2 < ((f 2 + w 1 : ℕ) : ℤ) := by
    change x ∈ C.freeWrapper.finsetCells at hx
    simp only [C, StartingColumnCollar.freeWrapper, mem_openCornerRect] at hx
    exact ⟨hx.2.1.2, hx.2.2.2⟩
  have hBand (x : Site 3) (hx : x ∈ obs) : if s 2 then level + 1 ≤ x 2 else x 2 + 1 < level := by
    rcases hx with hx | hx
    · exact hOldBand x hx
    · have hZ' := (hCoords hx).2
      have hp := hLevel
      change (if s 2 then level + (f 2 : ℤ) + w 1 + 1 ≤ a 2 else a 2 + (f 2 : ℤ) + w 1 < level) at hp
      cases hs : s 2 <;> simp [hs, openCornerCoordinate, Nat.cast_add] at hZ' hp ⊢ <;> omega
  have hOwn : (placedGridRoom T X.far).cells ⊆ obs := by
    intro x hx
    apply Or.inl
    apply Or.inr
    exact Finset.mem_union_right _ (((placedGridRoom T X.far).mem_finsetCells_iff x).mpr hx)
  have hSafeW : Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells W := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : (placedGridRoom T X.far).lower 1 ≤ x 1 ∧ x 1 < (placedGridRoom T X.far).upper 1 := by
      simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hx 1
    have hy' := (hCoords hy).1
    have hg := Int.ofNat_le.mpr hY
    have hm := Int.natCast_nonneg X.native.span
    have hReach := Int.natCast_nonneg (f 1)
    have hOut := X.farRoom_outward_near (by decide : (1 : Fin 3) ≠ 2) 1 (by decide)
    cases hs : s 1 <;>
      simp [a, hs, openCornerCoordinate, openCornerReach, Nat.cast_add] at hy' hOut hg <;> omega
  have hSafe' : Disjoint (nativeDeliveryCollar before T X.far (s 2)).cells obs :=
    Set.disjoint_left.mpr fun _ hx ho => ho.elim (Set.disjoint_left.mp hSafe hx) (Set.disjoint_left.mp hSafeW hx)
  have hLand := nativeLandingRooms_exterior_connected ({()} : Finset Unit) A T wing (s 2) level
    (fun _ => X.far) obs hT hBase hBand ⟨hCutL, hCutU⟩ (fun j => (hPos j).le)
    (fun _ _ => hSide) (by simp [Set.Pairwise]) (fun _ _ => hRoom) (fun _ _ => hDepth)
    (fun _ _ => hOwn) (fun _ _ => hSafe') (by simp [Set.Pairwise])
  let plain := nativeLandingChartBoxes .startingParked F A f L s (fun _ : Unit => (1 : Fin 3))
    (fun _ => X.native) (fun _ => X.far) wing level
  have hSplit : (U : Set (Site 3)) = (cohortCommonExterior A Finset.univ plain : Set (Site 3)) \ W := by
    ext x
    simp only [U, cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Set.mem_diff]
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨⟨ha, fun ⟨t, ht⟩ => hn ⟨Sum.inr t, ht⟩⟩, fun hw => hn ⟨Sum.inl (), hw⟩⟩
    · rintro ⟨⟨ha, hn⟩, hw⟩
      refine ⟨ha, ?_⟩
      rintro ⟨t | t, ht⟩
      · exact hw ht
      · exact hn ⟨t, ht⟩
  have hPlain : (cohortCommonExterior A Finset.univ plain : Set (Site 3)) =
      (A.cells \ old) \ {x | x ∈ (nativeLandingRoom A T wing X.far (s 2) level).cells ∨
        x ∈ (nativeDeliveryColumn before T X.far (s 2)).cells} := by
    change (cohortCommonExterior A Finset.univ (nativeLandingChartBoxes .startingParked F A f L s
      (fun _ : Unit => (1 : Fin 3)) (fun _ => X.native) (fun _ => X.far) wing level) : Set (Site 3)) = _
    rw [nativeLandingChart_remove_exact, nativeBentChart_remove_exact]
    have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
    simp only [hTurn, exists_const]
    rfl
  have hConnected : RegionPathConnected WireGridAdjacent (U : Set (Site 3)) := by
    rw [hSplit, hPlain]
    have hExact : ((A.cells \ old) \ {x | x ∈ (nativeLandingRoom A T wing X.far (s 2) level).cells ∨
        x ∈ (nativeDeliveryColumn before T X.far (s 2)).cells}) \ W =
        (A.cells \ obs) \ {x | ∃ t ∈ ({()} : Finset Unit),
          x ∈ (nativeLandingRoom A T wing ((fun _ : Unit => X.far) t) (s 2) level).cells ∨
          x ∈ (nativeDeliveryColumn before T ((fun _ : Unit => X.far) t) (s 2)).cells} := by
      ext x
      simp only [obs, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_singleton, true_and, exists_const]
      tauto
    exact hExact.symm ▸ hLand
  have hCard : Fintype.card StartingLandingIndex ≤ 10 := by simp [StartingLandingIndex]
  exact exists_wideMarkedExteriorGrid_with_cells A boxes s fat room hFat 10 hCard hGap hWide hBefore hPos hConnected

end ContinuousRectangleTilings
