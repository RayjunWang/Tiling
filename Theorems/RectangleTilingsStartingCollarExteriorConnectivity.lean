import Theorems.RectangleTilingsStartingCollarProjectedWrapper
import Theorems.RectangleTilingsBentExitFamily
import Theorems.RectangleTilingsNativeTrackEnclosure

/-! Exterior connectivity with the rectangular starting-column collar wrapper. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The starting mixed node and its free-x collar wrapper still admit
the actual G bent detour. The wrapper ends before the unchanged G
entry plane, in every orientation. -/
theorem FixedApertureBentExit.startingWrapperExterior_connected
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (hT : 0 < T) (hSpan : 0 < X.native.span)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hY : f 1 + w 0 ≤ L 1) (hZ : f 2 + w 1 ≤ L 2)
    (hW : ∀ j, ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) + 1 ≤ hi j) :
    let a := openCornerAnchor F s
    let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
    let A := openCornerBox a s lo hi
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.native.site).lower k ∧
      (placedGridRoom T X.native.site).upper k + 1 ≤ A.upper k) →
    (∀ k, A.lower k + 1 ≤ (placedGridRoom T X.far).lower k ∧
      (placedGridRoom T X.far).upper k + 1 ≤ A.upper k) →
    RegionPathConnected WireGridAdjacent
      (A.cells \ ((OpenCornerExteriorMode.startingParked.nativeObstacle a s f L : Set (Site 3)) ∪
        ((C.freeWrapper.finsetCells : Set (Site 3)) ∪
          (X.native.bentTrackCells X.far 0 : Set (Site 3))))) := by
  intro a C A hNative hFar
  let mode := OpenCornerExteriorMode.startingParked
  let N := (mode.nativeObstacle a s f L : Set (Site 3))
  let W := (C.freeWrapper.finsetCells : Set (Site 3))
  let O := (X.native.bentTrackCells X.far 0 : Set (Site 3))
  have hNatW (x : Site 3) (hx : x ∈ W) : ∀ j, 0 ≤ openCornerCoordinate a s x j ∧
      openCornerCoordinate a s x j <
        ((![f 0 + u 0, f 1 + w 0, f 2 + w 1] : Fin 3 → ℕ) j : ℤ) := by
    change x ∈ C.freeWrapper.finsetCells at hx
    simp only [C, StartingColumnCollar.freeWrapper, mem_openCornerRect] at hx
    intro j
    fin_cases j
    · exact ⟨(Int.natCast_nonneg _).trans hx.1.1, hx.1.2⟩
    · exact hx.2.1
    · exact hx.2.2
  have hDown : OpenCornerDownSet a s (N ∪ W) := by
    simpa only [Finset.coe_union, C, N, W, mode] using C.freeWrapper_obstacle_downSet hL hY hZ
  have hBound (x : Site 3) (hx : x ∈ N ∪ W) (j : Fin 3) :
      0 ≤ openCornerCoordinate a s x j ∧ openCornerCoordinate a s x j < hi j - 1 := by
    rcases hx with hx | hx
    · obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
      have hu := mode.nativeObstacle_subset_full a s f L hL hx
      have hm : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
        (Finset.mem_union.mp hu).elim (fun h => hF h) (fun h => hG h)
      have hb := (mem_openCornerBox a s 0 (fun j => (openCornerReach f L j : ℤ)) x).mp hm j
      have hh := hHi j
      exact ⟨hb.1, by omega⟩
    · have hb := hNatW x hx j
      have hh := hW j
      exact ⟨hb.1, by omega⟩
  have hAmbient : RegionPathConnected WireGridAdjacent (A.cells \ (N ∪ W)) := by
    exact hDown.complement_connected_with_entry_margins a s lo hi hLo
      (fun j => (show (0 : ℤ) < (openCornerReach f L j : ℤ) + 1 by omega).trans_le (hHi j)) hBound
  have hTurn : openCornerTurnAxis (1 : Fin 3) = 0 := by decide
  have hSame (k : Fin 3) (hk : k ≠ 0) : X.far k = X.native.site k := X.same k (by rwa [hTurn])
  obtain ⟨B, hPos, hPlane, hLow, hHigh, hO, hNear, hAway, hInside⟩ :=
    X.native.exists_bentTrack_detourEnvelope X.far 0 (by decide) (by decide) (by decide) hSame hT
  have hCut : (lo 1 : ℤ) ≤ openCornerReach f L 1 ∧ (openCornerReach f L 1 : ℤ) ≤ hi 1 := by
    exact ⟨(hLo 1).trans (Int.natCast_nonneg _), by have hh := hHi 1; omega⟩
  have hIn : B.cells ⊆ A.cells := hInside A hNative hFar (by
    have hc := hCut
    cases hs : s 1 <;> simp [A, a, openCornerBox, physicalChartCut, hs] <;> omega) (by
    have hc := hCut
    cases hs : s 1 <;> simp [A, a, openCornerBox, physicalChartCut, hs] <;> omega)
  have hOld : Disjoint B.cells N := bentTrackEnvelope_disjoint_native mode a s f L hL 1 B hPlane
  have hNew : Disjoint B.cells W := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx1 := hx 1
    have hy1 := (hNatW x hy 1).2
    have hY' := Int.ofNat_le.mpr hY
    have hf' := Int.natCast_nonneg (f 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add] at hy1
    cases hs : s 1 <;> simp [a, physicalChartCut, openCornerReach, openCornerCoordinate, hs, Nat.cast_add] at hPlane hy1 <;> omega
  have hConn : RegionPathConnected WireGridAdjacent ((A.cells \ (N ∪ W)) \ O) := by
    exact X.native.ambient_sdiff_attachedBentTrack_connected X.far 0 (by decide) (by decide) hSame
      hSpan hT mode (by simp [mode, OpenCornerExteriorMode.hasExit]) hL hf B hPos hPlane _ hAmbient
      (Set.disjoint_left.mpr fun _ hx hn => hx.2 (Or.inl hn)) hO
      (by omega) (by omega) hNear hAway
      (fun _ hx => ⟨hIn hx.1, fun h => h.elim
        (Set.disjoint_left.mp hOld hx.1) (Set.disjoint_left.mp hNew hx.1)⟩)
  have hEq : (A.cells \ (N ∪ W)) \ O = A.cells \ (N ∪ (W ∪ O)) := by
    ext x
    simp only [Set.mem_diff, Set.mem_union]
    tauto
  exact hEq ▸ hConn

end ContinuousRectangleTilings
