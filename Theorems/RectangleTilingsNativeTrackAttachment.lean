import Theorems.RectangleTilingsNativeTrackDetours
import Theorems.RectangleTilingsOpenCornerExitExterior

/-! A bent track ends at the literal native F/G cut, in either orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

private theorem nativeFace_mem (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ k, f k ≤ L k)
    (hf : ∀ k, 0 < f k) (axis : Fin 3) (hAxis : mode.hasExit axis)
    {u : Site 3} (hcut : openCornerCoordinate a s u axis = (openCornerReach f L axis : ℤ) - 1)
    (hWindow : ∀ j ≠ axis, 0 ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < (f j : ℤ)) :
    u ∈ mode.nativeObstacle a s f L := by
  have hF (h : axis = 0) : u ∈ (openCornerArenas a s f L).fArena.finsetCells := by
    subst axis
    have h1 := hWindow 1 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < L 0 := Int.ofNat_lt.mpr ((hf 0).trans_le (hL 0))
    simp [openCornerReach] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hG (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArm.finsetCells := by
    subst axis
    have h0 := hWindow 0 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < f 1 := Int.ofNat_lt.mpr (hf 1)
    simp [openCornerReach, Nat.cast_add] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hGA (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArena := by
    rw [← (openCornerArenas_partitions a s f L hL).gArena_split]
    exact Finset.mem_union_right _ (hG h)
  cases mode with
  | parked => exact (show False from hAxis).elim
  | ending => rw [OpenCornerExteriorMode.nativeObstacle_ending]; exact hF hAxis
  | startingParked =>
    rw [OpenCornerExteriorMode.nativeObstacle_startingParked a s f L hL]
    exact Finset.mem_union_right _ (hGA hAxis)
  | startAndEnd =>
    change u ∈ (OpenCornerExteriorMode.startAndEnd.nativeObstacle a s f L : Set (Site 3))
    rw [OpenCornerExteriorMode.nativeObstacle_both]
    rcases (show axis = 0 ∨ axis = 1 from hAxis) with he | he
    · exact Finset.mem_union_left _ (hF he)
    · exact Finset.mem_union_right _ (hGA he)

/-- The one exposed end of a native track is the exact original F/G
exit window. Every incident site beyond that end belongs to the
already removed native obstacle. -/
theorem StackedPhysicalExit.bentTrack_near_neighbor_mem_native
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hj : axis ≠ j) (hAlign : q axis = E.site axis) (hSpan : 0 < E.span)
    (mode : OpenCornerExteriorMode) (hAxis : mode.hasExit axis)
    (hL : ∀ k, f k ≤ L k) (hf : ∀ k, 0 < f k)
    (B : HalfOpenLatticeBox 3) (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis))
    {x y : Site 3} (hY : y ∈ E.bentTrackCells q j) (hyB : y ∈ B.cells)
    (hx : if s axis then x axis = B.upper axis else x axis + 1 = B.lower axis)
    (hEq : ∀ k ≠ axis, x k = y k) (hAdj : WireGridAdjacent x y) :
    x ∈ mode.nativeObstacle (openCornerAnchor F s) s f L := by
  let a := openCornerAnchor F s
  have hNormal : (x axis + 1 = y axis) ∨ (y axis + 1 = x axis) := by
    obtain ⟨k, hStep, _⟩ := hAdj
    have hk : k = axis := by
      by_contra hn
      have hh := hEq k hn
      rcases hStep with h | h <;> omega
    subst k
    exact hStep
  have hYcut : openCornerCoordinate a s y axis = (openCornerReach f L axis : ℤ) ∧
      openCornerCoordinate a s x axis = (openCornerReach f L axis : ℤ) - 1 := by
    have hB := hyB axis
    cases hs : s axis <;> simp [openCornerCoordinate, physicalChartCut, a, hs] at hFace hx ⊢ <;>
      rcases hNormal with h | h <;> omega
  obtain ⟨hy, hx⟩ := hYcut
  have hLink := E.mem_outerLink_of_bentTrack_near q j hj hAlign hSpan hY hy
  apply nativeFace_mem mode a s f L hL hf axis hAxis hx
  intro k hk
  have hv := (mem_openCornerBox _ _ _ _ _).mp hLink k
  have heq : openCornerCoordinate a s x k = openCornerCoordinate a s y k := by
    simp [openCornerCoordinate, hEq k hk]
  have hT : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  have hq : (0 : ℤ) ≤ E.offset k := Int.natCast_nonneg _
  have hFit : (E.offset k : ℤ) + 3 * (T : ℤ) ≤ (f k : ℤ) := by exact_mod_cast E.transverse k hk
  rw [heq]
  simp only [if_neg hk, hT] at hv
  exact ⟨hq.trans hv.1, hv.2.trans_le hFit⟩

/-- For the actual native F/G obstacle the end-neighbor condition
follows from literal entrance alignment. -/
theorem StackedPhysicalExit.ambient_sdiff_attachedBentTrack_connected
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hJA : j ≠ axis)
    (hAlign : ∀ k ≠ j, q k = E.site k) (hSpan : 0 < E.span) (hT : 0 < T)
    (mode : OpenCornerExteriorMode) (hAxis : mode.hasExit axis)
    (hL : ∀ k, f k ≤ L k) (hf : ∀ k, 0 < f k)
    (B : HalfOpenLatticeBox 3) (hPositive : ∀ k, B.lower k < B.upper k)
    (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis))
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient)
    (hMissing : Disjoint ambient (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3))) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    O ⊆ B.cells →
    B.lower 2 < (placedGridRoom T E.site).lower 2 →
    (placedGridRoom T E.site).upper 2 < B.upper 2 →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) →
    (B.cells \ O ⊆ ambient) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O hNested hLo hHi hLower hUpper hCollar
  have hA : (2 : Fin 3) ≠ axis := (OpenCornerExteriorMode.hasExit_ne_vertical hAxis).symm
  apply E.ambient_sdiff_bentTrack_connected q j hJ hA hJA (hAlign 2 hJ) hT B hPositive ambient hAmbient
    hNested hLo hHi hLower hUpper hCollar
  intro x y hy hx hEq hAdj hxA
  apply Set.disjoint_left.mp hMissing hxA
  exact E.bentTrack_near_neighbor_mem_native q j hJA.symm (hAlign axis hJA.symm) hSpan
    mode hAxis hL hf B hFace hy (hNested hy) hx hEq hAdj

end ContinuousRectangleTilings
