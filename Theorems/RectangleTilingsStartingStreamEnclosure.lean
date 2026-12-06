import Theorems.RectangleTilingsStartingStreamGuard
import Theorems.RectangleTilingsWideNativeLeadReceiver

/-! Actual direct-stream guards stay in their own prepared native enclosure. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

namespace StartingColumnCollar

def directExtent (C : StartingColumnCollar) : Fin 3 → ℕ :=
  ![C.footprintWidth 0 + C.extensionWidth 0,
    C.footprintWidth 1 + C.collarWidth 0, C.footprintWidth 2 + C.collarWidth 1]

/-- The whole direct support uses the three actual chosen offsets. -/
theorem directBase_subset_extent (C : StartingColumnCollar) (hSame : C.extensionWidth 0 = C.extensionWidth 1) :
    C.directBase ⊆ (openCornerBox C.anchor C.reflected 0 (fun j => (C.directExtent j : ℤ))).finsetCells := by
  intro x hx
  rw [mem_openCornerBox]
  intro j
  fin_cases j <;>
    simp [directBase, face, corner, mem_openCornerRect, directExtent, Nat.cast_add, ← hSame] at hx ⊢ <;> omega

/-- The expansion of any actual direct stream stays within its own
wide guard after clipping by the ambient. This uses the exact retained wall
when the original source touches the ambient. -/
theorem streamGuard_in_enclosure (C : StartingColumnCollar) (B G Q : HalfOpenLatticeBox 3)
    (guard : ℤ) (hSame : C.extensionWidth 0 = C.extensionWidth 1)
    (hPos : ∀ j, Q.lower j < Q.upper j) (hQ : Q.finsetCells ⊆ C.directBase)
    (hNear : ∀ j, (openCornerAmbientLo C.anchor C.reflected G j = 0 ∧
        openCornerAmbientLo C.anchor C.reflected B j = 0) ∨
      openCornerAmbientLo C.anchor C.reflected G j ≤ -guard)
    (hFar : ∀ j, (C.directExtent j : ℤ) + guard ≤ openCornerAmbientHi C.anchor C.reflected G j) :
    (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ G.finsetCells := by
  let A := openCornerBox C.anchor C.reflected 0 (fun j => (C.directExtent j : ℤ))
  have hA (j : Fin 3) := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos
    (hQ.trans (C.directBase_subset_extent hSame)) j
  intro x hx
  obtain ⟨hX, hB⟩ := Finset.mem_inter.mp hx
  apply (G.mem_finsetCells_iff x).mpr
  intro j
  have h1 := ((Q.guardNeighborhood guard).mem_finsetCells_iff x).mp hX j
  change Q.lower j - guard ≤ x j ∧ x j < Q.upper j + guard at h1
  have h2 := (B.mem_finsetCells_iff x).mp hB j
  have h3 := hA j
  change A.lower j ≤ Q.lower j ∧ Q.upper j ≤ A.upper j at h3
  have h4 := hNear j
  have h5 := hFar j
  cases hs : C.reflected j <;>
    simp [openCornerAmbientLo, openCornerAmbientHi, A, openCornerBox, hs] at h3 h4 h5
  all_goals rcases h4 with h4 | h4 <;> omega

end StartingColumnCollar

/-- The own wide lead uses the same y interval as the landing cell.
Thus it lies beyond the direct collar's entire expanded stream. -/
theorem FixedApertureBentExit.startingLead_avoids_streamGuard
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (R S : HalfOpenLatticeBox 3) (coarse : Site 3) (enlargement : ℕ) (plane : ℤ)
    (hWing : wideNativeGridWing T enlargement ≤ X.native.span)
    (hLabel : X.far 1 = wideNativeFineLabel enlargement (coarse 1))
    (w : Fin 2 → ℕ) (guard : ℤ) (hGuard : (f 1 : ℤ) + w 0 + guard ≤ L 1) :
    let a := openCornerAnchor F s
    (if s 1 then a 1 - ((f 1 : ℤ) + w 0) ≤ S.lower 1
      else S.upper 1 ≤ a 1 + (f 1 : ℤ) + w 0) →
    Disjoint (nativeWideLeadTube R (wideNativeGridScale T enlargement) coarse (s 2) true).finsetCells
      (S.guardNeighborhood guard).finsetCells := by
  intro a hS
  let W := wideNativeGridWing T enlargement
  let A := nativeLandingRoom R T W X.far (s 2) plane
  let B := nativeWideLeadTube R (wideNativeGridScale T enlargement) coarse (s 2) true
  have hA := X.startingPathBox_outward R W plane hWing 6
  change (if s 1 then A.upper 1 ≤ a 1 - (L 1 : ℤ) else a 1 + (L 1 : ℤ) ≤ A.lower 1) at hA
  have hMid := nativeLandingRoom_wideGrid_tangent R T enlargement X.far coarse (s 2) plane 1 (by decide) hLabel
  have hEq : B.lower 1 = A.lower 1 ∧ B.upper 1 = A.upper 1 := by
    simp only [B, nativeWideLeadTube, if_true, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    exact ⟨hMid.1.symm, hMid.2.symm⟩
  apply Finset.disjoint_left.mpr
  intro x hx hq
  have h1 := (B.mem_finsetCells_iff x).mp hx 1
  have h2 := ((S.guardNeighborhood guard).mem_finsetCells_iff x).mp hq 1
  change S.lower 1 - guard ≤ x 1 ∧ x 1 < S.upper 1 + guard at h2
  cases hs : s 1 <;> simp [hs] at hA hS <;> omega

end ContinuousRectangleTilings
