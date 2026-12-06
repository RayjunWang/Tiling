import Theorems.RectangleTilingsWideNativeRoomBridge
import Theorems.RectangleTilingsCohortPhysicalPlacement

/-! Literal entrance cells for a prescribed late native cohort comb. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem nativeWideRoomBridge_eq_annularArm (T : ℕ) (coarse : Site 3) (side : Bool) :
    nativeWideRoomBridge T coarse side =
      annularGridCell (placedGridRoom T coarse) (placedGridCore T coarse) (annularArmIndex 2 side) := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    by_cases hj : j = 2
    · subst j
      cases side <;> simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab,
        annularGridCell, annularGridInterval, annularArmIndex]
    · simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, annularGridCell,
        annularGridInterval, annularArmIndex, Function.update_of_ne hj]

/-- An actual widened doorway attaches to the literal entrance arm of
the late comb, at the original native enclosure's far face. -/
theorem PrivateCohortComb.wideNativeLanding_attaches
    {n : ℕ} (W : PrivateCohortComb n) (T enlargement : ℕ)
    (hT : 0 < wideNativeGridScale T enlargement) (side : Fin (n + 1) → Bool)
    (j : Fin (n + 1)) (R : HalfOpenLatticeBox 3) (fine : Site 3) (cut : ℤ)
    (hLabel : ∀ k ≠ (2 : Fin 3), fine k =
      wideNativeFineLabel enlargement (W.roomSite (PrivateCohortComb.terminal j) k))
    (hFace : let B := placedGridRoom (wideNativeGridScale T enlargement) (W.roomSite (PrivateCohortComb.terminal j))
      if side j then B.upper 2 = R.lower 2 else R.upper 2 = B.lower 2) :
    let scale := wideNativeGridScale T enlargement
    let L := W.physicalWithEntrances scale hT (fun _ => 2) side
    ∃ a : L.InnerSlot,
      L.innerBox a = nativeWideRoomBridge scale (W.roomSite (PrivateCohortComb.terminal j)) (side j) ∧
      FatRectangularFaceAdjacent (scale : ℤ)
        (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine (side j) cut) (L.innerBox a) := by
  intro scale L
  let v := PrivateCohortComb.terminal j
  let arm : ↥(L.arms v) := ⟨annularArmIndex 2 (side j),
    W.physicalWithEntrances_has_arm scale hT (fun _ => 2) side j⟩
  have he : L.innerBox (L.roomArmSlot v arm) = nativeWideRoomBridge scale (W.roomSite v) (side j) := by
    rw [nativeWideRoomBridge_eq_annularArm]
    rfl
  refine ⟨L.roomArmSlot v arm, he, ?_⟩
  rw [he]
  exact (nativeLandingRoom_joins_coarseRoomBridge R T enlargement fine (W.roomSite v) (side j) cut hLabel hFace).1

/-- Build the actual late comb from the prescribed coarse sites,
retaining each native site's literal entrance face and the ambient
enclosure of every regular arena box. -/
theorem exists_wideNativeComb_in_ambient {ι : Type*}
    (I : Finset ι) (n T enlargement : ℕ) (hCard : I.card = n + 1)
    (hT : 0 < wideNativeGridScale T enlargement)
    (ambient : HalfOpenLatticeBox 3) (R : ι → HalfOpenLatticeBox 3)
    (fine coarse : ι → Site 3) (side : ι → Bool) (cut : ι → ℤ)
    (hDistinct : (I : Set ι).InjOn (fun j => coarse j 0))
    (hLabel : ∀ j ∈ I, ∀ k ≠ (2 : Fin 3), fine j k = wideNativeFineLabel enlargement (coarse j k)) :
    let scale := wideNativeGridScale T enlargement
    (∀ j ∈ I, ∀ k, ambient.lower k ≤ coarse j k * gridPitch scale ∧
      (coarse j k + 1) * gridPitch scale ≤ ambient.upper k) →
    (∀ j ∈ I, (coarse j 2 + 2) * gridPitch scale ≤ ambient.upper 2) →
    (∀ j ∈ I, (coarse j 1 + 2) * gridPitch scale ≤ ambient.upper 1) →
    (∀ j ∈ I, let B := placedGridRoom scale (coarse j)
      if side j then B.upper 2 = (R j).lower 2 else (R j).upper 2 = B.lower 2) →
    ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥I),
      let L := W.physicalWithEntrances scale hT (fun _ => 2) (fun j => side (order j).val)
      L.arena ⊆ ambient.finsetCells ∧
      (∀ j, W.roomSite (PrivateCohortComb.terminal j) = coarse (order j).val) ∧
      ∀ j, ∃ a : L.InnerSlot,
        L.innerBox a = nativeWideRoomBridge scale (coarse (order j).val) (side (order j).val) ∧
        FatRectangularFaceAdjacent (scale : ℤ)
          (nativeLandingRoom (R (order j).val) T (wideNativeGridWing T enlargement)
            (fine (order j).val) (side (order j).val) (cut (order j).val)) (L.innerBox a) := by
  intro scale hTerminal hTop hSide hPlane
  obtain ⟨W, order, _, _, hSite, hRoom⟩ :=
    exists_privateCohortComb_in_ambient I n hCard scale hT ambient coarse hDistinct hTerminal hTop hSide
  refine ⟨W, order, hRoom, hSite, ?_⟩
  intro j
  have h := W.wideNativeLanding_attaches T enlargement hT (fun j => side (order j).val)
    j (R (order j).val) (fine (order j).val) (cut (order j).val)
      (fun k hk => by rw [hSite j]; exact hLabel _ (order j).property k hk)
      (by rw [hSite j]; exact hPlane _ (order j).property)
  obtain ⟨index, he, hAdj⟩ := h
  exact ⟨index, by simpa only [hSite j] using he, hAdj⟩

end ContinuousRectangleTilings
