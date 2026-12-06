import Theorems.RectangleTilingsWideNativeGridPhase
import Theorems.RectangleTilingsCohortCoreCover

/-! The actual periodic throat through a late coarse room's near wall. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- One full late-mesh core cross section through the near room
wall, from the native far plane to the regular room core. -/
def nativeWideRoomBridge (T : ℕ) (coarse : Site 3) (reflected : Bool) : HalfOpenLatticeBox 3 :=
  (placedGridCore T coarse).axisSlab 2
    (if reflected then (placedGridCore T coarse).upper 2 else (placedGridRoom T coarse).lower 2)
    (if reflected then (placedGridRoom T coarse).upper 2 else (placedGridCore T coarse).lower 2)

theorem nativeWideRoomBridge_width (T : ℕ) (coarse : Site 3) (reflected : Bool) (j : Fin 3) :
    (nativeWideRoomBridge T coarse reflected).upper j -
      (nativeWideRoomBridge T coarse reflected).lower j = T := by
  by_cases hj : j = 2
  · subst j
    cases reflected <;>
      simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, placedGridRoom, placedGridCore]; omega
  · simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
    omega

theorem nativeWideRoomBridge_nested (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    (nativeWideRoomBridge T coarse reflected).IsNestedIn (placedGridRoom T coarse) := by
  intro j
  have h := Int.natCast_nonneg T
  by_cases hj : j = 2
  · subst j
    cases reflected <;>
      simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, placedGridRoom, placedGridCore] <;>
      omega
  · simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
      placedGridRoom, placedGridCore]
    omega

theorem nativeWideRoomBridge_joins_coarseCore (T : ℕ) (coarse : Site 3) (reflected : Bool) :
    FatRectangularFaceAdjacent (T : ℤ) (nativeWideRoomBridge T coarse reflected) (placedGridCore T coarse) := by
  refine ⟨2, ?_, ?_⟩
  · cases reflected <;> simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    simp [nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
    omega

/-- The widened native path, its late bridge and the regular room
core have literal matching endpoint planes and full fat contacts. -/
theorem nativeLandingRoom_joins_coarseRoomBridge (R : HalfOpenLatticeBox 3)
    (T enlargement : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hFace : if reflected then (placedGridRoom (wideNativeGridScale T enlargement) coarse).upper 2 = R.lower 2
      else R.upper 2 = (placedGridRoom (wideNativeGridScale T enlargement) coarse).lower 2) :
    let scale := wideNativeGridScale T enlargement
    let bridge := nativeWideRoomBridge scale coarse reflected
    FatRectangularFaceAdjacent (scale : ℤ)
      (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut) bridge ∧
    FatRectangularFaceAdjacent (scale : ℤ) bridge (placedGridCore scale coarse) := by
  intro scale bridge
  refine ⟨nativeLandingRoom_joins_wideGrid T enlargement fine coarse reflected cut hLabel ?_ ?_, ?_⟩
  · intro j hj
    simp [bridge, nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, scale]
  · cases reflected <;> simpa [bridge, nativeWideRoomBridge, HalfOpenLatticeBox.axisSlab, scale] using hFace
  · exact nativeWideRoomBridge_joins_coarseCore scale coarse reflected

/-- Two different late coarse labels give a literal gap of three
late widths between the widened cores, independent of the fine pitch. -/
theorem nativeLandingRoom_wideGrid_separated
    (R S : HalfOpenLatticeBox 3) (T enlargement : ℕ) (fine fine' coarse coarse' : Site 3)
    (reflected reflected' : Bool) (cut cut' : ℤ)
    (j : Fin 3) (hj : j ≠ 2) (hd : coarse j ≠ coarse' j)
    (h : fine j = wideNativeFineLabel enlargement (coarse j))
    (h' : fine' j = wideNativeFineLabel enlargement (coarse' j)) :
    (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut).SeparatedBy
      (nativeLandingRoom S T (wideNativeGridWing T enlargement) fine' reflected' cut')
      (3 * (wideNativeGridScale T enlargement : ℤ)) := by
  let scale := wideNativeGridScale T enlargement
  obtain ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse reflected cut j hj h
  obtain ⟨hl', hu'⟩ := nativeLandingRoom_wideGrid_tangent S T enlargement fine' coarse' reflected' cut' j hj h'
  refine ⟨j, ?_⟩
  rw [hl, hu, hl', hu']
  have hPitch : 0 ≤ gridPitch scale := by unfold gridPitch; positivity
  rcases lt_or_gt_of_ne hd with hlt | hlt
  · left
    have hs : coarse j + 1 ≤ coarse' j := by omega
    have hp := mul_le_mul_of_nonneg_right hs hPitch
    rw [add_mul, one_mul] at hp
    change (placedGridCore scale coarse).upper j + 3 * (scale : ℤ) ≤ (placedGridCore scale coarse').lower j
    simp only [placedGridCore, gridPitch] at hp ⊢
    omega
  · right
    have hs : coarse' j + 1 ≤ coarse j := by omega
    have hp := mul_le_mul_of_nonneg_right hs hPitch
    rw [add_mul, one_mul] at hp
    change (placedGridCore scale coarse').upper j + 3 * (scale : ℤ) ≤ (placedGridCore scale coarse).lower j
    simp only [placedGridCore, gridPitch] at hp ⊢
    omega

def nativeWideRoomBridge_coreCover (T M width : ℕ) (coarse : Site 3) (reflected : Bool)
    (hWidth : width ≤ T) (hM : M ∣ T) :
    CohortCoreCover M width (nativeWideRoomBridge T coarse reflected).finsetCells :=
  CohortCoreCover.ofIndexed (fun _ : Unit => nativeWideRoomBridge T coarse reflected)
    (fun _ j => by rw [nativeWideRoomBridge_width]; exact Int.ofNat_le.mpr hWidth)
    (fun _ => ⟨2, fun j _ => by rw [nativeWideRoomBridge_width]; exact Int.natCast_dvd_natCast.mpr hM⟩)
    (fun a b h => (h (Subsingleton.elim a b)).elim) (by simp)

end ContinuousRectangleTilings
