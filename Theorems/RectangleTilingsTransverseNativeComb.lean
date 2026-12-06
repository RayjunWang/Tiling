import Theorems.RectangleTilingsWideNativeCombAttachment
import Theorems.RectangleTilingsPhaseAxisRotation

/-! Attach either native orientation across an axis transverse to the late riser. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem fatRectangularFaceAdjacent_reindex {A B : HalfOpenLatticeBox 3} {g : ℤ}
    (e : Fin 3 ≃ Fin 3) (h : FatRectangularFaceAdjacent g A B) :
    FatRectangularFaceAdjacent g (A.reindex e) (B.reindex e) := by
  obtain ⟨i, hFace, hWidth⟩ := h
  refine ⟨e.symm i, ?_, ?_⟩
  · simpa [HalfOpenLatticeBox.reindex] using hFace
  · intro j hj
    have h' : e j ≠ i := fun he => hj (e.injective (he.trans (e.apply_symm_apply i).symm))
    exact hWidth (e j) h'

private theorem placedGridRoom_reindex (T : ℕ) (site : Site 3) (e : Fin 3 ≃ Fin 3) :
    (placedGridRoom T site).reindex e = placedGridRoom T (reindexSite e site) := rfl

private theorem placedGridCore_reindex (T : ℕ) (site : Site 3) (e : Fin 3 ≃ Fin 3) :
    (placedGridCore T site).reindex e = placedGridCore T (reindexSite e site) := rfl

theorem annularArm_reindex (A B : HalfOpenLatticeBox 3) (e : Fin 3 ≃ Fin 3) (i : Fin 3) (side : Bool) :
    (annularGridCell A B (annularArmIndex i side)).reindex e =
      annularGridCell (A.reindex e) (B.reindex e) (annularArmIndex (e.symm i) side) := by
  apply HalfOpenLatticeBox.ext
  all_goals
    funext j
    have h : e j = i ↔ j = e.symm i :=
      ⟨fun he => e.injective (he.trans (e.apply_symm_apply i).symm), fun he => he ▸ e.apply_symm_apply i⟩
    by_cases hj : j = e.symm i
    · subst j
      have hL : annularArmIndex i side i = some side := Function.update_self _ _ _
      have hR : annularArmIndex (e.symm i) side (e.symm i) = some side := Function.update_self _ _ _
      cases side <;>
        simp only [HalfOpenLatticeBox.reindex, reindexSite_apply, annularGridCell, hL, hR,
          annularGridInterval, e.apply_symm_apply]
    · have he : e j ≠ i := fun he => hj (h.mp he)
      simp [HalfOpenLatticeBox.reindex, annularGridCell, annularArmIndex,
        Function.update_of_ne hj, Function.update_of_ne he, annularGridInterval]

/-- With a transverse choice of the late vertical axis, both physical
native reflections arrive through a wall different from the first
comb riser. The entrance retains the coherent phase and exact support. -/
theorem PrivateCohortComb.wideNativeLanding_attaches_reindexed
    {n : ℕ} (W : PrivateCohortComb n) (e : Fin 3 ≃ Fin 3) (hTransverse : e.symm 2 ≠ 2)
    (T enlargement : ℕ) (hT : 0 < wideNativeGridScale T enlargement)
    (side : Fin (n + 1) → Bool) (j : Fin (n + 1)) (R : HalfOpenLatticeBox 3)
    (fine coarse : Site 3) (cut : ℤ)
    (hSite : W.roomSite (PrivateCohortComb.terminal j) = reindexSite e coarse)
    (hLabel : ∀ k ≠ (2 : Fin 3), fine k = wideNativeFineLabel enlargement (coarse k))
    (hFace : let B := placedGridRoom (wideNativeGridScale T enlargement) coarse
      if side j then B.upper 2 = R.lower 2 else R.upper 2 = B.lower 2) :
    let scale := wideNativeGridScale T enlargement
    let L := W.physicalWithEntrances scale hT (fun _ => e.symm 2) side
    ∃ a : L.InnerSlot,
      L.innerBox a = (nativeWideRoomBridge scale coarse (side j)).reindex e ∧
      FatRectangularFaceAdjacent (scale : ℤ)
        ((nativeLandingRoom R T (wideNativeGridWing T enlargement) fine (side j) cut).reindex e) (L.innerBox a) ∧
      annularArmIndex (e.symm 2) (side j) ≠ annularArmIndex 2 true := by
  intro scale L
  let v := PrivateCohortComb.terminal j
  let arm : ↥(L.arms v) := ⟨annularArmIndex (e.symm 2) (side j),
    W.physicalWithEntrances_has_arm scale hT (fun _ => e.symm 2) side j⟩
  have he : L.innerBox (L.roomArmSlot v arm) = (nativeWideRoomBridge scale coarse (side j)).reindex e := by
    rw [nativeWideRoomBridge_eq_annularArm, annularArm_reindex, placedGridRoom_reindex, placedGridCore_reindex]
    change annularGridCell (placedGridRoom scale (W.roomSite v)) (placedGridCore scale (W.roomSite v))
      (annularArmIndex (e.symm 2) (side j)) = _
    rw [hSite]
  refine ⟨L.roomArmSlot v arm, he, ?_, ?_⟩
  · rw [he]
    exact fatRectangularFaceAdjacent_reindex e
      (nativeLandingRoom_joins_coarseRoomBridge R T enlargement fine coarse (side j) cut hLabel hFace).1
  · intro h
    have h' := congrFun h (e.symm 2)
    simp [annularArmIndex, Function.update_of_ne hTransverse] at h'

/-- A transverse first riser stays entirely outside its own native
enclosure, in either native reflection. Both its room and its whole
first outer corridor keep the same signed native-normal interval. -/
theorem PrivateCohortComb.transverseRiser_disjoint_native
    {n : ℕ} (W : PrivateCohortComb n) (e : Fin 3 ≃ Fin 3) (hTransverse : e.symm 2 ≠ 2)
    (T : ℕ) (j : Fin (n + 1)) (R : HalfOpenLatticeBox 3) (coarse : Site 3) (side : Bool)
    (hSite : W.roomSite (PrivateCohortComb.terminal j) = reindexSite e coarse)
    (hFace : let B := placedGridRoom T coarse
      if side then B.upper 2 = R.lower 2 else R.upper 2 = B.lower 2) :
    let room := W.skeleton.placedRoom T (PrivateCohortComb.terminal j)
    let link := W.skeleton.placedLink T (Sum.inl j)
    Disjoint (room.finsetCells ∪ link.finsetCells) (R.reindex e).finsetCells := by
  intro room link
  let k := e.symm 2
  have hlo : link.lower k = room.lower k := by
    change Function.update room.lower (2 : Fin 3) _ k = room.lower k
    exact Function.update_of_ne hTransverse _ _
  have hup : link.upper k = room.upper k := by
    change Function.update room.upper (2 : Fin 3) _ k = room.upper k
    exact Function.update_of_ne hTransverse _ _
  have hR : if side then room.upper k = (R.reindex e).lower k
      else room.lower k = (R.reindex e).upper k := by
    change (if side then (placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j))).upper k = _
      else (placedGridRoom T (W.roomSite (PrivateCohortComb.terminal j))).lower k = _)
    rw [hSite, ← placedGridRoom_reindex]
    cases side with
    | false =>
      have he : R.upper 2 = (placedGridRoom T coarse).lower 2 := hFace
      simpa [k, HalfOpenLatticeBox.reindex] using he.symm
    | true =>
      have he : (placedGridRoom T coarse).upper 2 = R.lower 2 := hFace
      simpa [k, HalfOpenLatticeBox.reindex] using he
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hr := ((R.reindex e).mem_finsetCells_iff x).mp hy k
  have hl : room.lower k ≤ x k ∧ x k < room.upper k := by
    rcases Finset.mem_union.mp hx with h | h
    · exact (room.mem_finsetCells_iff x).mp h k
    · simpa only [hlo, hup] using (link.mem_finsetCells_iff x).mp h k
  cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hR <;> omega

end ContinuousRectangleTilings
