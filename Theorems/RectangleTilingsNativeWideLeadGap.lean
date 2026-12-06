import Theorems.RectangleTilingsNativeLeadLaneClearance

/-! The actual gap between distinct wide native room and tube labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem placedGridRoom_axisGap_of_lt {T : ℕ} (p q : Site 3) (j : Fin 3) (h : p j < q j) :
    (placedGridRoom T p).upper j + (T : ℤ) ≤ (placedGridRoom T q).lower j := by
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hp : 0 ≤ gridPitch T := by simp only [gridPitch]; omega
  have hd := mul_le_mul_of_nonneg_right (show p j + 1 ≤ q j by omega) hp
  rw [add_mul, one_mul] at hd
  change p j * gridPitch T + 3 * (T : ℤ) + (T : ℤ) ≤ q j * gridPitch T
  calc
    _ = p j * gridPitch T + gridPitch T := by unfold gridPitch; ring
    _ ≤ _ := hd

/-- Two distinct lateral labels separate the complete physical
native leads by a full mesh width, independently of lead lengths. -/
theorem nativeWideLeadTube_separated_of_distinct_label
    (R S : HalfOpenLatticeBox 3) (T : ℕ) (p q : Site 3) (side side' : Bool)
    (j : Fin 3) (hj : j ≠ 2) (h : p j ≠ q j) :
    (nativeWideLeadTube R T p side false).SeparatedBy (nativeWideLeadTube S T q side' false) (T : ℤ) := by
  refine ⟨j, ?_⟩
  simp only [nativeWideLeadTube, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (placedGridRoom_axisGap_of_lt p q j h)
  · exact Or.inr (placedGridRoom_axisGap_of_lt q p j h)

/-- The receiver at the end of one lead has the same full-width
separation from each other lead with a distinct lateral label. -/
theorem nativeWideLeadTube_separated_foreignRoom
    (R : HalfOpenLatticeBox 3) (T : ℕ) (p q : Site 3) (side : Bool)
    (j : Fin 3) (hj : j ≠ 2) (h : p j ≠ q j) :
    (nativeWideLeadTube R T p side false).SeparatedBy (placedGridRoom T q) (T : ℤ) := by
  refine ⟨j, ?_⟩
  simp only [nativeWideLeadTube, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (placedGridRoom_axisGap_of_lt p q j h)
  · exact Or.inr (placedGridRoom_axisGap_of_lt q p j h)

end ContinuousRectangleTilings
