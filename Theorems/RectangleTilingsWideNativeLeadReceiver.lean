import Theorems.RectangleTilingsWideNativeLeadTube

/-! Literal auxiliary emitter and receiver geometry across a wide native lead. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The actual full landing room can emit directly into its neighboring
lead core. This establishes the geometric input of the heterogeneous
upper filler before any outgoing fragments are chosen. -/
theorem nativeWideLead_receiverGeometry (R : HalfOpenLatticeBox 3)
    (T enlargement depth : ℕ) (fine coarse : Site 3) (reflected : Bool) (cut : ℤ)
    (hLabel : ∀ j ≠ (2 : Fin 3), fine j = wideNativeFineLabel enlargement (coarse j))
    (hNest : (nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut).IsNestedIn R)
    (hDepth : (depth : ℤ) ≤ (nativeWideLeadEnds R (wideNativeGridScale T enlargement) coarse reflected).2 -
      (nativeWideLeadEnds R (wideNativeGridScale T enlargement) coarse reflected).1) :
    let scale := wideNativeGridScale T enlargement
    let S := nativeLandingRoom R T (wideNativeGridWing T enlargement) fine reflected cut
    let B := nativeWideLeadTube R scale coarse reflected true
    (if reflected then S.lower 2 = R.lower 2 else S.upper 2 = R.upper 2) ∧
    (∀ j ≠ (2 : Fin 3), B.lower j = S.lower j ∧ B.upper j = S.upper j) ∧
    (∀ j ≠ (2 : Fin 3), R.lower j ≤ B.lower j ∧ B.upper j ≤ R.upper j) ∧
    (depth : ℤ) ≤ B.upper 2 - B.lower 2 ∧
    (if reflected then B.upper 2 = R.lower 2 else B.lower 2 = R.upper 2) := by
  intro scale S B
  have hEq (j : Fin 3) (hj : j ≠ 2) : B.lower j = S.lower j ∧ B.upper j = S.upper j := by
    obtain ⟨hl, hu⟩ := nativeLandingRoom_wideGrid_tangent R T enlargement fine coarse reflected cut j hj (hLabel j hj)
    simp only [B, nativeWideLeadTube, if_true, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    exact ⟨hl.symm, hu.symm⟩
  refine ⟨?_, hEq, ?_, ?_, ?_⟩
  · cases reflected <;> simp [S, nativeLandingRoom, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    rw [(hEq j hj).1, (hEq j hj).2]
    exact ⟨(hNest j).1, (hNest j).2.2⟩
  · simpa [B, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab] using hDepth
  · cases reflected <;> simp [B, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab]

end ContinuousRectangleTilings
