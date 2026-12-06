import Theorems.RectangleTilingsNativeCornerReceiverGeometry
import Theorems.RectangleTilingsNativeLandingChart

/-! A literal native window sitting in the lower transverse corner of the far face. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

/-- The source window has a single normal layer and prescribed transverse widths. -/
def nativeFreeCornerWindow (R : HalfOpenLatticeBox 3) (side : Bool) (width : ℤ) :
    HalfOpenLatticeBox 3 :=
  (⟨R.lower, fun j => R.lower j + width⟩ : HalfOpenLatticeBox 3).axisSlab 2
    (if side then R.lower 2 else R.upper 2 - 1)
    (if side then R.lower 2 + 1 else R.upper 2)

/-- Before the far plane, the original obstacles and narrow deliveries
end at the landing cut. On the far plane, the wide landings stay away
from the chosen corner in coordinate zero. -/
theorem nativeFreeCornerWindow_geometry {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3) (wing : ℕ) (cut width : ℤ)
    (hW : 0 < width) (hR : ∀ j ≠ (2 : Fin 3), R.lower j + width ≤ R.upper j)
    (hCutL : R.lower 2 < cut) (hCutU : cut < R.upper 2)
    (hBand : ∀ x ∈ (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))},
      if s 2 then cut + 1 ≤ x 2 else x 2 + 1 < cut)
    (hClear : ∀ t, R.lower 0 + width ≤ (nativeLandingRoom R T wing (far t) (s 2) cut).lower 0) :
    let W := nativeFreeCornerWindow R (s 2) width
    let U := cohortCommonExterior R Finset.univ (nativeLandingChartBoxes mode F R f L s axis E far wing cut)
    W.IsNestedIn R ∧ (∀ j, W.lower j < W.upper j) ∧
      (if s 2 then W.lower 2 = R.lower 2 else W.upper 2 = R.upper 2) ∧
      (∀ j ≠ (2 : Fin 3), W.lower j = R.lower j ∧ W.upper j = R.lower j + width) ∧
      W.finsetCells ⊆ U := by
  intro W U
  have hTang (j : Fin 3) (hj : j ≠ 2) : W.lower j = R.lower j ∧ W.upper j = R.lower j + width := by
    simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hNest (j : Fin 3) : R.lower j ≤ W.lower j ∧ W.lower j ≤ W.upper j ∧ W.upper j ≤ R.upper j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs] <;> omega
    · obtain ⟨hlo, hhi⟩ := hTang j hj
      rw [hlo, hhi]
      exact ⟨le_rfl, by omega, hR j hj⟩
  have hPos (j : Fin 3) : W.lower j < W.upper j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs]
    · obtain ⟨hl, hu⟩ := hTang j hj
      rw [hl, hu]
      omega
  refine ⟨hNest, hPos, ?_, hTang, ?_⟩
  · cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs]
  · intro x hx
    have hxW := (W.mem_finsetCells_iff x).mp hx
    have hxR : x ∈ R.cells := fun j => ⟨(hNest j).1.trans (hxW j).1,
      (hxW j).2.trans_le (hNest j).2.2⟩
    have hxZ : if s 2 then x 2 = R.lower 2 else x 2 + 1 = R.upper 2 := by
      have h := hxW 2
      cases hs : s 2 <;> simp [W, nativeFreeCornerWindow, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
    change x ∈ (U : Set (Site 3))
    rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F R f L s axis E far wing cut,
      nativeBentChart_remove_exact]
    refine ⟨⟨hxR, fun hxN => ?_⟩, ?_⟩
    · have h := hBand x hxN
      cases hs : s 2 <;> simp [hs] at h hxZ <;> omega
    · rintro ⟨t, h | h⟩
      · have hx0 := (hxW 0).2
        rw [(hTang 0 (by decide)).2] at hx0
        exact (not_le_of_gt (lt_of_lt_of_le hx0 (hClear t))) (h 0).1
      · have hc := h 2
        cases hs : s 2 <;> simp [nativeDeliveryColumn, nativeDeliveryEnd, nativeBeforeLanding,
          HalfOpenLatticeBox.axisSlab, hs] at hc hxZ <;> omega

end ContinuousRectangleTilings
