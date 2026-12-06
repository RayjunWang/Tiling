import Theorems.RectangleTilingsNativeCapMixedLevels
import Theorems.RectangleTilingsNativeCapCornerOutlets

/-! A new outer enclosure may use the actual selected common grid phase.
The old native cuts remain literal, separated from the outer faces by
verified fat gaps or exact contact. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem exists_nativeAnnulusChart_arbitrary_enclosure (start : ℤ) (height mesh fat normalRoom sideRoom : ℕ)
    (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool)
    (hMesh : 0 < mesh) (hFat : 0 < fat) (hSide : 0 < sideRoom)
    (hFM : fat ≤ mesh) (hFH : fat ≤ height) (hNH : normalRoom ≤ height)
    (hT : T.IsNestedIn E) (hTFat : ∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0)
    (hQInside : ∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j)
    (hyInside : E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hQ : ∀ j, |q j - T.lower j| ≤ D) (hy : |y - T.lower 1| ≤ R)
    (hRoom : ∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j)
    (hLowerGap : ∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j)
    (hUpperGap : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j) (hTGrid : HasRegularEndpoints B mesh T)
    (hQGrid : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hYGrid : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hEWidth : ∀ j, (sideRoom : ℤ) ≤ E.upper j - E.lower j)
    (hCorner : ∀ j, if corner j then E.lower j + (sideRoom : ℤ) ≤ (hull mesh T q y).lower j
      else (hull mesh T q y).upper j + (sideRoom : ℤ) ≤ E.upper j) :
    ∃ C : ExteriorFatChart fat (nativeCapAnnulus start height mesh T E q y),
      C.count ≤ ((2 + 2 * 7) * (2 + 2 * 7)) ^ 3 ∧
      (∀ v, (C.cell v).IsGridCell
        (bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y))) ∧
      ∃ v : Fin C.count, (C.cell v).IsNestedIn (tailPrismBox start height E) ∧
        (if reflected then (C.cell v).lower 0 = start else (C.cell v).upper 0 = start + height) ∧
        (normalRoom : ℤ) ≤ (C.cell v).upper 0 - (C.cell v).lower 0 ∧
        (∀ j : Fin 2, (if corner j then (C.cell v).lower j.succ = E.lower j
          else (C.cell v).upper j.succ = E.upper j) ∧
          (sideRoom : ℤ) ≤ (C.cell v).upper j.succ - (C.cell v).lower j.succ) := by
  classical
  let A := tailPrismBox start height E
  let O := nativeCapObstacle start height mesh T q y
  let s : Fin 3 → Bool := Fin.cons reflected corner
  let room : Fin 3 → ℕ := Fin.cons normalRoom (fun _ => sideRoom)
  have hHeight : 0 < height := hFat.trans_le hFH
  have hOrdered (j : Fin 2) := (hT j).2.1
  have hExact := nativeCapAnnulus_exact start height mesh T E q y hOrdered hX
  have hBound (k : TerminalEscapePartition.Index) (j : Fin 2) :=
    TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j
  have hLower (k : TerminalEscapePartition.Index) (j : Fin 2) :=
    TerminalEscapePartition.primitive_endpoints_above_hull mesh T q y hOrdered k j
  have hHullNested := hull_nested mesh T E q y hMesh hT
    (fun j => ⟨(hQInside j).1.le, (hQInside j).2.le⟩) hyInside
  have hEFat (j : Fin 2) : (fat : ℤ) ≤ E.upper j - E.lower j := by
    have hn := hT j
    have ht := hTFat j
    have hf : (fat : ℤ) ≤ mesh := Int.ofNat_le.mpr hFM
    omega
  have hGap : ∀ j x z, x ∈ bentTrackChartLevels A O j → z ∈ bentTrackChartLevels A O j →
      x < z → (fat : ℤ) ≤ z - x := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x z hx hz hxz
      have hx' := (nativeCapLevels_normal start height mesh T E q y x).mp hx
      have hz' := (nativeCapLevels_normal start height mesh T E q y z).mp hz
      rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        have hh : (fat : ℤ) ≤ height := Int.ofNat_le.mpr hFH <;> omega
    · intro x z hx hz hxz
      exact nativeCapLevels_lateral_gap hMesh hFM hTGrid hQGrid hYGrid hOrdered hHullNested
        hLowerGap hUpperGap hEFat k x z hx hz hxz
  have hMarked : ∀ j x, x ∈ bentTrackChartLevels A O j →
      if s j then A.lower j < x → (room j : ℤ) ≤ x - A.lower j
      else x < A.upper j → (room j : ℤ) ≤ A.upper j - x := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · intro x hx
      have hx' := (nativeCapLevels_normal start height mesh T E q y x).mp hx
      have hh : (normalRoom : ℤ) ≤ height := Int.ofNat_le.mpr hNH
      cases reflected <;> simp only [s, room, A, tailPrismBox, Fin.cons_zero, if_true, if_false]
      all_goals rcases hx' with rfl | rfl <;> intro h <;> omega
    · intro x hx
      change if corner k then E.lower k < x → (sideRoom : ℤ) ≤ x - E.lower k
        else x < E.upper k → (sideRoom : ℤ) ≤ E.upper k - x
      simp only [A, O, bentTrackChartLevels, nativeCapObstacle, tailPrismBox, Fin.cons_succ,
        Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx
      cases hc : corner k
      · simp only [Bool.false_eq_true, if_false]
        intro hxUpper
        have hC := hCorner k
        simp only [hc, Bool.false_eq_true, if_false] at hC
        rcases hx with rfl | rfl | ⟨t, rfl | rfl⟩
        · exact hEWidth k
        · omega
        · have hb := (hBound t k).1; omega
        · have hb := (hBound t k).2; omega
      · simp only [if_true]
        intro hxLower
        have hC := hCorner k
        simp only [hc, if_true] at hC
        rcases hx with rfl | rfl | ⟨t, rfl | rfl⟩
        · omega
        · exact hEWidth k
        · have hb := (hLower t k).1; omega
        · have hb := (hLower t k).2; omega
  have hBefore (k : TerminalEscapePartition.Index) :
      if s 1 then A.lower 1 < (O k).lower 1 else (O k).upper 1 < A.upper 1 := by
    change if corner 0 then E.lower 0 < (TerminalEscapePartition.primitive mesh T q y k).lower 0
      else (TerminalEscapePartition.primitive mesh T q y k).upper 0 < E.upper 0
    have hC := hCorner 0
    have hs : (0 : ℤ) < sideRoom := Int.natCast_pos.mpr hSide
    cases hc : corner 0
    · simp only [hc, Bool.false_eq_true, if_false] at hC ⊢
      have hb := (hBound k 0).2
      omega
    · simp only [hc, if_true] at hC ⊢
      have hb := (hLower k 0).1
      omega
  have hPos (j : Fin 3) : A.lower j < A.upper j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · change start < start + (height : ℤ)
      have hh := Int.natCast_pos.mpr hHeight
      omega
    · change E.lower k < E.upper k
      have hs := Int.natCast_pos.mpr hSide
      have hw := hEWidth k
      omega
  have hConn : RegionPathConnected WireGridAdjacent
      (cohortCommonExterior A Finset.univ O : Set (Site 3)) := by
    rw [hExact]
    exact nativeCapAnnulus_connected start height mesh hHeight hMesh T E q y D R hT hTFat
      hQInside hyInside hD hR hQ hy hRoom
  obtain ⟨C, hCount, hGrid, v, hNest, hFaces, hWidths⟩ :=
    exists_wideMarkedExteriorGrid_free_axis A O s 1 fat room hFat 7
      (by simp [TerminalEscapePartition.Index]) hGap hMarked hBefore hPos hConn
  rw [← hExact]
  refine ⟨C, hCount, hGrid, v, hNest, ?_, ?_, ?_⟩
  · simpa only [s, A, tailPrismBox, Fin.cons_zero] using hFaces 0
  · exact hWidths 0
  · intro j
    exact ⟨by simpa only [s, A, tailPrismBox, Fin.cons_succ] using hFaces j.succ,
      hWidths j.succ⟩

theorem TwoAxisCondition.exists_nativeAnnulusCornerOutlet_arbitrary_enclosure_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D₀ ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap outputHeight : ℕ, clear ≤ gap → a * M + gap ≤ outputHeight →
      let depth := a * M + gap
      let side := 2 * depth + 2 * gap + K * (a * M + M + gap)
      ∀ (start : ℤ) (capHeight mesh : ℕ)
        (T E B : HalfOpenLatticeBox 2) (q : Site 2) (y D R : ℤ) (reflected : Bool) (corner : Fin 2 → Bool),
      0 < mesh → fat ≤ mesh → fat ≤ capHeight → depth ≤ capHeight →
      T.IsNestedIn E → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 ≤ q 0 ∨ q 0 + (mesh : ℤ) ≤ T.lower 0) →
      (∀ j, E.lower j < q j ∧ q j + (mesh : ℤ) < E.upper j) →
      (E.lower 1 ≤ y ∧ y + (mesh : ℤ) ≤ E.upper 1) →
      0 ≤ D → 0 ≤ R → (∀ j, |q j - T.lower j| ≤ D) → |y - T.lower 1| ≤ R →
      (∀ j, T.upper j - T.lower j + 2 * (D + R) < E.upper j - E.lower j) →
      (∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j) →
      (∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j) →
      HasRegularEndpoints B mesh T →
      (∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ))) →
      (RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ))) →
      (∀ j, (side : ℤ) ≤ E.upper j - E.lower j) →
      (∀ j, if corner j then E.lower j + (side : ℤ) ≤ (hull mesh T q y).lower j
        else (hull mesh T q y).upper j + (side : ℤ) ≤ E.upper j) →
      ∃ X : ExteriorReceiver P M a K gap (tailPrismBox start capHeight E),
        X.source = nativeCapCornerWindow start capHeight depth side reflected corner E ∧
        X.axis = 0 ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j : Fin 2, nativeCapCornerAnchor E side corner j ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ nativeCapCornerAnchor E side corner j + (side : ℤ)) ∧
        FiniteRegionTiling P (nativeCapAnnulus start capHeight mesh T E q y ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (nativeCapAnnulus start capHeight mesh T E q y) := by
  classical
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_positiveProjectedWindowOutlet_three
  refine ⟨D₀, hD₀, fun M hM hD₀M => ?_⟩
  obtain ⟨minimum, hMinimum, fill⟩ := fill M hM hD₀M
  refine ⟨minimum, hMinimum, fun a hA haM => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := fill a hA haM (((2 + 2 * 7) * (2 + 2 * 7)) ^ 3)
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro gap outputHeight hGap hOutput depth side start capHeight mesh T E B q y D R reflected corner
    hMesh hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
    hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner
  have ha : 0 < a := hMinimum.trans_le hA
  have hDepth : 0 < depth := (Nat.mul_pos ha M.pos).trans_le (Nat.le_add_right _ _)
  have hSide : 0 < side := by dsimp [side]; omega
  obtain ⟨C, hCount, _, v, hNest, hFace, hNormal, hLateral⟩ :=
    exists_nativeAnnulusChart_arbitrary_enclosure start capHeight mesh fat depth side T E B q y D R reflected corner
      hMesh hFat hSide hFM hFC hDC hT hTFat hX hQInside hyInside hD hR hQ hy hRoom
      hLowerGap hUpperGap hTGrid hQGrid hYGrid hEWidth hCorner
  let S := nativeCapCornerWindow start capHeight depth side reflected corner E
  have hSource : S.IsNestedIn (C.cell v) := nativeCapCornerWindow_nested start capHeight depth side reflected corner E
    (C.cell v) hFace hNormal hLateral
  have hSourceFace : if reflected then S.lower 0 = (tailPrismBox start capHeight E).lower 0
      else S.upper 0 = (tailPrismBox start capHeight E).upper 0 := by
    cases reflected <;> simp [S, nativeCapCornerWindow, tailPrismBox]
  have hSourceDepth : ((a * M + gap : ℕ) : ℤ) ≤ S.upper 0 - S.lower 0 := by
    change (depth : ℤ) ≤ (nativeCapCornerWindow start capHeight depth side reflected corner E).upper 0 -
      (nativeCapCornerWindow start capHeight depth side reflected corner E).lower 0
    rw [(nativeCapCornerWindow_width start capHeight depth side reflected corner E).1]
  have hSourceWidth (j : Fin 3) (hj : j ≠ 0) :
      2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j := by
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj
      exact (hj rfl).elim
    · intro _
      have hw := (nativeCapCornerWindow_width start capHeight depth side reflected corner E).2 k
      change _ ≤ (nativeCapCornerWindow start capHeight depth side reflected corner E).upper k.succ -
        (nativeCapCornerWindow start capHeight depth side reflected corner E).lower k.succ
      rw [hw.1, hw.2]
      dsimp [side, depth]
      omega
  have hSub : nativeCapAnnulus start capHeight mesh T E q y ⊆ (tailPrismBox start capHeight E).finsetCells := by
    rw [← nativeCapAnnulus_exact start capHeight mesh T E q y (fun j => (hT j).2.1) hX]
    exact Finset.sdiff_subset
  obtain ⟨X, hS, hAxis, hRef, hHeight, hFrame, hPos, hCharge⟩ :=
    fill gap outputHeight hGap hOutput (tailPrismBox start capHeight E) C v S 0 reflected
      hCount hSub hNest hSource hSourceFace hSourceDepth hSourceWidth
  refine ⟨X, hS, hAxis, hRef, hHeight, ?_, hPos, hCharge⟩
  intro j
  have hf := hFrame j.succ (by simp)
  have hw := (nativeCapCornerWindow_width start capHeight depth side reflected corner E).2 j
  simpa only [S, hw.1, hw.2] using hf

end ContinuousRectangleTilings

