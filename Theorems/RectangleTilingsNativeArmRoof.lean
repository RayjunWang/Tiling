import Theorems.RectangleTilingsNativeArmSleeveChart
import Theorems.RectangleTilingsNativeLandingRooms
import Theorems.RectangleTilingsNativeLandingChart

/-! The actual unit contact over a native arm, between its sleeve and the old exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

def nativeArmRoofOutward (a : Site 3) (s : Fin 3 → Bool) (f : Fin 3 → ℕ) (x : Site 3) : Site 3 :=
  Function.update x 2 (if s 2 then a 2 - 1 - (f 2 : ℤ) else a 2 + (f 2 : ℤ))

@[simp] theorem nativeArmRoofOutward_height (a : Site 3) (s : Fin 3 → Bool) (f : Fin 3 → ℕ) (x : Site 3) :
    openCornerCoordinate a s (nativeArmRoofOutward a s f x) 2 = (f 2 : ℤ) := by
  cases hs : s 2 <;>
    simp [nativeArmRoofOutward, openCornerCoordinate, hs]

private theorem nativeExitArm_transverse_coordinate {a : Site 3} {s : Fin 3 → Bool} {f L : Fin 3 → ℕ}
    {axis : Fin 3} (hL : ∀ j, f j ≤ L j) {x : Site 3} (hx : x ∈ (nativeExitArm a s f L axis).cells) :
    let y := nativeArmRoofOutward a s f x
    ∀ j ≠ (2 : Fin 3), (0 : ℤ) ≤ openCornerCoordinate a s y j ∧
      openCornerCoordinate a s y j < (openCornerReach f L j : ℤ) := by
  intro y j hj
  have hX := (((nativeExitArm a s f L axis).mem_finsetCells_iff x).mpr hx)
  rw [nativeExitArm, mem_openCornerBox] at hX
  have hv := hX j
  have hy : openCornerCoordinate a s y j = openCornerCoordinate a s x j := by
    simp [y, nativeArmRoofOutward, openCornerCoordinate, Function.update_of_ne hj]
  rw [hy]
  by_cases he : j = axis
  · subst j
    by_cases h0 : axis = 0
    · subst axis
      exact ⟨(Int.natCast_nonneg _).trans (by simpa using hv.1), by simpa using hv.2⟩
    · simp only [if_neg h0] at hv
      exact ⟨(Int.natCast_nonneg _).trans hv.1, hv.2⟩
  · have h := hv.2
    simp only [if_neg he] at hv h
    have hm : (f j : ℤ) ≤ openCornerReach f L j := by
      have h := hL j
      fin_cases j <;> simp [openCornerReach] at h ⊢
      all_goals omega
    exact ⟨hv.1, h.trans_le hm⟩

theorem nativeExitArm_roof_avoids_obstacle (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    {axis : Fin 3} (hAxis : axis ≠ 2) {x : Site 3} (hx : x ∈ (nativeExitArm a s f L axis).cells) :
    nativeArmRoofOutward a s f x ∉ mode.nativeObstacle a s f L := by
  let y := nativeArmRoofOutward a s f x
  intro hy
  have hNode := mode.nativeObstacle_subset_full a s f L hL hy
  change y ∈ (openCornerArenas a s f L).fArena.finsetCells ∪ (openCornerArenas a s f L).gArena at hNode
  have hz : openCornerCoordinate a s y 2 = (f 2 : ℤ) := nativeArmRoofOutward_height a s f x
  have hX := (((nativeExitArm a s f L axis).mem_finsetCells_iff x).mpr hx)
  rw [nativeExitArm, mem_openCornerBox] at hX
  have hLow : (f 0 : ℤ) ≤ openCornerCoordinate a s y 0 ∨ (L 1 : ℤ) ≤ openCornerCoordinate a s y 1 := by
    have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
    rcases hKind with h | h
    · have ht := (hX 0).1
      left
      simpa [y, nativeArmRoofOutward, openCornerCoordinate, h] using ht
    · have ht := (hX 1).1
      right
      simpa [y, nativeArmRoofOutward, openCornerCoordinate, h] using ht
  simp only [OpenCornerArenas.gArena, Finset.mem_union] at hNode
  rcases hNode with h | h | h
  · have hh : y ∈ (openCornerRect a s 0 (L 0) 0 (f 1) 0 (f 2)).finsetCells := h
    rw [mem_openCornerRect] at hh
    exact (not_lt_of_ge (le_of_eq hz.symm)) hh.2.2.2
  · have hh : y ∈ (openCornerRect a s 0 (f 0) (f 1) ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells := h
    rw [mem_openCornerRect] at hh
    exact (not_lt_of_ge (le_of_eq hz.symm)) hh.2.2.2
  · have hh : y ∈ (openCornerRect a s 0 (f 0) 0 (L 1) (f 2) (L 2)).finsetCells := h
    rw [mem_openCornerRect] at hh
    exact hLow.elim (fun h => not_lt_of_ge h hh.1.2) (fun h => not_lt_of_ge h hh.2.1.2)

/-- Every site just above a physical arm shoulder is an actual old
exterior site. The two bent tracks stay below it, the narrow delivery
columns stay beyond it horizontally, and the broad rooms start later. -/
theorem nativeExitArm_roof_mem_landingExterior {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (wing : ℕ) (level : ℤ)
    (hAxis : ∀ t, axis t ≠ 2) (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : ∀ t, (openCornerReach f L (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let U := cohortCommonExterior A Finset.univ (nativeLandingChartBoxes mode F A f L s axis
      (fun t => (X t).native) (fun t => (X t).far) wing level)
    ∀ t x, x ∈ (nativeExitArm a s f L (axis t)).cells → nativeArmRoofOutward a s f x ∈ U := by
  intro a A U t x hx
  let y := nativeArmRoofOutward a s f x
  have hTrans := nativeExitArm_transverse_coordinate hL hx
  have hz : openCornerCoordinate a s y 2 = (f 2 : ℤ) := nativeArmRoofOutward_height a s f x
  have hA : y ∈ A.finsetCells := by
    apply (mem_openCornerBox a s lo hi y).mpr
    intro j
    by_cases hj : j = 2
    · subst j
      rw [hz]
      have hh : (L 2 : ℤ) + 1 ≤ hi 2 := by simpa [openCornerReach] using hHi 2
      exact ⟨(hLo 2).trans (Int.natCast_nonneg _), (Int.ofNat_le.mpr (hL 2)).trans_lt (by omega)⟩
    · exact ⟨(hLo j).trans ((hTrans j hj).1), (hTrans j hj).2.trans (by have h := hHi j; omega)⟩
  change y ∈ (U : Set (Site 3))
  rw [show (U : Set (Site 3)) = _ from nativeLandingChart_remove_exact mode F A f L s axis
    (fun t => (X t).native) (fun t => (X t).far) wing level, nativeBentChart_remove_exact]
  refine ⟨⟨(A.mem_finsetCells_iff y).mp hA, ?_⟩, ?_⟩
  · rintro (hN | ⟨u, hTrack⟩)
    · exact nativeExitArm_roof_avoids_obstacle mode a s f L hL (hAxis t) hx hN
    · have hJ : (2 : Fin 3) ≠ openCornerTurnAxis (axis u) := (openCornerTurnAxis_ne_vertical _).symm
      have hv := (X u).native.bentTrackCells_verticalBand (X u).far (openCornerTurnAxis (axis u))
        (hAxis u).symm hJ ((X u).same 2 hJ) hTrack
      have hw : ((X u).native.offset 2 : ℤ) + 3 * (T : ℤ) ≤ (f 2 : ℤ) := by
        exact_mod_cast (X u).native.transverse 2 (hAxis u).symm
      rw [hz] at hv
      exact (not_lt_of_ge hw) hv.2
  · rintro ⟨u, hu | hu⟩
    · have hh := hu 2
      have hP := hLevel
      change (if s 2 then level ≤ a 2 - 1 - (f 2 : ℤ) else a 2 + (f 2 : ℤ) < level) at hP
      cases hs : s 2 <;>
        simp [y, nativeArmRoofOutward, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at hh hP <;> omega
    · let j := openCornerTurnAxis (axis u)
      have hj : j ≠ 2 := openCornerTurnAxis_ne_vertical _
      have hh := hu j
      have hZ := (hTrans j hj).2
      have hR := hTurn u
      have hU := (X u).turn_plane
      change (if s j then (placedGridRoom T (X u).far).upper j = a j - cut u - (X u).turn
        else (placedGridRoom T (X u).far).lower j = a j + cut u + (X u).turn) at hU
      have hTurnN : (0 : ℤ) ≤ (X u).turn := Int.natCast_nonneg _
      have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
      have hEnd : (placedGridRoom T (X u).far).lower j ≤ y j ∧
          y j < (placedGridRoom T (X u).far).upper j := by
        simp [nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
        simp [placedGridRoom]
        omega
      change (openCornerReach f L j : ℤ) ≤ cut u at hR
      cases hs : s j
      · have hZ' : y j - a j < (openCornerReach f L j : ℤ) := by
          simpa only [openCornerCoordinate, hs, Bool.false_eq_true, if_false] using hZ
        simp only [hs, Bool.false_eq_true, if_false] at hU
        omega
      · have hZ' : a j - 1 - y j < (openCornerReach f L j : ℤ) := by
          simpa only [openCornerCoordinate, hs, if_true] using hZ
        simp only [hs, if_true] at hU
        omega

/-- A positive-width arm sleeve gives a literal roof site, and its
outward neighbour differs by a single lattice step. -/
theorem nativeExitArm_roofSample {a : Site 3} {s : Fin 3 → Bool} {f L : Fin 3 → ℕ}
    {axis : Fin 3} {g : ℤ} {core : HalfOpenLatticeBox 3}
    (hAxis : axis ≠ 2) (hg : 0 < g)
    (shell : StraightCorridorShell (nativeExitArm a s f L axis) core axis g) :
    ∃ x ∈ (nativeExitArm a s f L axis).cells \ core.cells,
      WireGridAdjacent (nativeArmRoofOutward a s f x) x := by
  let B := nativeExitArm a s f L axis
  let x := Function.update B.lower 2 (if s 2 then B.lower 2 else B.upper 2 - 1)
  have hB (j : Fin 3) : B.lower j < B.upper j := by
    by_cases hj : j = axis
    · subst j
      have h := shell.length
      change g ≤ B.upper axis - B.lower axis at h
      omega
    · have h := shell.transverse j hj none
      have hn := shell.nested hg.le j
      change g ≤ core.upper j - core.lower j at h
      change B.lower j ≤ core.lower j ∧ core.lower j ≤ core.upper j ∧ core.upper j ≤ B.upper j at hn
      omega
  have hx : x ∈ B.cells := by
    intro j
    by_cases hj : j = 2
    · subst j
      have h := hB 2
      cases hs : s 2 <;> simp [x, hs] <;> omega
    · exact ⟨by simp [x, Function.update_of_ne hj], by simpa [x, Function.update_of_ne hj] using hB j⟩
  have hNo : x ∉ core.cells := by
    intro h
    have hC := h 2
    have hUp := shell.transverse 2 hAxis.symm (some true)
    have hDown := shell.transverse 2 hAxis.symm (some false)
    change g ≤ B.upper 2 - core.upper 2 at hUp
    change g ≤ core.lower 2 - B.lower 2 at hDown
    cases hs : s 2 <;> simp [x, hs] at hC <;> omega
  refine ⟨x, ⟨hx, hNo⟩, 2, ?_, ?_⟩
  · cases hs : s 2 <;>
      simp [x, B, nativeExitArm, nativeArmRoofOutward, openCornerBox, hAxis.symm, hs]; omega
  · intro j hj
    simp [nativeArmRoofOutward, Function.update_of_ne hj]

end ContinuousRectangleTilings
