import Theorems.RectangleTilingsNativeShelfClearance
import Theorems.RectangleTilingsCoarseAtlasWallReadback

/-! The common atlas includes all actual lead endpoints without a phase assumption on the original walls. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A late regular room is strictly inside the literal projected ambient
even if the original native source was attached to a wall. -/
theorem FixedApertureBentExit.nativeLateRoom_wallMargins
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (B G R : HalfOpenLatticeBox 3) (q : Site 3) (enlargement aperture margin : ℕ) (plane : ℤ)
    (hT : 0 < T) (hMargin : 0 < margin) (hAxis : axis ≠ 2)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hFine : ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (q j))
    (radius : ℤ) (hG : G.IsNestedIn B)
    (hGrow : ∀ j, F.lower j - G.lower j ≤ radius ∧ G.upper j - F.upper j ≤ radius)
    (hWall : ∀ j, (F.lower j = B.lower j ∨ radius + (margin : ℤ) ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ radius + (margin : ℤ) ≤ B.upper j - F.upper j)) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let D := placedGridRoom mesh q
    D.IsNestedIn G →
    (∀ j ≠ (2 : Fin 3), let r := (openCornerReach f L j : ℤ)
      let z := if j = axis then r + ((X.native.span : ℕ) : ℤ) else cut + ((X.turn : ℕ) : ℤ)
      r + (aperture : ℤ) + wing ≤ z + (T : ℤ)) →
    (∀ j ≠ (2 : Fin 3), f j + margin + mesh ≤ L j) →
    (f 2 : ℤ) + (margin : ℤ) ≤ openCornerAmbientHi (openCornerAnchor F s) s R 2 →
    0 ≤ (nativeWideLeadEnds R mesh q (s 2)).2 - (nativeWideLeadEnds R mesh q (s 2)).1 →
    ∀ j, B.lower j + (margin : ℤ) ≤ D.lower j ∧ D.upper j + (margin : ℤ) ≤ B.upper j := by
  intro mesh wing D hRoom hOut hL hVertical hLength
  have hT' := hT.trans_le (wideNativeGridScale_ge T enlargement)
  have hMesh : 0 < (mesh : ℤ) := Int.natCast_pos.mpr hT'
  have hm : 0 < (margin : ℤ) := Int.natCast_pos.mpr hMargin
  have hRetreat := X.nativeWideLeadRoom_retreat R q enlargement aperture plane
    (fun _ => margin) (fun _ => margin) hAxis hSize hFine (fun j hj => by
      refine ⟨hOut j hj, ?_⟩
      have hh := hL j hj
      have hL' : (f j : ℤ) + (margin : ℤ) + (mesh : ℤ) ≤ L j := by exact_mod_cast hh
      have hReach : L j ≤ openCornerReach f L j := by fin_cases j <;> simp [openCornerReach]
      have hReach' := Int.ofNat_le.mpr hReach
      have ha := Int.natCast_nonneg aperture
      change (f j : ℤ) + (if s j then (margin : ℤ) else (margin : ℤ)) + (mesh : ℤ) ≤
        (openCornerReach f L j : ℤ) + (aperture : ℤ)
      rw [ite_self]
      omega)
    (by
      change (f 2 : ℤ) + (if s 2 then (margin : ℤ) else (margin : ℤ)) ≤
        openCornerAmbientHi (openCornerAnchor F s) s R 2
      simpa only [ite_self] using hVertical) hLength
  intro j
  have hF := hSize j
  have hn := Int.natCast_nonneg (f j)
  have hPos : D.lower j < D.upper j := by simp [D, placedGridRoom]; omega
  exact nativeInwardRoom_margins_of_raw_wall_contact B F G D j (s j) radius margin margin hm hm
    (by omega) hRoom hG hPos (hGrow j).1 (hGrow j).2 (hWall j).1 (hWall j).2 (hRetreat j)

/-- The actual axis-two cut is inherited from the native enclosure;
the other cuts come from the strictly inward periodic regular room. -/
theorem nativeWideLeadTube_atlasCuts_zero (B R : HalfOpenLatticeBox 3)
    (mesh fat : ℕ) (q : Site 3) (side core : Bool)
    (hRoomMargin : ∀ j, B.lower j + (fat : ℤ) ≤ (placedGridRoom mesh q).lower j ∧
      (placedGridRoom mesh q).upper j + (fat : ℤ) ≤ B.upper j)
    (hNative : if side then IsCoarseAtlasCut B 0 mesh fat 2 (R.lower 2)
      else IsCoarseAtlasCut B 0 mesh fat 2 (R.upper 2)) :
    let tube := nativeWideLeadTube R mesh q side core
    ∀ j, IsCoarseAtlasCut B 0 mesh fat j (tube.lower j) ∧ IsCoarseAtlasCut B 0 mesh fat j (tube.upper j) := by
  intro tube j
  have hNon := Int.natCast_nonneg mesh
  have hRoomCuts := B.coarseAtlasCuts_zero_of_mesh_and_margin (placedGridRoom mesh q) mesh fat
    (fun k => by simp [placedGridRoom]) hRoomMargin (placedGridRoom_meshEndpoints mesh q)
  have hCoreCuts := B.coarseAtlasCuts_zero_of_mesh_and_margin (placedGridCore mesh q) mesh fat
    (fun k => by simp [placedGridCore]; omega)
    (fun k => by
      have h := hRoomMargin k
      simp only [placedGridRoom] at h
      simp only [placedGridCore]
      omega) (placedGridCore_meshEndpoints mesh q)
  by_cases hj : j = 2
  · subst j
    cases side
    · simp only [Bool.false_eq_true, if_false] at hNative
      simpa only [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
        Function.update_self, Bool.false_eq_true, if_false] using And.intro hNative (hRoomCuts 2).1
    · simp only [if_true] at hNative
      simpa only [tube, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
        Function.update_self, if_true] using And.intro (hRoomCuts 2).2 hNative
  · cases core
    · simpa only [tube, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, Bool.false_eq_true, if_false] using hRoomCuts j
    · simpa only [tube, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, if_true] using hCoreCuts j

end ContinuousRectangleTilings
