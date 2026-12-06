import Theorems.RectangleTilingsContractedRunPortWallMargin
import Theorems.RectangleTilingsSeparatedLongHoleExitFrames

/-! The two halves of one full-span run export through disjoint
transverse windows, even when the physical cross-section is large. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

structure LongRunExportAt (P : Finset (Box 4)) (normal : Fin 4)
    (B physical : HalfOpenLatticeBox 3) (exit : Fin 3)
    (start : ℤ) (length a K : ℕ) where
  count : ℕ
  count_le : count ≤ K
  port : Fin count → HalfOpenLatticeBox 4
  geometry : ∀ p, (port p).lower normal = start ∧
    (port p).upper normal = start + (length : ℤ) ∧
    (port p).upper (normal.succAbove exit) = B.upper exit ∧
    ∀ j ≠ normal, (a : ℤ) ≤ (port p).upper j - (port p).lower j
  apart : Pairwise (fun p q => Disjoint (port p).finsetCells (port q).finsetCells)
  disjoint : Disjoint (extrudedRegion normal start length physical.finsetCells)
    (Finset.univ.biUnion fun p => (port p).finsetCells)
  contained : extrudedRegion normal start length physical.finsetCells ∪
    (Finset.univ.biUnion fun p => (port p).finsetCells) ⊆ extrudedRegion normal start length B.finsetCells
  positive : FiniteRegionTiling P (extrudedRegion normal start length B.finsetCells \
    (extrudedRegion normal start length physical.finsetCells ∪
      (Finset.univ.biUnion fun p => (port p).finsetCells)))

theorem TwoAxisCondition.exists_uniform_splitLongRunExport_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
    ∀ gapFloor : ℕ, ∃ room depth laneWidth gap : ℕ,
    ∀ (B physical : HalfOpenLatticeBox 3) (period exit tangent : Fin 3), tangent ≠ exit →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper period - B.lower period →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exit + (depth : ℤ) ≤ B.upper exit →
      ∀ (guard : ℕ),
      ((2 * (2 * laneWidth + guard + 2 * depth) : ℕ) : ℤ) ≤
        (physical.lower tangent - B.lower tangent) + (B.upper tangent - physical.upper tangent) →
      ∀ (start : ℤ) (left right : ℕ), (M : ℕ) ∣ left → (M : ℕ) ∣ right →
      ∃ (L : LongRunExportAt P i B physical exit start left a K)
        (R : LongRunExportAt P i B physical exit (start + (left : ℤ)) right a K),
        (∀ p j, (L.port p).upper (i.succAbove j) - (L.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, (R.port p).upper (i.succAbove j) - (R.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (L.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (L.port p).upper (i.succAbove j)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (R.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (R.port p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (L.port p).SeparatedBy (L.port q) (gapFloor : ℤ)) ∧
        (Pairwise fun p q => (R.port p).SeparatedBy (R.port q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ exit →
          (L.port p).upper (i.succAbove j) - (L.port q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        (∀ p q j, j ≠ exit →
          (R.port p).upper (i.succAbove j) - (R.port q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        ∀ l r, (L.port l).upper (i.succAbove tangent) + (guard : ℤ) ≤
          (R.port r).lower (i.succAbove tangent) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_filled_longHoleExport_four_withFloor_and_gap i
  refine ⟨D, hD, fun M hM hBig floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hMinFloor, hA, fill⟩ := fill M hM hBig floor
  refine ⟨minimum, a, K, hMin, hMinFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, gap, hFloorGap, fill⟩ := fill gapFloor (minimum + (M : ℕ))
  let depth := a * (M : ℕ) + gap
  let laneWidth := 2 * gap + K * (a * (M : ℕ) + (M : ℕ) + gap)
  let room := max padding (2 * (laneWidth + 2 * depth))
  have ha : 0 < a := hMin.trans_le hA
  refine ⟨room, depth, laneWidth, gap, ?_⟩
  intro B physical period exit tangent hT hNest hMinW hRoom hPeriod hMargins hDepth
    guard hTangent start left right hLP hRP
  obtain ⟨C⟩ := exists_singleHoleContraction B physical M minimum hMin hNest hMinW
  have hClo (j : Fin 3) : C.base.lower j ≤ C.hole.lower j := (C.nested j).1
  have hCwidth (j : Fin 3) : (room : ℤ) ≤ C.base.upper j - C.base.lower j := by
    have hl := C.lower_gap j
    have hu := C.upper_gap j
    have hw := (C.hole_width j).1
    have hr := hRoom j
    omega
  have hCPadding (j : Fin 3) : (padding : ℤ) ≤ C.base.upper j - C.base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hCwidth j)
  have hCGap (j : Fin 3) :
      (C.hole.lower j = C.base.lower j ∨ (gap : ℤ) ≤ C.hole.lower j - C.base.lower j) ∧
      (C.hole.upper j = C.base.upper j ∨ (gap : ℤ) ≤ C.base.upper j - C.hole.upper j) := by
    obtain ⟨hl, hu⟩ := hMargins j
    exact ⟨hl.imp (fun h => by have e := C.lower_gap j; omega) (fun h => (C.lower_gap j).symm ▸ h),
      hu.imp (fun h => by have e := C.upper_gap j; omega) (fun h => (C.upper_gap j).symm ▸ h)⟩
  have hCPeriod : (M : ℤ) ∣ C.base.upper period - C.base.lower period := by
    have hEq : C.stretch period (C.base.upper period) - C.stretch period (C.base.lower period) =
        B.upper period - B.lower period := by
      change (stretchedLatticeBox C.stretch C.base).upper period -
          (stretchedLatticeBox C.stretch C.base).lower period = _
      rw [C.ambient_exact]
    have hm := (C.admissible period).interval_modEq (C.base.lower period) (C.base.upper period)
    rw [hEq] at hm
    exact Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hPeriod))
  have hCEdge : C.hole.upper exit + (depth : ℤ) ≤ C.base.upper exit := by
    have hh := C.upper_gap exit
    omega
  have hCWindows (j : Fin 3) (_ : j ≠ exit) :
      2 * ((if j = tangent then 2 * (laneWidth : ℤ) + (guard : ℤ) else (laneWidth : ℤ)) +
        2 * (depth : ℤ)) ≤ (C.hole.lower j - C.base.lower j) + (C.base.upper j - C.hole.upper j) := by
    rw [C.lower_gap, C.upper_gap]
    by_cases hj : j = tangent
    · subst j
      simp only [if_pos rfl]
      push_cast at hTangent
      exact hTangent
    · simp only [if_neg hj]
      have hr := hRoom j
      have hl : ((2 * (laneWidth + 2 * depth) : ℕ) : ℤ) ≤ (room : ℤ) :=
        Int.ofNat_le.mpr (le_max_right _ _)
      push_cast at hl
      omega
  obtain ⟨cap, W, X, hWA, hXA, hWZ, hXZ, hFree, hWW, hXW, hWX⟩ :=
    C.base.exists_two_upperExitFrames_outside_contracted_hole C.hole exit tangent hT depth
      (laneWidth : ℤ) (guard : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _) C.nested hCEdge hCWindows
  let cells : Bool → HalfOpenLatticeBox 3 := fun b => if b then cap else C.base
  have one (F : OrientedFatFaceFrame cells depth false true) (hFA : F.frame.axis = exit)
      (hFZ : F.frame.level = C.base.upper exit)
      (hFW : ∀ j ≠ exit, (laneWidth : ℤ) = F.frame.box.upper j - F.frame.box.lower j)
      (hFree : ∀ j, F.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ F.frame.box.lower j)
      (t : ℤ) (length : ℕ) (hLen : (M : ℕ) ∣ length) :
      ∃ E : LongRunExportAt P i B physical exit t length a K,
        (∀ p j, (E.port p).upper (i.succAbove j) - (E.port p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (∀ p j, j ≠ exit → (gapFloor : ℤ) ≤ (E.port p).lower (i.succAbove j) - B.lower j ∧
          (gapFloor : ℤ) ≤ B.upper j - (E.port p).upper (i.succAbove j)) ∧
        (Pairwise fun p q => (E.port p).SeparatedBy (E.port q) (gapFloor : ℤ)) ∧
        ∀ p j, C.stretch j (F.frame.box.lower j) ≤ (E.port p).lower (i.succAbove j) ∧
          (E.port p).upper (i.succAbove j) ≤ C.stretch j (F.frame.box.upper j) := by
    have hAvoid : Disjoint F.frame.box.finsetCells C.hole.finsetCells := by
      apply Finset.disjoint_left.mpr
      intro u hfu hhu
      have hl := (F.frame.box.mem_finsetCells_iff u).mp hfu exit
      have hh := (C.hole.mem_finsetCells_iff u).mp hhu exit
      rcases hFree exit with h | h <;> omega
    have hWidth (j : Fin 3) (hj : j ≠ F.frame.axis) : 2 * (gap : ℤ) +
          ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
      rw [hFA] at hj
      have h := (hFW j hj).le
      dsimp only [laneWidth] at h
      push_cast at h ⊢
      exact h
    have hLower : F.frame.lowerCell = false := by
      rcases F.incident with h | h
      · exact h.1
      · have he := F.frame.upperFace
        rw [h.2, hFA, hFZ] at he
        change C.base.lower exit = C.base.upper exit at he
        have hw := (C.hole_width exit).1
        have hx := (C.nested exit).2.2
        have hl := hClo exit
        have hm := Int.natCast_pos.mpr hMin
        omega
    obtain ⟨T, _, hDis, hSub, hFill⟩ :=
      fill C.base cap C.hole period hCPadding hCPeriod C.nested
        (fun j => ⟨(C.hole_width j).1, (C.hole_width j).2.le⟩) hCGap F hAvoid hWidth t length hLen
    let V := F.trim (a * (M : ℕ)) gap (show a * (M : ℕ) + gap ≤ depth from le_rfl)
    obtain ⟨ports, hGeo, _, hWithin, hTight, hSep, hDisPorts, hDisSaved, hCov, hPositive⟩ :=
      T.stretch_inside_longRunExit i M ha hM C (show V.frame.lowerCell = false from hLower) exit
        (show V.frame.axis = exit from hFA) (show V.frame.level = C.base.upper exit from hFZ)
        t length hDis hSub hFill
    refine ⟨⟨T.count, T.count_le, ports, hGeo, hDisPorts, hDisSaved, hCov, hPositive⟩,
      fun p j => hTight p j (F.trim_outside_physical le_rfl C.hole hFree j),
      ?_, fun p q hpq => (hSep hpq).lower_gap (Int.ofNat_le.mpr hFloorGap), ?_⟩
    · intro p j hj
      have hm := C.stretchedPort_tangentWallMargin F hLower
        (d := a * (M : ℕ)) (gap := gap) le_rfl i (ports p) j (by rwa [hFA])
        (hWithin p j).1 (hWithin p j).2
      have hle : (gapFloor : ℤ) ≤ ((depth + gap : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (hFloorGap.trans (Nat.le_add_left _ _))
      exact ⟨hle.trans hm.1, hle.trans hm.2⟩
    intro p j
    obtain ⟨hl, hu⟩ := hWithin p j
    have hT := F.frame.trim_clearance (a * (M : ℕ)) gap (show a * (M : ℕ) + gap ≤ depth from le_rfl) j
    change F.frame.box.lower j + (gap : ℤ) ≤ V.frame.box.lower j ∧
      V.frame.box.upper j + (gap : ℤ) ≤ F.frame.box.upper j at hT
    have hBefore : F.frame.box.lower j ≤ V.frame.box.lower j :=
      le_trans (by have hz := Int.natCast_nonneg gap; omega) hT.1
    have hAfter : V.frame.box.upper j ≤ F.frame.box.upper j :=
      le_trans (by have hz := Int.natCast_nonneg gap; omega) hT.2
    exact ⟨((C.increasing j).monotone hBefore).trans hl,
      hu.trans ((C.increasing j).monotone hAfter)⟩
  obtain ⟨L, hLW, hLMargin, hLSep, hL⟩ := one W hWA hWZ hWW
    (fun j => (hFree j).imp And.left And.left) start left hLP
  obtain ⟨R, hRW, hRMargin, hRSep, hR⟩ := one X hXA hXZ hXW
    (fun j => (hFree j).imp And.right And.right) (start + (left : ℤ)) right hRP
  have spread (F : OrientedFatFaceFrame cells depth false true)
      (hWidth : ∀ j ≠ exit, (laneWidth : ℤ) = F.frame.box.upper j - F.frame.box.lower j)
      (hAway : ∀ j, F.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ F.frame.box.lower j)
      {t : ℤ} {length : ℕ} (E : LongRunExportAt P i B physical exit t length a K)
      (hIn : ∀ p j, C.stretch j (F.frame.box.lower j) ≤ (E.port p).lower (i.succAbove j) ∧
        (E.port p).upper (i.succAbove j) ≤ C.stretch j (F.frame.box.upper j)) :
      ∀ p q j, j ≠ exit → (E.port p).upper (i.succAbove j) - (E.port q).lower (i.succAbove j) ≤ (room : ℤ) := by
    intro p q j hj
    have h := hWidth j hj
    have hRoom' : laneWidth ≤ room := by dsimp only [room]; omega
    exact C.stretched_frame_difference j (by have hz := Int.natCast_nonneg laneWidth; omega)
      (hAway j) (h.symm.le.trans (Int.ofNat_le.mpr hRoom')) (hIn q j).1 (hIn p j).2
  refine ⟨L, R, hLW, hRW, hLMargin, hRMargin, hLSep, hRSep,
    spread W hWW (fun j => (hFree j).imp And.left And.left) L hL,
    spread X hXW (fun j => (hFree j).imp And.right And.right) R hR, fun l r => ?_⟩
  have hBand : W.frame.box.upper tangent ≤ X.frame.box.lower tangent := by
    have h := Int.natCast_nonneg guard
    omega
  have hb := intervalLength_le_of_strictMono _ (C.increasing tangent) hBand
  have hl := (hL l tangent).2
  have hr := (hR r tangent).1
  omega

end ContinuousRectangleTilings
