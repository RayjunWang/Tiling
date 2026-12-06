import Theorems.RectangleTilingsStretchedLongRunExit
import Theorems.RectangleTilingsFilledLongHoleExportFloor
import Theorems.RectangleTilingsLongHoleExitFrame
import Theorems.RectangleTilingsSingleHoleContraction
import Theorems.RectangleTilingsExactRegionStretch
import Theorems.RectangleTilingsFaceFragmentBoxes

/-! Long-hole wrappers with clearance independent of the physical side bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

/-- The physical hole may have arbitrarily large sides in the
projected box. The width and clearance thresholds are fixed before
those sides are given. The original long coordinate is kept literal. -/
theorem TwoAxisCondition.exists_uniform_longHoleWrapper_four_withFloor_and_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ room gap : ℕ,
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), 0 < length → (M : ℕ) ∣ length →
      ∃ (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let hole := extrudedRegion i start length physical.finsetCells
        let full := extrudedRegion i start length B.finsetCells
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        r ≤ K ∧
        (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
          (ports p).upper (i.succAbove exitAxis) = B.upper exitAxis ∧
          ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        (∀ p j, (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
        (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ exitAxis →
          (ports p).upper (i.succAbove j) - (ports q).lower (i.succAbove j) ≤ (room : ℤ)) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by
  classical
  obtain ⟨D, hD, build⟩ := hP.exists_filled_longHoleExport_four_withFloor_and_gap i
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, build⟩ := build M hM hDM floor
  refine ⟨minimum, a, K, hMin, hFloor, hA, fun gapFloor => ?_⟩
  obtain ⟨padding, gap, hFloorGap, build⟩ := build gapFloor (minimum + (M : ℕ))
  let depth := a * (M : ℕ) + gap
  let laneWidth := 2 * gap + K * (a * (M : ℕ) + (M : ℕ) + gap)
  let room := max padding (4 * laneWidth + 4 * depth)
  refine ⟨room, gap, ?_⟩
  intro B physical periodAxis exitAxis hNest hMinWidth hRoom hPeriod hBoundary hClear start length hLen hL
  obtain ⟨C⟩ := exists_singleHoleContraction B physical M minimum hMin hNest hMinWidth
  have hWide (j : Fin 3) : (room : ℤ) ≤ C.base.upper j - C.base.lower j := by
    have h₁ := C.lower_gap j
    have h₂ := C.upper_gap j
    have h₃ := (C.hole_width j).1
    have h₄ := hRoom j
    omega
  have hGap (j : Fin 3) :
      (C.hole.lower j = C.base.lower j ∨ (gap : ℤ) ≤ C.hole.lower j - C.base.lower j) ∧
      (C.hole.upper j = C.base.upper j ∨ (gap : ℤ) ≤ C.base.upper j - C.hole.upper j) := by
    have h₁ := C.lower_gap j
    have h₂ := C.upper_gap j
    obtain ⟨h₃, h₄⟩ := hBoundary j
    exact ⟨h₃.imp (fun _ => by omega) (fun h => h₁.symm ▸ h),
      h₄.imp (fun _ => by omega) (fun h => h₂.symm ▸ h)⟩
  have hPer : (M : ℤ) ∣ C.base.upper periodAxis - C.base.lower periodAxis := by
    have hEq : C.stretch periodAxis (C.base.upper periodAxis) - C.stretch periodAxis (C.base.lower periodAxis) =
        B.upper periodAxis - B.lower periodAxis := by
      change (stretchedLatticeBox C.stretch C.base).upper periodAxis -
        (stretchedLatticeBox C.stretch C.base).lower periodAxis = _
      rw [C.ambient_exact]
    have h := (C.admissible periodAxis).interval_modEq (C.base.lower periodAxis) (C.base.upper periodAxis)
    rw [hEq] at h
    exact Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hPeriod))
  have hEdge : C.hole.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ C.base.upper exitAxis := by
    have h := C.upper_gap exitAxis
    omega
  let tangent : Fin 3 := if exitAxis = 0 then 1 else 0
  have hTan : tangent ≠ exitAxis := by
    unfold tangent
    split <;> grind
  have hCSpaces (j : Fin 3) (_ : j ≠ exitAxis) :
      2 * ((if j = tangent then 2 * (laneWidth : ℤ) + 0 else (laneWidth : ℤ)) + 2 * (depth : ℤ)) ≤
        (C.hole.lower j - C.base.lower j) + (C.base.upper j - C.hole.upper j) := by
    have hSp : ((4 * laneWidth + 4 * depth : ℕ) : ℤ) ≤ (room : ℤ) :=
      Int.ofNat_le.mpr (le_max_right _ _)
    rw [C.lower_gap, C.upper_gap]
    have hh := hRoom j
    have hw := Int.natCast_nonneg laneWidth
    push_cast at hSp
    split <;> omega
  obtain ⟨cap, W, _, hAxis, _, hLevel, _, hFree, hShape, _, _⟩ :=
    C.base.exists_two_upperExitFrames_outside_contracted_hole C.hole exitAxis tangent hTan depth
      (laneWidth : ℤ) 0 (Int.natCast_nonneg _) le_rfl C.nested hEdge hCSpaces
  have hOff : ∀ j, W.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ W.frame.box.lower j :=
    fun j => (hFree j).imp And.left And.left
  have hAway : Disjoint W.frame.box.finsetCells C.hole.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hW := (W.frame.box.mem_finsetCells_iff u).mp hu exitAxis
    have hH := (C.hole.mem_finsetCells_iff u).mp hv exitAxis
    rcases hOff exitAxis with h | h <;> omega
  have hTangential : ∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
      ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j := by
    intro j hj
    rw [hAxis] at hj
    rw [← hShape j hj]
    simp only [laneWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]
  have hBaseRoom (j : Fin 3) : (padding : ℤ) ≤ C.base.upper j - C.base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide j)
  obtain ⟨T, _, hDis, hSub, hFill⟩ :=
    build C.base cap C.hole periodAxis hBaseRoom hPer C.nested
      (fun j => ⟨(C.hole_width j).1, (C.hole_width j).2.le⟩) hGap W hAway hTangential start length hL
  let V := W.trim (a * (M : ℕ)) gap le_rfl
  have hLowerOwner : W.frame.lowerCell = false := by
    rcases W.incident with h | h
    · exact h.1
    · have hh := W.frame.upperFace
      rw [h.2, hAxis, hLevel] at hh
      simp only [Bool.false_eq_true, if_false] at hh
      have h₁ := (C.hole_width exitAxis).1
      have h₂ := C.nested exitAxis
      have hm : (0 : ℤ) < minimum := by exact_mod_cast hMin
      omega
  obtain ⟨ports, hPorts, _, hTrimmed, hTight, hSep, hPair, hOld, hFit, hTile⟩ :=
    T.stretch_inside_longRunExit i M (hMin.trans_le hA) hM C hLowerOwner exitAxis
      (show V.frame.axis = exitAxis from hAxis) (show V.frame.level = C.base.upper exitAxis from hLevel)
      start length hDis hSub hFill
  refine ⟨T.count, ports, T.count_le, hPorts, ?_, ?_, ?_, hPair, hOld, hFit, hTile⟩
  · intro p j
    exact hTight p j (W.trim_outside_physical le_rfl C.hole hOff j)
  · intro p q hpq
    exact (hSep hpq).lower_gap (Int.ofNat_le.mpr hFloorGap)
  · intro p q j hj
    have hTrim := W.frame.trim_clearance (a * (M : ℕ)) gap le_rfl j
    have hP := C.trimmed_stretch_inside_frame j (Int.natCast_nonneg gap)
      hTrim.1 hTrim.2 (hTrimmed p j).1 (hTrimmed p j).2
    have hQ := C.trimmed_stretch_inside_frame j (Int.natCast_nonneg gap)
      hTrim.1 hTrim.2 (hTrimmed q j).1 (hTrimmed q j).2
    have hWidth := hShape j hj
    have hRoom' : laneWidth ≤ room := by
      dsimp only [room]
      omega
    have hRoom'' : (laneWidth : ℤ) ≤ room := Int.ofNat_le.mpr hRoom'
    have hOrder : W.frame.box.lower j ≤ W.frame.box.upper j := by
      have h := Int.natCast_nonneg laneWidth
      omega
    exact C.stretched_frame_difference j hOrder (hOff j) (hWidth.symm.le.trans hRoom'')
      (by have h := hQ.1; have hz := Int.natCast_nonneg gap; omega)
      (by have h := hP.2; have hz := Int.natCast_nonneg gap; omega)

theorem TwoAxisCondition.exists_uniform_longHoleWrapper_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∀ floor : ℕ, ∃ minimum a K room gap : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j) →
      (∀ j, (room : ℤ) ≤ (physical.lower j - B.lower j) + (B.upper j - physical.upper j)) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), 0 < length → (M : ℕ) ∣ length →
      ∃ (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let hole := extrudedRegion i start length physical.finsetCells
        let full := extrudedRegion i start length B.finsetCells
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        r ≤ K ∧
        (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
          (ports p).upper (i.succAbove exitAxis) = B.upper exitAxis ∧
          ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole reserved ∧ hole ∪ reserved ⊆ full ∧
        FiniteRegionTiling P (full \ (hole ∪ reserved)) := by
  obtain ⟨D, hD, build⟩ := hP.exists_uniform_longHoleWrapper_four_withFloor_and_bound i
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, hMin, hFloor, hA, make⟩ := build M hM hDM floor
  obtain ⟨room, gap, make⟩ := make floor
  refine ⟨minimum, a, K, room, gap, hMin, hFloor, hA, ?_⟩
  intro B physical periodAxis exitAxis hNested hMinWidth hRoom hPeriod hBoundary hClear start length hLen hDiv
  obtain ⟨r, ports, hK, hLayout, _, _, _, hPair, hDis, hSub, hFill⟩ :=
    make B physical periodAxis exitAxis hNested hMinWidth hRoom hPeriod hBoundary hClear start length hLen hDiv
  exact ⟨r, ports, hK, hLayout, hPair, hDis, hSub, hFill⟩

end ContinuousRectangleTilings
