import Theorems.RectangleTilingsNativeArmCore
import Theorems.RectangleTilingsNativeLandingRooms

/-! Literal periodic brick certificates for an individual F/G delivery. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem disjoint_of_literal_normal {A B : HalfOpenLatticeBox 3} (i : Fin 3)
    (h : A.upper i ≤ B.lower i ∨ B.upper i ≤ A.lower i) :
    Disjoint A.finsetCells B.finsetCells := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hl := (A.mem_finsetCells_iff x).mp hx i
  have hu := (B.mem_finsetCells_iff x).mp hy i
  rcases h with h | h <;> omega

/-- The original link, turn room, bend and far room are actual
disjoint bricks. Each contact is on the literal placed endpoint. -/
theorem FixedApertureBentExit.trackBox_pairwiseDisjoint
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut) :
    Pairwise fun k l =>
      Disjoint (X.native.trackBox X.far (openCornerTurnAxis axis) k).finsetCells
        (X.native.trackBox X.far (openCornerTurnAxis axis) l).finsetCells := by
  let j := openCornerTurnAxis axis
  let E := X.native
  let R := placedGridRoom T E.site
  let B := placedGridBend T E.site X.far j (s j) false
  let W := placedGridRoom T X.far
  have hj : axis ≠ j := (openCornerTurnAxis_ne axis).symm
  have hR : E.outerLink.upper axis ≤ R.lower axis ∨ R.upper axis ≤ E.outerLink.lower axis := by
    have h := E.profile.end_face
    cases hs : s axis
    · simp only [hs, Bool.false_eq_true, if_false] at h
      exact Or.inl h.le
    · exact Or.inr (by
        simp only [hs, if_true] at h
        exact h.le)
  have hRB : B.lower axis = R.lower axis ∧ B.upper axis = R.upper axis := by
    simp [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, R]
  have hRW : W.lower axis = R.lower axis ∧ W.upper axis = R.upper axis := by
    simp [W, R, E, placedGridRoom, X.same axis hj]
  have h01 := disjoint_of_literal_normal axis hR
  have h02 : Disjoint E.outerLink.finsetCells B.finsetCells := disjoint_of_literal_normal axis
    (by rw [hRB.1, hRB.2]; exact hR)
  have h03 : Disjoint E.outerLink.finsetCells W.finsetCells := disjoint_of_literal_normal axis
    (by rw [hRW.1, hRW.2]; exact hR)
  have h12 : Disjoint R.finsetCells B.finsetCells := by
    apply disjoint_of_literal_normal j
    cases hs : s j <;> simp [B, R, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
  have h23 : Disjoint B.finsetCells W.finsetCells := by
    apply disjoint_of_literal_normal j
    cases hs : s j <;> simp [B, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
  have h13 : Disjoint R.finsetCells W.finsetCells := by
    apply disjoint_of_literal_normal j
    have hw := X.turn_width
    have hN : (0 : ℤ) ≤ turnMargin := Int.natCast_nonneg _
    change (turnMargin : ℤ) ≤ B.upper j - B.lower j at hw
    cases hs : s j
    · have hW : (turnMargin : ℤ) ≤ W.lower j - R.upper j := by
        simpa [B, R, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using hw
      exact Or.inl (by omega)
    · have hW : (turnMargin : ℤ) ≤ R.lower j - W.upper j := by
        simpa [B, R, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using hw
      exact Or.inr (by omega)
  intro k l hne
  fin_cases k <;> fin_cases l
  · exact (hne rfl).elim
  · exact h01
  · exact h02
  · exact h03
  · exact h01.symm
  · exact (hne rfl).elim
  · exact h12
  · exact h13
  · exact h02.symm
  · exact h12.symm
  · exact (hne rfl).elim
  · exact h23
  · exact h03.symm
  · exact h13.symm
  · exact h23.symm
  · exact (hne rfl).elim

/-- An actual horizontal track is a four-piece periodic core. The
initial F/G arm can use its separate `literalArmCoreCover`. -/
def FixedApertureBentExit.bentTrackCoreCover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (M width : ℕ) (hMT : M ∣ T) (hWidth : width ≤ T)
    (hSpan : width ≤ X.native.span) (hTurn : width ≤ turnMargin) :
    CohortCoreCover M width (X.native.bentTrackCells X.far (openCornerTurnAxis axis)) := by
  let j := openCornerTurnAxis axis
  let E := X.native
  let B := E.trackBox X.far j
  let free (k : Fin 4) : Fin 3 := if k = 2 then j else axis
  have hTrans (k : Fin 4) (i : Fin 3) (hi : i ≠ free k) :
      (B k).upper i - (B k).lower i = 3 * (T : ℤ) := by
    fin_cases k
    · have hh : i ≠ axis := hi
      change E.outerLink.upper i - E.outerLink.lower i = _
      simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox_width,
        Nat.cast_mul, hh]
    · change (placedGridRoom T E.site).upper i - (placedGridRoom T E.site).lower i = _
      simp [placedGridRoom]
    · have hh : i ≠ j := hi
      change (placedGridBend T E.site X.far j (s j) false).upper i -
        (placedGridBend T E.site X.far j (s j) false).lower i = _
      simp [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hh, placedGridRoom]
    · change (placedGridRoom T X.far).upper i - (placedGridRoom T X.far).lower i = _
      simp [placedGridRoom]
  have hMin (k : Fin 4) (i : Fin 3) : (width : ℤ) ≤ (B k).upper i - (B k).lower i := by
    have hW : (width : ℤ) ≤ T := Int.ofNat_le.mpr hWidth
    have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    by_cases hi : i = free k
    · subst i
      fin_cases k
      · change (width : ℤ) ≤ E.outerLink.upper axis - E.outerLink.lower axis
        simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox_width]
        exact hSpan
      · change (width : ℤ) ≤ (placedGridRoom T E.site).upper axis - (placedGridRoom T E.site).lower axis
        simp [placedGridRoom]
        omega
      · change (width : ℤ) ≤ (placedGridBend T E.site X.far j (s j) false).upper j -
          (placedGridBend T E.site X.far j (s j) false).lower j
        exact (Int.ofNat_le.mpr hTurn).trans X.turn_width
      · change (width : ℤ) ≤ (placedGridRoom T X.far).upper axis - (placedGridRoom T X.far).lower axis
        simp [placedGridRoom]
        omega
    · rw [hTrans k i hi]
      omega
  refine CohortCoreCover.ofIndexed B hMin (fun k => ⟨free k, ?_⟩)
    X.trackBox_pairwiseDisjoint (E.trackBox_cover X.far j)
  intro i hi
  rw [hTrans k i hi]
  exact (Int.natCast_dvd_natCast.mpr hMT).mul_left 3

/-- The source arm stops at the first literal face of the outgoing
track. The turn and far room stay farther outward in that same axis. -/
theorem FixedApertureBentExit.literalArmCore_disjoint_bentTrack
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut) :
    Disjoint X.native.literalArmCore.finsetCells (X.native.bentTrackCells X.far (openCornerTurnAxis axis)) := by
  let E := X.native
  let j := openCornerTurnAxis axis
  let C := E.literalArmCore
  let R := placedGridRoom T E.site
  let B := placedGridBend T E.site X.far j (s j) false
  let W := placedGridRoom T X.far
  have hJ : axis ≠ j := (openCornerTurnAxis_ne axis).symm
  have hB : B.lower axis = R.lower axis ∧ B.upper axis = R.upper axis := by
    simp [B, R, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ]
  have hW : W.lower axis = R.lower axis ∧ W.upper axis = R.upper axis := by
    simp [W, R, E, placedGridRoom, X.same axis hJ]
  have hLinkOrd : E.outerLink.lower axis ≤ E.outerLink.upper axis := by
    apply sub_nonneg.mp
    simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox_width]
  have hSame : if s axis then E.outerLink.upper axis = C.lower axis else C.upper axis = E.outerLink.lower axis := by
    cases hs : s axis <;>
      simp [C, E, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink, openCornerGridExitLink,
        openCornerBox, hs]
  have hLink : C.upper axis ≤ E.outerLink.lower axis ∨ E.outerLink.upper axis ≤ C.lower axis := by
    cases hs : s axis
    · simp only [hs, Bool.false_eq_true, if_false] at hSame
      exact Or.inl hSame.le
    · simp only [hs, if_true] at hSame
      exact Or.inr hSame.le
  have hRoom : C.upper axis ≤ R.lower axis ∨ R.upper axis ≤ C.lower axis := by
    have h := E.profile.end_face
    cases hs : s axis
    · simp only [hs, Bool.false_eq_true, if_false] at h hSame
      exact Or.inl (hSame.le.trans (hLinkOrd.trans h.le))
    · simp only [hs, if_true] at h hSame
      exact Or.inr (h.le.trans (hLinkOrd.trans hSame.le))
  have h₀ := disjoint_of_literal_normal axis hLink
  have h₁ := disjoint_of_literal_normal axis hRoom
  have h₂ : Disjoint C.finsetCells B.finsetCells := disjoint_of_literal_normal axis (by
    rw [hB.1, hB.2]
    exact hRoom)
  have h₃ : Disjoint C.finsetCells W.finsetCells := disjoint_of_literal_normal axis (by
    rw [hW.1, hW.2]
    exact hRoom)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x ∈ E.outerLink.finsetCells ∪ R.finsetCells ∪ B.finsetCells ∪ W.finsetCells at hy
  rcases Finset.mem_union.mp hy with hy | hy
  · rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.disjoint_left.mp h₀ hx hy
      · exact Finset.disjoint_left.mp h₁ hx hy
    · exact Finset.disjoint_left.mp h₂ hx hy
  · exact Finset.disjoint_left.mp h₃ hx hy

end ContinuousRectangleTilings
