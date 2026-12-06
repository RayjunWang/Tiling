import Theorems.RectangleTilingsNativeAuxiliaryBranches
import Theorems.RectangleTilingsLandingWallReserve
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary
import Theorems.RectangleTilingsWideNativeGridPhase

/-! The wall-reserve readback of the exact seven physical native path pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem FixedApertureBentExit.nativePathBox_eligible
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (wing : ℕ) (plane reserve : ℤ)
    (hAxis : axis ≠ 2) (hReserve : 0 ≤ reserve) (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ))
    (hL : ∀ j, f j ≤ L j) (hCut : reserve < cut)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hIn : X.nativePathCore R wing plane ⊆ R.finsetCells)
    (hPositive : ∀ k j, (X.nativePathBox R wing plane k).lower j < (X.nativePathBox R wing plane k).upper j)
    (hOldSide : ∀ x ∈ (placedGridRoom T X.far).finsetCells, if s 2 then plane ≤ x 2 else x 2 < plane)
    (hTangent : ∀ j ≠ (2 : Fin 3),
      A.lower j + reserve < (nativeLandingRoom R T wing X.far (s 2) plane).lower j ∧
      (nativeLandingRoom R T wing X.far (s 2) plane).upper j < A.upper j - reserve) :
    ∀ k, EligibleBox A (X.nativePathBox R wing plane k) reserve := by
  let B := X.nativePathBox R wing plane
  let Q := placedGridRoom T X.far
  have hN (k : Fin 7) : (B k).IsNestedIn R := by
    apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hPositive k)
    apply Finset.Subset.trans _ hIn
    rw [← X.nativePathBox_cover R wing plane]
    exact Finset.subset_biUnion_of_mem (fun v => (B v).finsetCells) (Finset.mem_univ k)
  have hQ : Q.IsNestedIn R := hN 4
  have hQP (j : Fin 3) : Q.lower j < Q.upper j := hPositive 4 j
  have hLower : Q.lower ∈ Q.finsetCells := (Q.mem_finsetCells_iff _).mpr fun j => ⟨le_rfl, hQP j⟩
  let qtop (j : Fin 3) := Q.upper j - 1
  have hUpper : qtop ∈ Q.finsetCells := (Q.mem_finsetCells_iff _).mpr fun j => by
    have h := hQP j
    change Q.lower j ≤ Q.upper j - 1 ∧ Q.upper j - 1 < Q.upper j
    omega
  have hBefore : Q.IsNestedIn (nativeBeforeLanding R (s 2) plane) := by
    intro j
    have h := hQ j
    by_cases he : j = (2 : Fin 3)
    · subst j
      have hl := hOldSide Q.lower hLower
      have hu := hOldSide qtop hUpper
      dsimp only [qtop] at hu
      cases hs : s 2 <;> simp [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, hs] at hl hu ⊢ <;> omega
    · simpa only [nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h
  have hTracks := X.trackBoxes_eligible A R reserve hReserve hPad hF hL hCut hNear hFar (by
    intro k
    fin_cases k
    · exact hN 1
    · exact hN 2
    · exact hN 3
    · exact hN 4)
  have hQNear (j : Fin 3) : if s j then Q.upper j + reserve < openCornerAnchor F s j
      else openCornerAnchor F s j + reserve < Q.lower j := by
    by_cases hj : j = (2 : Fin 3)
    · subst j
      have hn : (2 : Fin 3) ≠ axis := hAxis.symm
      have hs := X.same 2 (openCornerTurnAxis_ne_vertical axis).symm
      obtain ⟨hl, hu, _, _⟩ := X.native.profile.transverse 2 hn
      have hoff := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (X.transverse 2 hn).1 : pad ≤ X.native.offset 2)
      cases he : s 2 <;>
        simp [Q, placedGridRoom, hs, openCornerGridExitLink, openCornerBox,
          he, hn] at hl hu ⊢ <;> omega
    · have h := X.farRoom_outward_near hAxis j hj
      have hReach : f j ≤ openCornerReach f L j := by
        fin_cases j
        · exact hL 0
        · exact Nat.le_add_left _ _
        · exact hL 2
      have hw := Int.ofNat_le.mpr hReach
      have hf := hF j
      have ht := Int.natCast_nonneg X.turn
      have hs := Int.natCast_nonneg X.native.span
      cases he : s j <;>
        simp only [Q, he, Bool.false_eq_true, if_true, if_false] at h ⊢ <;>
        split_ifs at h <;> omega
  have hInset (j : Fin 3) : A.lower j + reserve < Q.lower j ∧ Q.upper j < A.upper j - reserve := by
    have hn := hNear j
    have hf := hFar j
    have hq := hQ j
    have ha := hQNear j
    cases he : s j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hn hf ha <;>
      rcases hn with hn | hn <;> omega
  have hDel := nativeDeliveryAndLanding_eligible A R T wing X.far (s 2) plane reserve
    hInset hBefore (hFar 2) hTangent (fun j => (hPositive 5 j).le) (fun j => (hPositive 6 j).le)
  intro k
  fin_cases k
  · exact X.literalArmCore_eligible A R reserve hReserve hPad hF hL hNear hFar (hN 0)
  · exact hTracks 0
  · exact hTracks 1
  · exact hTracks 2
  · exact hTracks 3
  · exact hDel.1
  · exact hDel.2

end ContinuousRectangleTilings
