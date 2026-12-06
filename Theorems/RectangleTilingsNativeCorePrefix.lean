import Theorems.RectangleTilingsNativeTrackCoreCover
import Theorems.RectangleTilingsNativeArmPartition

/-! Positive literal prefixes through the entire native delivery. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The physical core left open by a native outlet, for one actual F/G
arm. It contains the original aperture, horizontal track, upright column
and wide landing room, all with their literal endpoints. -/
def FixedApertureBentExit.nativePathCore
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) : Finset (Site 3) :=
  (X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)) ∪
    (nativeDeliveryColumn (nativeBeforeLanding R (s 2) plane) T X.far (s 2)).finsetCells ∪
    (nativeLandingRoom R T wing X.far (s 2) plane).finsetCells

/-- A literal certificate for the lower part of a native converter,
with two common-period widths in each disjoint physical brick. -/
def FixedApertureBentExit.nativePathCoreCover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (M width : ℕ)
    (hAxis : axis ≠ 2) (hT : width ≤ T) (hPad : width ≤ pad) (hf : width ≤ f 1)
    (hL : f 0 + width ≤ L 0) (hSpan : width ≤ X.native.span) (hTurn : width ≤ turnMargin)
    (hMT : M ∣ T) (hMW : M ∣ wing) :
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    (width : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (width : ℤ) ≤ plane - R.lower 2 else (width : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    CohortCoreCover M width (X.nativePathCore R wing plane) := by
  intro before enter hUD hLD hIn hClear
  let U := nativeDeliveryColumn before T X.far (s 2)
  let V := nativeLandingRoom R T wing X.far (s 2) plane
  let C := (X.literalArmCoreCover M width hAxis hT hPad hf hL hMT).union
    (X.bentTrackCoreCover M width hMT hT hSpan hTurn) X.literalArmCore_disjoint_bentTrack
  have hUwidth (j : Fin 3) : (width : ℤ) ≤ U.upper j - U.lower j := by
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab] using hUD
    · exact (nativeDeliveryColumn_tangent_width before T X.far (s 2) j hj).symm ▸ (Int.ofNat_le.mpr hT)
  have hVwidth (j : Fin 3) : (width : ℤ) ≤ V.upper j - V.lower j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simpa [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] using hLD
    · rw [nativeLandingRoom_tangent_width _ _ _ _ _ _ j hj]
      have ht := Int.ofNat_le.mpr hT
      have hw := Int.natCast_nonneg wing
      omega
  have hUper (j : Fin 3) (hj : j ≠ 2) : (M : ℤ) ∣ U.upper j - U.lower j := by
    rw [nativeDeliveryColumn_tangent_width _ _ _ _ _ hj]
    exact Int.natCast_dvd_natCast.mpr hMT
  let uCover : CohortCoreCover M width U.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => U) (fun _ => hUwidth)
      (fun _ => ⟨2, hUper⟩) (fun t u h => (h (Subsingleton.elim t u)).elim) (by simp)
  let vCover : CohortCoreCover M width V.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => V) (fun _ => hVwidth)
      (fun _ => ⟨2, fun j hj => nativeLandingRoom_tangent_period R T wing M X.far (s 2) plane j hj hMT hMW⟩)
      (fun t u h => (h (Subsingleton.elim t u)).elim) (by simp)
  have hTang (j : Fin 3) : (placedGridRoom T X.far).lower j ≤ (placedGridCore T X.far).lower j ∧
      (placedGridCore T X.far).upper j ≤ (placedGridRoom T X.far).upper j := by
    have ht := Int.natCast_nonneg T
    simp [placedGridCore, placedGridRoom]
    omega
  have hUcollar : U.finsetCells ⊆ (nativeDeliveryCollar before T X.far (s 2)).finsetCells := by
    intro x hx
    have hx' := (U.mem_finsetCells_iff x).mp hx
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
    intro j
    have hh := hx' j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at hh
      exact ⟨(hTang j).1.trans hh.1, hh.2.trans_le (hTang j).2⟩
  have hCut (x : Site 3) (hx : x ∈ U.finsetCells) : if s 2 then plane ≤ x 2 else x 2 < plane := by
    have h := (U.mem_finsetCells_iff x).mp hx 2
    cases hs : s 2 <;>
      simp [U, before, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd,
        HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hSep : Disjoint (enter ∪ U.finsetCells) V.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := (V.mem_finsetCells_iff x).mp hy 2
    have hh := (Finset.mem_union.mp hx).elim (hIn x) (hCut x)
    cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h hh <;> omega
  exact (C.union uCover (hClear.mono_right hUcollar)).union vCover hSep

/-- Every primitive of the actual native core is fat and periodic in
two transverse coordinates. Consequently its extrusion is positive up to
any sufficiently deep literal event height. -/
theorem TwoAxisCondition.exists_nativePathPrefix_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
      {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
      {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
      (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
      (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane start : ℤ) (i : Fin 4) (front : ℕ),
      axis ≠ 2 → D ≤ T → D ≤ pad → D ≤ f 1 → f 0 + D ≤ L 0 →
      D ≤ X.native.span → D ≤ turnMargin → M ∣ T → M ∣ wing → D ≤ front →
      let before := nativeBeforeLanding R (s 2) plane
      let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
      (D : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
      (if s 2 then (D : ℤ) ≤ plane - R.lower 2 else (D : ℤ) ≤ R.upper 2 - plane) →
      (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
      Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
      FiniteRegionTiling P (extrudedRegion i start front (X.nativePathCore R wing plane)) := by
  obtain ⟨D, hD, hFill⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  refine ⟨D, hD, ?_⟩
  intro M hM J _ banned T pad minSpan turnMargin extra F f L s axis cut X R wing plane start i front
    hAxis hT hPad hf hL hSpan hTurn hMT hMW hFront before enter hUD hLD hIn hClear
  exact hFill M hM _ (X.nativePathCoreCover R wing plane M D hAxis hT hPad hf hL hSpan hTurn hMT hMW
    hUD hLD hIn hClear) i start front hFront

end ContinuousRectangleTilings
