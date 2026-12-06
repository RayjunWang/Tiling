import Theorems.RectangleTilingsBentExitFamily
import Theorems.RectangleTilingsPrismObstacleDetours

/-! Literal paths around staggered two-segment native exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

theorem StackedPhysicalExit.bentTrack_is_prism {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hQ : q 2 = E.site 2) :
    ∃ H : Set (Site 3),
      (∀ x z, Function.update x 2 z ∈ H ↔ x ∈ H) ∧
      (∀ x, x ∈ E.bentTrackCells q j ↔ x ∈ H ∧
        (placedGridRoom T E.site).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T E.site).upper 2) := by
  classical
  let boxes : Fin 4 → HalfOpenLatticeBox 3 :=
    ![E.outerLink, placedGridRoom T E.site, placedGridBend T E.site q j (s j) false, placedGridRoom T q]
  let U := Finset.univ.biUnion (fun k => (boxes k).finsetCells)
  have hWindow (k : Fin 4) :
      (boxes k).lower 2 = (placedGridRoom T E.site).lower 2 ∧
      (boxes k).upper 2 = (placedGridRoom T E.site).upper 2 := by
    obtain ⟨hLo, hHi, _, _⟩ := E.profile.transverse 2 hAxis
    fin_cases k
    · exact ⟨hLo.symm, hHi.symm⟩
    · exact ⟨rfl, rfl⟩
    · simp [boxes, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ]
    · simp [boxes, placedGridRoom, hQ]
  let H := {x : Site 3 | ∃ t ∈ (Finset.univ : Finset (Fin 4)), ∀ k ≠ (2 : Fin 3),
    (boxes t).lower k ≤ x k ∧ x k < (boxes t).upper k}
  obtain ⟨hInv, hU⟩ := prismUnion_exact (Finset.univ : Finset (Fin 4)) boxes 2
    ((placedGridRoom T E.site).lower 2) ((placedGridRoom T E.site).upper 2) (fun k _ => hWindow k)
  refine ⟨H, hInv, fun x => ?_⟩
  have hEq : U = E.bentTrackCells q j := by
    ext u
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, StackedPhysicalExit.bentTrackCells,
      Finset.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl (Or.inl (Or.inl hk))
      · exact Or.inl (Or.inl (Or.inr hk))
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
    · rintro (((hx | hx) | hx) | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
      · exact ⟨3, hx⟩
  rw [← hEq]
  exact hU x

/-- Remove one physical bent track. The literal obstacle touches its
local enclosure on its native face only. That face's incident sites
are already unavailable, such as when the native node was removed. -/
theorem StackedPhysicalExit.ambient_sdiff_bentTrack_connected {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hAxis : (2 : Fin 3) ≠ axis)
    (hJA : j ≠ axis) (hQ : q 2 = E.site 2) (hT : 0 < T)
    (B : HalfOpenLatticeBox 3) (hPositive : ∀ k, B.lower k < B.upper k)
    (ambient : Set (Site 3)) (hAmbient : RegionPathConnected WireGridAdjacent ambient) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    let lower := (placedGridRoom T E.site).lower 2
    let upper := (placedGridRoom T E.site).upper 2
    O ⊆ B.cells →
    B.lower 2 < lower → upper < B.upper 2 →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) →
    (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) →
    (B.cells \ O ⊆ ambient) →
    (∀ x y, y ∈ O → (if s axis then x axis = B.upper axis else x axis + 1 = B.lower axis) →
      (∀ k ≠ axis, x k = y k) → WireGridAdjacent x y → x ∉ ambient) →
    RegionPathConnected WireGridAdjacent (ambient \ O) := by
  intro O lower upper hNested hLo hHi hLower hUpper hCollar hTouch
  obtain ⟨H, hInv, hPrism⟩ := E.bentTrack_is_prism q j hAxis hJ hQ
  let Z := {x : Site 3 | x ∈ H ∧ lower ≤ x 2 ∧ x 2 < upper}
  have he : O = Z := Set.ext hPrism
  have hBand : lower < upper := by
    have ht : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    dsimp [lower, upper, placedGridRoom]
    omega
  have hVacant : B.lower ∉ H := by
    intro h
    let x := Function.update B.lower 2 lower
    have hx : x ∈ Z := ⟨(hInv _ _).mpr h, by simp [x], by simpa [x] using hBand⟩
    have hgap := hLower x (he.symm ▸ hx) j (Or.inl hJA)
    simp [x, Function.update_of_ne hJ.symm] at hgap
  rw [he]
  apply B.ambient_sdiff_prismObstacle_connected 2 lower upper H hInv hLo hHi hBand.le
    B.lower (fun k => ⟨le_rfl, hPositive k⟩) hVacant ambient hAmbient
  · change B.cells \ Z ⊆ ambient
    rwa [← he]
  · intro x hx y hy hAdj
    have hY : y ∈ O := he.symm ▸ hy.1
    rcases B.neighbour_mem_or_attachedFace axis (s axis) O hNested hLower hUpper hY hAdj with
      hIn | ⟨hFace, hEq⟩
    · exact hIn
    · exact False.elim (hTouch x y hY hFace hEq hAdj hx.1)

/-- At the entrance slice of a bent exit, only the original straight
link is present. The turn room and both later pieces lie strictly
beyond that plane along the original normal. -/
theorem StackedPhysicalExit.mem_outerLink_of_bentTrack_near
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hj : axis ≠ j) (hAlign : q axis = E.site axis)
    (hSpan : 0 < E.span) {y : Site 3} (hy : y ∈ E.bentTrackCells q j)
    (hNear : openCornerCoordinate (openCornerAnchor F s) s y axis = openCornerReach f L axis) :
    y ∈ E.outerLink.finsetCells := by
  let R := placedGridRoom T E.site
  have hFirst (h : R.lower axis ≤ y axis ∧ y axis < R.upper axis) : False := by
    change (placedGridRoom T E.site).lower axis ≤ y axis ∧ y axis < (placedGridRoom T E.site).upper axis at h
    have hP := E.profile.end_face
    have hPositive : (0 : ℤ) < E.span := Int.ofNat_lt.mpr hSpan
    cases hs : s axis <;>
      simp [openCornerCoordinate, openCornerGridExitLink, openCornerBox, hs] at hP hNear <;> omega
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hy
  rcases hy with ((hLink | hRoom) | hBend) | hFar
  · exact hLink
  · exact False.elim (hFirst ((R.mem_finsetCells_iff y).mp hRoom axis))
  · have hB := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff y).mp hBend axis
    have hR : R.lower axis ≤ y axis ∧ y axis < R.upper axis := by
      simpa [R, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB
    exact False.elim (hFirst hR)
  · have hR := ((placedGridRoom T q).mem_finsetCells_iff y).mp hFar axis
    exact False.elim (hFirst (by simpa [R, placedGridRoom, hAlign] using hR))

end ContinuousRectangleTilings
