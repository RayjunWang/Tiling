import Theorems.RectangleTilingsNativeBranchGeometry

/-! Simultaneous literal path cores for both exits of a native box. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- A native F and G core use separate literal vertical tracks, then
separate private delivery labels and wide landing boxes at one cut. -/
theorem nativePathCore_pairwiseDisjoint {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) {T pad minSpan turnMargin extra : ℕ}
    (mode : OpenCornerExteriorMode) (F R : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (wing : ℕ) (plane : ℤ) (fat : ℕ)
    (hTpos : 0 < T) (hPad₂ : 2 ≤ pad) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hfL : f 0 + fat ≤ L 0) (hL : ∀ j, f j ≤ L j)
    (hAxis : Function.Injective axis) (hTag : ∀ j, mode.hasExit j ↔ ∃ t, axis t = j) :
    let anchor := openCornerAnchor F s
    let before := nativeBeforeLanding R (s 2) plane
    let N := (mode.nativeObstacle anchor s f L : Set (Site 3)) ∪
      {x | ∃ t, x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))}
    (∀ x ∈ N, if s 2 then plane ≤ x 2 else x 2 < plane) →
    (∀ t, Disjoint (nativeDeliveryCollar before T (X t).far (s 2)).cells N) →
    (Pairwise fun t u => ∃ j ≠ (2 : Fin 3), (X t).far j ≠ (X u).far j) →
    (Pairwise fun t u => (nativeLandingRoom R T wing (X t).far (s 2) plane).SeparatedBy
      (nativeLandingRoom R T wing (X u).far (s 2) plane) 1) →
    Pairwise fun t u => Disjoint ((X t).nativePathCore R wing plane) ((X u).nativePathCore R wing plane) := by
  intro anchor before N hBefore hSafe hPrivate hLand
  let A (t : I) := (X t).native.literalArmCore.finsetCells
  let Q (t : I) := (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t))
  let U (t : I) := nativeDeliveryColumn before T (X t).far (s 2)
  let V (t : I) := nativeLandingRoom R T wing (X t).far (s 2) plane
  have hMode := mode.nativeObstacle_eq_terminals_union_arms anchor s f L hL axis hTag
  have hAxis' (t : I) : axis t ≠ 2 :=
    OpenCornerExteriorMode.hasExit_ne_vertical ((hTag _).mpr ⟨t, rfl⟩)
  have hCore (t : I) : A t ⊆ (nativeExitArm anchor s f L (axis t)).finsetCells :=
    (((X t).literalArmShell fat (hAxis' t) hT hPad hf hfL).nested (Int.natCast_nonneg fat)).finsetCells_subset
  have hArm (t : I) : A t ⊆ mode.nativeObstacle anchor s f L := by
    intro x hx
    rw [hMode]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hCore t hx⟩)
  have hTrack (t : I) : Disjoint (Q t : Set (Site 3)) (mode.nativeObstacle anchor s f L : Set (Site 3)) := by
    obtain ⟨B, _, hFace, _, _, hNest, _, _, _⟩ :=
      (X t).native.exists_bentTrack_detourEnvelope (X t).far (openCornerTurnAxis (axis t))
        (openCornerTurnAxis_ne_vertical _).symm (hAxis' t).symm (openCornerTurnAxis_ne _) (X t).same hTpos
    exact (bentTrackEnvelope_disjoint_native mode anchor s f L hL (axis t) B hFace).mono_left hNest
  have hCols (t : I) : ((U t).finsetCells : Set (Site 3)) ⊆ (nativeDeliveryCollar before T (X t).far (s 2)).cells := by
    intro x hx j
    have hh := ((U t).mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · have ht := Int.natCast_nonneg T
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
      omega
  have hColBefore (t : I) (x : Site 3) (hx : x ∈ (U t).finsetCells) :
      if s 2 then plane ≤ x 2 else x 2 < plane := by
    have h := ((U t).mem_finsetCells_iff x).mp hx 2
    cases hs : s 2 <;>
      simp [U, before, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd,
        HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hLandAfter (t : I) (x : Site 3) (hx : x ∈ (V t).finsetCells) :
      ¬ (if s 2 then plane ≤ x 2 else x 2 < plane) := by
    have h := ((V t).mem_finsetCells_iff x).mp hx 2
    cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hRoomHeight (t : I) (x : Site 3) (hx : x ∈ Q t) :
      (placedGridRoom T (X t).native.site).lower 2 ≤ x 2 ∧ x 2 < (placedGridRoom T (X t).native.site).upper 2 := by
    have hj : (2 : Fin 3) ≠ openCornerTurnAxis (axis t) := (openCornerTurnAxis_ne_vertical _).symm
    have hs := (X t).same 2 hj
    simpa [placedGridRoom, hs] using
      ((X t).native.track_in_farRoom_height (X t).far (openCornerTurnAxis (axis t))
        (hAxis' t).symm hj hs hx)
  have hKind (t : I) : axis t = 0 ∨ axis t = 1 := by
    have h := hAxis' t
    generalize axis t = j at h ⊢
    fin_cases j <;> simp_all
  have hTrackSep (t u : I) (htu : t ≠ u) :
      (placedGridRoom T (X t).native.site).upper 2 + 2 ≤ (placedGridRoom T (X u).native.site).lower 2 ∨
      (placedGridRoom T (X u).native.site).upper 2 + 2 ≤ (placedGridRoom T (X t).native.site).lower 2 := by
    rcases hKind t with ht | ht <;> rcases hKind u with hu | hu
    · exact (htu (hAxis (ht.trans hu.symm))).elim
    · exact fixedApertureBentExit_vertical_separated (X t) (X u) ht hu hPad₂
    · exact (fixedApertureBentExit_vertical_separated (X u) (X t) hu ht hPad₂).symm
    · exact (htu (hAxis (ht.trans hu.symm))).elim
  intro t u htu
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x ∈ ((A t ∪ Q t) ∪ (U t).finsetCells) ∪ (V t).finsetCells at hx
  change x ∈ ((A u ∪ Q u) ∪ (U u).finsetCells) ∪ (V u).finsetCells at hy
  simp only [Finset.mem_union] at hx hy
  rcases hx with (((hx | hx) | hx) | hx) <;> rcases hy with (((hy | hy) | hy) | hy)
  · exact Finset.disjoint_left.mp (nativeExitArms_disjoint anchor s f L hL (hAxis' t) (hAxis' u) (hAxis.ne htu))
      (hCore t hx) (hCore u hy)
  · exact Set.disjoint_left.mp (hTrack u) hy (hArm t hx)
  · exact Set.disjoint_left.mp (hSafe u) (hCols u hy) (Or.inl (hArm t hx))
  · exact hLandAfter u x hy (hBefore x (Or.inl (hArm t hx)))
  · exact Set.disjoint_left.mp (hTrack t) hx (hArm u hy)
  · have ht := hRoomHeight t x hx
    have hu := hRoomHeight u x hy
    rcases hTrackSep t u htu with h | h <;> omega
  · exact Set.disjoint_left.mp (hSafe u) (hCols u hy) (Or.inr ⟨t, hx⟩)
  · exact hLandAfter u x hy (hBefore x (Or.inr ⟨t, hx⟩))
  · exact Set.disjoint_left.mp (hSafe t) (hCols t hx) (Or.inl (hArm u hy))
  · exact Set.disjoint_left.mp (hSafe t) (hCols t hx) (Or.inr ⟨u, hy⟩)
  · obtain ⟨j, hj, hdiff⟩ := hPrivate htu
    have ht := nativeDeliveryCollar_index hTpos (hCols t hx) j hj
    have hu := nativeDeliveryCollar_index hTpos (hCols u hy) j hj
    exact hdiff (ht.symm.trans hu)
  · exact hLandAfter u x hy (hColBefore t x hx)
  · exact hLandAfter t x hx (hBefore x (Or.inl (hArm u hy)))
  · exact hLandAfter t x hx (hBefore x (Or.inr ⟨u, hy⟩))
  · exact hLandAfter t x hx (hColBefore u x hy)
  · exact Finset.disjoint_left.mp ((hLand htu).disjoint_finsetCells (by norm_num)) hx hy

end ContinuousRectangleTilings
