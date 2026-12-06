import Theorems.RectangleTilingsNativeTrackAttachment

/-! Exact rectangular envelopes for the literal staggered exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

/-- The rectangular track envelope keeps the original entrance plane,
adds one padding unit elsewhere, and adds precisely one unit on each
side of the known vertical band. -/
theorem StackedPhysicalExit.exists_bentTrack_detourEnvelope
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hAxis : (2 : Fin 3) ≠ axis)
    (hJA : j ≠ axis) (hAlign : ∀ k ≠ j, q k = E.site k) (hT : 0 < T) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    ∃ B : HalfOpenLatticeBox 3,
      (∀ k, B.lower k < B.upper k) ∧
      (if s axis then B.upper axis else B.lower axis) =
        physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) ∧
      B.lower 2 = (placedGridRoom T E.site).lower 2 - 1 ∧
      B.upper 2 = (placedGridRoom T E.site).upper 2 + 1 ∧
      O ⊆ B.cells ∧
      (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) ∧
      (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) ∧
      ∀ C : HalfOpenLatticeBox 3,
        (∀ k, C.lower k + 1 ≤ (placedGridRoom T E.site).lower k ∧
          (placedGridRoom T E.site).upper k + 1 ≤ C.upper k) →
        (∀ k, C.lower k + 1 ≤ (placedGridRoom T q).lower k ∧
          (placedGridRoom T q).upper k + 1 ≤ C.upper k) →
        C.lower axis ≤ physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) →
        physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) ≤ C.upper axis →
        B.cells ⊆ C.cells := by
  intro O
  let A := placedGridRoom T E.site
  let C := placedGridRoom T q
  let inPlane := physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis)
  let B : HalfOpenLatticeBox 3 := ⟨
    fun k => if k = axis then (if s axis then A.lower axis - 1 else inPlane)
      else min (A.lower k) (C.lower k) - 1,
    fun k => if k = axis then (if s axis then inPlane else A.upper axis + 1)
      else max (A.upper k) (C.upper k) + 1⟩
  have hWide (k : Fin 3) : A.lower k < A.upper k := by
    have h : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    dsimp [A, placedGridRoom]
    omega
  have hSame (k : Fin 3) (hk : k ≠ j) : C.lower k = A.lower k ∧ C.upper k = A.upper k := by
    simp [A, C, placedGridRoom, hAlign k hk]
  have hNative (k : Fin 3) (hk : k ≠ axis) : E.outerLink.lower k = A.lower k ∧
      E.outerLink.upper k = A.upper k := by
    obtain ⟨hl, hu, _, _⟩ := E.profile.transverse k hk
    exact ⟨hl.symm, hu.symm⟩
  have hEndLow (hs : s axis = false) : inPlane ≤ A.lower axis := by
    have h := E.profile.end_face
    have hp : (0 : ℤ) ≤ E.span := Int.natCast_nonneg _
    simp [hs, A, inPlane, physicalChartCut, openCornerGridExitLink, openCornerBox] at h ⊢
    omega
  have hEndHigh (hs : s axis = true) : A.upper axis ≤ inPlane := by
    have h := E.profile.end_face
    have hp : (0 : ℤ) ≤ E.span := Int.natCast_nonneg _
    simp [hs, A, inPlane, physicalChartCut, openCornerGridExitLink, openCornerBox] at h ⊢
    omega
  have hNormal (y : Site 3) (hy : y ∈ O) :
      if s axis then A.lower axis ≤ y axis ∧ y axis < inPlane
      else inPlane ≤ y axis ∧ y axis < A.upper axis := by
    have hA (hn : A.lower axis ≤ y axis ∧ y axis < A.upper axis) :
        if s axis then A.lower axis ≤ y axis ∧ y axis < inPlane
        else inPlane ≤ y axis ∧ y axis < A.upper axis := by
      cases hs : s axis
      · exact ⟨(hEndLow hs).trans hn.1, hn.2⟩
      · exact ⟨hn.1, hn.2.trans_le (hEndHigh hs)⟩
    have hTail : C.lower axis = A.lower axis ∧ C.upper axis = A.upper axis := hSame axis hJA.symm
    simp only [O, Finset.mem_coe, bentTrackCells, Finset.mem_union] at hy
    rcases hy with ((h | h) | h) | h
    · have hw := (E.outerLink.mem_finsetCells_iff _).mp h axis
      have hp := E.profile.end_face
      have hwA := hWide axis
      cases hs : s axis <;>
        simp [StackedPhysicalExit.outerLink, A, inPlane, physicalChartCut, openCornerGridExitLink,
          openCornerBox, hs] at hw hp hwA ⊢ <;> omega
    · exact hA ((A.mem_finsetCells_iff _).mp h axis)
    · apply hA
      have hd := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff _).mp h axis
      simpa [A, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJA.symm] using hd
    · apply hA
      have hd := (C.mem_finsetCells_iff _).mp h axis
      rwa [hTail.1, hTail.2] at hd
  have hAcross (y : Site 3) (hy : y ∈ O) (k : Fin 3) (hk : k ≠ axis) :
      min (A.lower k) (C.lower k) ≤ y k ∧ y k < max (A.upper k) (C.upper k) := by
    have hA (h : A.lower k ≤ y k ∧ y k < A.upper k) :
        min (A.lower k) (C.lower k) ≤ y k ∧ y k < max (A.upper k) (C.upper k) :=
      ⟨(min_le_left _ _).trans h.1, h.2.trans_le (le_max_left _ _)⟩
    have hC (h : C.lower k ≤ y k ∧ y k < C.upper k) :
        min (A.lower k) (C.lower k) ≤ y k ∧ y k < max (A.upper k) (C.upper k) :=
      ⟨(min_le_right _ _).trans h.1, h.2.trans_le (le_max_right _ _)⟩
    simp only [O, Finset.mem_coe, bentTrackCells, Finset.mem_union] at hy
    rcases hy with ((h | h) | h) | h
    · apply hA
      have hv := (E.outerLink.mem_finsetCells_iff _).mp h k
      rwa [(hNative k hk).1, (hNative k hk).2] at hv
    · exact hA ((A.mem_finsetCells_iff _).mp h k)
    · have hd := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff _).mp h k
      by_cases he : k = j
      · subst k
        have hAw := (hWide j).le
        have hCw : C.lower j ≤ C.upper j := by
          have h : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
          dsimp [C, placedGridRoom]
          omega
        cases hs : s j
        · have hw : A.upper j ≤ y j ∧ y j < C.lower j := by
            simpa [A, C, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using hd
          exact ⟨(min_le_left _ _).trans (hAw.trans hw.1),
            hw.2.trans_le (hCw.trans (le_max_right _ _))⟩
        · have hw : C.upper j ≤ y j ∧ y j < A.lower j := by
            simpa [A, C, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using hd
          exact ⟨(min_le_right _ _).trans (hCw.trans hw.1),
            hw.2.trans_le (hAw.trans (le_max_left _ _))⟩
      · exact hA (by simpa [A, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hd)
    · exact hC ((C.mem_finsetCells_iff _).mp h k)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = axis
    · subst k
      cases hs : s axis
      · simp [B, hs]
        have he := hEndLow hs
        have ha := hWide axis
        omega
      · simp [B, hs]
        have he := hEndHigh hs
        have ha := hWide axis
        omega
    · simp only [B, if_neg hk]
      have ha := hWide k
      have hl := min_le_left (A.lower k) (C.lower k)
      have hu := le_max_left (A.upper k) (C.upper k)
      omega
  · cases hs : s axis <;> simp [B, inPlane, hs]
  · simp [B, A, hAxis, (hSame 2 hJ).1]
  · simp [B, A, hAxis, (hSame 2 hJ).2]
  · intro y hy k
    by_cases hk : k = axis
    · subst k
      have h := hNormal y hy
      cases hs : s axis <;> simp [B, hs] at h ⊢ <;> omega
    · have h := hAcross y hy k hk
      simp [B, hk]
      omega
  · intro y hy k hk
    rcases hk with hne | hs
    · have h := hAcross y hy k hne
      simp [B, hne]
      omega
    · by_cases hk : k = axis
      · subst k
        have h := hNormal y hy
        simp [B, hs] at h ⊢
        omega
      · have h := hAcross y hy k hk
        simp [B, hk]
        omega
  · intro y hy k hk
    rcases hk with hne | hs
    · have h := hAcross y hy k hne
      simp [B, hne]
      omega
    · by_cases hk : k = axis
      · subst k
        have h := hNormal y hy
        simp [B, hs] at h ⊢
        omega
      · have h := hAcross y hy k hk
        simp [B, hk]
        omega
  · intro Cparent hNear hFar hCutLo hCutHi x hx k
    have ha : Cparent.lower k + 1 ≤ A.lower k ∧ A.upper k + 1 ≤ Cparent.upper k := hNear k
    have hb : Cparent.lower k + 1 ≤ C.lower k ∧ C.upper k + 1 ≤ Cparent.upper k := hFar k
    have hh := hx k
    by_cases hk : k = axis
    · subst k
      change Cparent.lower axis ≤ inPlane at hCutLo
      change inPlane ≤ Cparent.upper axis at hCutHi
      cases hs : s axis <;> simp [B, hs] at hh <;> omega
    · simp only [B, if_neg hk] at hh
      constructor
      · have he := le_min ha.1 hb.1
        omega
      · have he : max (A.upper k) (C.upper k) ≤ Cparent.upper k - 1 := max_le (by omega) (by omega)
        omega

/-- The literal entrance plane separates a track envelope from the
entire original mixed node, including the parked part. -/
theorem bentTrackEnvelope_disjoint_native
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (axis : Fin 3) (B : HalfOpenLatticeBox 3)
    (hFace : (if s axis then B.upper axis else B.lower axis) =
      physicalChartCut a s axis (openCornerReach f L axis)) :
    Disjoint B.cells (mode.nativeObstacle a s f L : Set (Site 3)) := by
  apply Set.disjoint_left.mpr
  intro x hx hn
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have h := mode.nativeObstacle_subset_full a s f L hL hn
  have hm : x ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp h).elim (fun hy => hF hy) (fun hy => hG hy)
  have hi := (mem_openCornerBox a s 0 (fun j => (openCornerReach f L j : ℤ)) x).mp hm axis
  have hxA := hx axis
  cases hs : s axis <;> simp [openCornerCoordinate, physicalChartCut, hs] at hi hFace <;> omega

/-- The unit envelopes of two F/G tracks fit in their separate vertical
slots, even when their horizontal projections intersect. -/
theorem bentTrackEnvelopes_disjoint_of_vertical_slots
    {T m₀ m₁ extra fat : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool}
    (E₀ : StackedPhysicalExit T m₀ extra F f L s 0)
    (E₁ : StackedPhysicalExit T m₁ extra F f L s 1)
    (B₀ B₁ : HalfOpenLatticeBox 3)
    (h₀l : B₀.lower 2 = (placedGridRoom T E₀.site).lower 2 - 1)
    (h₀u : B₀.upper 2 = (placedGridRoom T E₀.site).upper 2 + 1)
    (h₁l : B₁.lower 2 = (placedGridRoom T E₁.site).lower 2 - 1)
    (h₁u : B₁.upper 2 = (placedGridRoom T E₁.site).upper 2 + 1)
    (hFat : 2 ≤ fat)
    (hF : E₀.offset 2 < openCornerNativeOffset T fat 0 2 + 4 * T)
    (hG : openCornerNativeOffset T fat 1 2 ≤ E₁.offset 2) :
    Disjoint B₀.cells B₁.cells := by
  have hg : (E₀.offset 2 : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (E₁.offset 2 : ℤ) := by
    exact_mod_cast fixedAperture_nativeVerticalBands_separated T fat _ _ hF hG
  have ha : (2 : ℤ) ≤ fat := Int.ofNat_le.mpr hFat
  have hW : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  obtain ⟨l₀, u₀, _, _⟩ := E₀.profile.transverse 2 (by decide)
  obtain ⟨l₁, u₁, _, _⟩ := E₁.profile.transverse 2 (by decide)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx2 := hx 2
  have hy2 := hy 2
  cases hs : s 2
  · have u₀' : (placedGridRoom T E₀.site).upper 2 =
        openCornerAnchor F s 2 + (E₀.offset 2 : ℤ) + 3 * (T : ℤ) := by
      simpa [openCornerGridExitLink, openCornerBox, hs, hW, add_assoc] using u₀
    have l₁' : (placedGridRoom T E₁.site).lower 2 = openCornerAnchor F s 2 + (E₁.offset 2 : ℤ) := by
      simpa [openCornerGridExitLink, openCornerBox, hs] using l₁
    omega
  · have l₀' : (placedGridRoom T E₀.site).lower 2 =
        openCornerAnchor F s 2 - ((E₀.offset 2 : ℤ) + 3 * (T : ℤ)) := by
      simpa [openCornerGridExitLink, openCornerBox, hs, hW] using l₀
    have u₁' : (placedGridRoom T E₁.site).upper 2 = openCornerAnchor F s 2 - (E₁.offset 2 : ℤ) := by
      simpa [openCornerGridExitLink, openCornerBox, hs] using u₁
    omega

/-- If each actual physical track's envelope lies in the enclosing
chart and the envelopes are disjoint, the connected mixed native
exterior remains connected after removing every bent track. -/
theorem localOpenCorner_bentTrackExterior_connected
    {I : Type} [Fintype I] (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3)
    (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (T minSpan extra : ℕ)
    (lo hi : Site 3) (hT : 0 < T) (hSpan : 0 < minSpan)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (axis : I → Fin 3) (hAxis : ∀ t, mode.hasExit (axis t))
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t))
    (far : I → Site 3)
    (hFar : ∀ t j, j ≠ openCornerTurnAxis (axis t) → far t j = (E t).site j)
    (B : I → HalfOpenLatticeBox 3)
    (hPos : ∀ t k, (B t).lower k < (B t).upper k)
    (hFaces : ∀ t, (if s (axis t) then (B t).upper (axis t) else (B t).lower (axis t)) =
      physicalChartCut (openCornerAnchor F s) s (axis t) (openCornerReach f L (axis t)))
    (hLows : ∀ t, (B t).lower 2 < (placedGridRoom T (E t).site).lower 2)
    (hHighs : ∀ t, (placedGridRoom T (E t).site).upper 2 < (B t).upper 2)
    (hSep : Pairwise (fun a b => Disjoint (B a).cells (B b).cells)) :
    let A := openCornerBox (openCornerAnchor F s) s lo hi
    let obs (t : I) := ((E t).bentTrackCells (far t) (openCornerTurnAxis (axis t)) : Set (Site 3))
    (∀ t, (B t).cells ⊆ A.cells) →
    (∀ t, obs t ⊆ (B t).cells) →
    (∀ t y, y ∈ obs t → ∀ k, (k ≠ axis t ∨ s (axis t) = true) → (B t).lower k < y k) →
    (∀ t y, y ∈ obs t → ∀ k, (k ≠ axis t ∨ s (axis t) = false) → y k + 1 < (B t).upper k) →
    RegionPathConnected WireGridAdjacent
      (A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ obs t})) := by
  classical
  intro A obs hBox hTrack hNear hFarMargin
  let N := (mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3))
  let ambient := A.cells \ N
  have hAmbient : RegionPathConnected WireGridAdjacent ambient := by
    have h := localOpenCornerExitExterior_connected mode (openCornerAnchor F s) s f L T 1 lo hi
      ∅ (fun _ _ => 0) hL hf (by decide) (by omega) hLo hHi (by simp) (by simp)
    simpa [ambient, N, A] using h
  have hNode (t : I) : Disjoint (B t).cells N :=
    bentTrackEnvelope_disjoint_native mode (openCornerAnchor F s) s f L hL (axis t) (B t) (hFaces t)
  have build (J : Finset I) :
      RegionPathConnected WireGridAdjacent (ambient \ {x | ∃ t ∈ J, x ∈ obs t}) := by
    induction J using Finset.induction_on with
    | empty => simpa using hAmbient
    | @insert t J ht ih =>
      let previous := ambient \ {x | ∃ u ∈ J, x ∈ obs u}
      have hMiss : Disjoint previous N := by
        apply Set.disjoint_left.mpr
        exact fun _ hx hn => hx.1.2 hn
      have hx : previous \ obs t = ambient \ {x | ∃ u ∈ insert t J, x ∈ obs u} := by
        ext x
        simp only [previous, Set.mem_diff, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx, hJ⟩, ht'⟩
          refine ⟨hx, ?_⟩
          rintro ⟨u, rfl | hu, hw⟩
          · exact ht' hw
          · exact hJ ⟨u, hu, hw⟩
        · rintro ⟨hx, hn⟩
          exact ⟨⟨hx, fun ⟨u, hu, h⟩ => hn ⟨u, Or.inr hu, h⟩⟩, fun h => hn ⟨t, Or.inl rfl, h⟩⟩
      rw [← hx]
      apply (E t).ambient_sdiff_attachedBentTrack_connected (far t) (openCornerTurnAxis (axis t))
        (openCornerTurnAxis_ne_vertical _).symm (openCornerTurnAxis_ne _) (hFar t)
        (hSpan.trans_le (E t).span_min) hT mode (hAxis t) hL hf (B t) (hPos t) (hFaces t)
        previous ih hMiss (hTrack t) (hLows t) (hHighs t) (hNear t) (hFarMargin t)
      intro x hx
      refine ⟨⟨hBox t hx.1, fun h => Set.disjoint_left.mp (hNode t) hx.1 h⟩, ?_⟩
      rintro ⟨u, hu, hw⟩
      have htu : t ≠ u := by
        intro he
        subst u
        exact ht hu
      exact Set.disjoint_left.mp (hSep htu) hx.1 (hTrack u hw)
  have hFinal : (ambient \ {x | ∃ t ∈ (Finset.univ : Finset I), x ∈ obs t}) =
      A.cells \ (N ∪ {x | ∃ t, x ∈ obs t}) := by
    ext x
    simp only [ambient, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_univ, true_and]
    tauto
  exact hFinal ▸ build Finset.univ

end ContinuousRectangleTilings
