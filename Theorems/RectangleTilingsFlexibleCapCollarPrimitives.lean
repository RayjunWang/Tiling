import Theorems.RectangleTilingsCapCollarPrimitives

/-! Positive collars with individual periodic widths on each face. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

/-- Choose the baselines before the joint cap-family colouring. Any
outlet in the selected baseline neighborhood stays the prescribed
distance from the physical column. -/
theorem exists_stationaryCollar_flexibleFaceBaselines (M : ℕ+) (outer inner : HalfOpenLatticeBox 3)
    (selected : Fin 3 → Bool) (f : Fin 3 × Bool) (radius space W : ℤ)
    (hR : 0 ≤ radius) (hSpace : 0 ≤ space)
    (hInner : ∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j)
    (hGap : ∀ j b, let a := annularGridInterval outer inner j (some b)
      a.2 - a.1 = 0 ∨ W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1)
    (hFaces : ∀ j, (j, selected j) ∈ availableFaces outer inner)
    (hFace : f ∈ availableFaces outer inner)
    (hWide : space + 2 * radius + (M : ℤ) < W) :
    let B := facePatch outer inner selected f
    B.lower f.1 < B.upper f.1 ∧ (M : ℤ) ∣ B.upper f.1 - B.lower f.1 ∧
    ∃ base : Site 3,
      (∀ j ≠ f.1, B.lower j + radius ≤ base j ∧ base j + radius < B.upper j ∧
        (M : ℤ) ∣ base j - B.lower j) ∧
      ∀ (Q : HalfOpenLatticeBox 3),
        (∀ j ≠ f.1, base j ≤ Q.lower j ∧ Q.upper j ≤ base j + radius) →
        Q.SeparatedBy inner space := by
  intro B
  let edge := nextAxis f.1
  have hEdge : edge ≠ f.1 := nextAxis_ne f.1
  have hCollar (g : Fin 3 × Bool) (hg : g ∈ availableFaces outer inner) :
      let a := annularGridInterval outer inner g.1 (some g.2)
      W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1 := by
    have hPos := (Finset.mem_filter.mp hg).2
    exact (hGap g.1 g.2).resolve_left (by omega)
  obtain ⟨hLo, hHi⟩ := facePatch_support outer inner selected f
  have hNormal : W ≤ B.upper f.1 - B.lower f.1 ∧ (M : ℤ) ∣ B.upper f.1 - B.lower f.1 := by
    change W ≤ (facePatch outer inner selected f).upper f.1 - (facePatch outer inner selected f).lower f.1 ∧
      (M : ℤ) ∣ (facePatch outer inner selected f).upper f.1 - (facePatch outer inner selected f).lower f.1
    rw [hLo, hHi]
    exact hCollar f hFace
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hEdgeLo : B.lower edge = if selected edge then inner.lower edge else outer.lower edge := by
    simp [B, edge, facePatch, HalfOpenLatticeBox.axisSlab]
  have hEdgeHi : B.upper edge = if selected edge then outer.upper edge else inner.upper edge := by
    simp [B, edge, facePatch, HalfOpenLatticeBox.axisSlab]
  have hOther (j : Fin 3) (hj : j ≠ f.1) (he : j ≠ edge) :
      B.lower j = inner.lower j ∧ B.upper j = inner.upper j := by
    simp [B, facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode,
      annularGridInterval, Function.update_of_ne hj, Function.update_of_ne he, edge] at *
  let span := inner.upper edge - inner.lower edge
  let near := roundUpMultiple (M : ℕ) radius
  let far := roundUpMultiple (M : ℕ) (span + space + radius)
  have hNear : (M : ℤ) ∣ near ∧ radius ≤ near ∧ near < radius + (M : ℤ) :=
    roundUpMultiple_spec M.pos radius
  have hFar : (M : ℤ) ∣ far ∧ span + space + radius ≤ far ∧ far < span + space + radius + (M : ℤ) :=
    roundUpMultiple_spec M.pos (span + space + radius)
  let offset (j : Fin 3) := if j = edge ∧ selected edge then far else near
  let base (j : Fin 3) := B.lower j + offset j
  have hSpan : 0 ≤ span := by
    have h := hInner edge
    unfold span
    omega
  have hEdgeWidth := (hCollar (edge, selected edge) (hFaces edge)).1
  refine ⟨by omega, hNormal.2, base, ?_, ?_⟩
  · intro j hj
    change B.lower j + radius ≤ B.lower j + offset j ∧
      B.lower j + offset j + radius < B.upper j ∧ (M : ℤ) ∣ B.lower j + offset j - B.lower j
    rw [add_sub_cancel_left]
    by_cases he : j = edge
    · subst j
      cases h : selected edge
      · have hW : W ≤ inner.lower edge - outer.lower edge := by
          simpa only [h, annularGridInterval] using hEdgeWidth
        simp only [offset, eq_self, true_and, h, Bool.false_eq_true, if_false]
        simp only [h, Bool.false_eq_true, if_false] at hEdgeLo hEdgeHi
        have h := hInner edge
        exact ⟨by omega, by omega, hNear.1⟩
      · have hW : W ≤ outer.upper edge - inner.upper edge := by
          simpa only [h, annularGridInterval] using hEdgeWidth
        simp only [offset, eq_self, true_and, h, if_true]
        simp only [h, if_true] at hEdgeLo hEdgeHi
        have hSpan' : span = inner.upper edge - inner.lower edge := rfl
        exact ⟨by omega, by omega, hFar.1⟩
    · simp only [offset, he, false_and, if_false]
      obtain ⟨hl, hu⟩ := hOther j hj he
      have h := hInner j
      exact ⟨by omega, by omega, hNear.1⟩
  · intro Q hQ
    have h := hQ edge hEdge
    change B.lower edge + offset edge ≤ Q.lower edge ∧
      Q.upper edge ≤ B.lower edge + offset edge + radius at h
    use edge
    cases hSelected : selected edge
    · left
      have hW : W ≤ inner.lower edge - outer.lower edge := by
        simpa only [hSelected, annularGridInterval] using hEdgeWidth
      simp only [offset, eq_self, true_and, hSelected, Bool.false_eq_true, if_false] at h
      simp only [hSelected, Bool.false_eq_true, if_false] at hEdgeLo
      omega
    · right
      simp only [offset, eq_self, true_and, hSelected, if_true] at h
      simp only [hSelected, if_true] at hEdgeLo
      have hSpan' : span = inner.upper edge - inner.lower edge := rfl
      omega

end ContinuousRectangleTilings.StationaryColumnCollar

namespace ContinuousRectangleTilings.StationaryColumnCollar

open ProjectedArray

theorem exists_rawFlexibleCapCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1) →
      (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      cutoff ≤ height →
      let faces := availableFaces outer inner
      let shell := outer.finsetCells \ inner.finsetCells
      ∃ (selected : Fin 3 → Bool) (base : ↥faces → Site 3) (direct : Finset (Site 3)),
        let patch (f : ↥faces) := facePatch outer inner selected f.val
        let faceCells := Finset.univ.biUnion fun f => (patch f).finsetCells
        (∀ j, (j, selected j) ∈ faces) ∧ faces.card ≤ 6 ∧
        (∀ f, let n := f.val.1
          (patch f).lower n < (patch f).upper n ∧
          (M : ℤ) ∣ (patch f).upper n - (patch f).lower n ∧
          (∀ j ≠ n, (patch f).lower j + radius ≤ base f j ∧ base f j + radius < (patch f).upper j ∧
            (M : ℤ) ∣ base f j - (patch f).lower j) ∧
          ∀ Q : HalfOpenLatticeBox 3,
            (∀ j ≠ n, base f j ≤ Q.lower j ∧ Q.upper j ≤ base f j + radius) →
            Q.SeparatedBy inner space) ∧
        Pairwise (fun f g => Disjoint (patch f).finsetCells (patch g).finsetCells) ∧
        Disjoint faceCells direct ∧ faceCells ∪ direct = shell ∧
        FiniteRegionTiling P (extrudedRegion movie start height direct) ∧
        finiteRegionCharge (periodPalette M) shell = 0 := by
  classical
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvailable hSpace hWide hW hHeight
    faces shell
  choose selected hSelected using hAvailable
  let patch (f : Fin 3 × Bool) := facePatch outer inner selected f
  let U := unassignedCells outer inner selected
  let Cbox (c : Fin 3 → Option Bool) := annularGridCell outer inner c
  let fullOther (c : Fin 3 → Option Bool) := extrudedRegion movie start height (Cbox c).finsetCells
  let direct := U.biUnion fun c => (Cbox c).finsetCells
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hInnerPos (j : Fin 3) : inner.lower j < inner.upper j := by
    have h := hInner j
    omega
  have hLay := collar_partition hNested hInnerPos selected hSelected
  have hRaw (f : ↥faces) := exists_stationaryCollar_flexibleFaceBaselines M outer inner selected f.val
    radius space W hR hSpace hInner hGap hSelected f.property hWide
  have hN (f : ↥faces) := And.intro (hRaw f).1 (hRaw f).2.1
  have hData (f : ↥faces) := (hRaw f).2.2
  choose base hBase using hData
  have hFaceCells : (Finset.univ : Finset ↥faces).biUnion (fun f => (patch f.val).finsetCells) =
      faces.biUnion (fun f => (patch f).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨f, _, hu⟩
      exact ⟨f.val, f.property, hu⟩
    · rintro ⟨f, hf, hu⟩
      exact ⟨⟨f, hf⟩, Finset.mem_univ _, hu⟩
  have hPair : Pairwise (fun f g : ↥faces => Disjoint (patch f.val).finsetCells (patch g.val).finsetCells) := by
    intro f g hne
    exact hLay.1 f.property g.property (fun h => hne (Subtype.ext h))

  have hLowerSupport (c : Fin 3 → Option Bool) (hc : c ∈ U) (j : Fin 3) (hj : c j ≠ none) :
      W ≤ (Cbox c).upper j - (Cbox c).lower j ∧ (M : ℤ) ∣ (Cbox c).upper j - (Cbox c).lower j := by
    have hv := ((mem_annularGridChoices _ _ _).mp ((Finset.mem_sdiff.mp hc).1)).1 j
    cases hCode : c j with
    | none => exact (hj hCode).elim
    | some b =>
      have hw := hGap j b
      change W ≤ (annularGridInterval outer inner j (c j)).2 - (annularGridInterval outer inner j (c j)).1 ∧ (M : ℤ) ∣ (annularGridInterval outer inner j (c j)).2 - (annularGridInterval outer inner j (c j)).1
      rw [hCode]
      exact hw.resolve_left (by
        change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2 at hv
        rw [hCode] at hv
        omega)
  have hOtherWidth (c : Fin 3 → Option Bool) (hc : c ∈ U) (j : Fin 3) :
      (cutoff : ℤ) ≤ (Cbox c).upper j - (Cbox c).lower j := by
    cases hCode : c j with
    | none => simpa [Cbox, annularGridCell, hCode, annularGridInterval] using hCut j
    | some b =>
      exact hW.trans (hLowerSupport c hc j (by simp [hCode])).1
  have hDOther (c : Fin 3 → Option Bool) (hc : c ∈ U) : FiniteRegionTiling P (fullOther c) := by
    obtain ⟨i, j, hij, hi, hj⟩ := unassignedCell_two_directions hc
    rw [show fullOther c = extrudedRegion movie start height (Cbox c).finsetCells from rfl, extrudedRegion_box]
    apply fill _ ?_ ⟨movie.succAbove i, movie.succAbove j, (by exact fun h => hij (Fin.succAbove_right_injective h)), ?_, ?_⟩
    · intro k
      obtain rfl | ⟨t, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
      · rw [extrudedBox_normal_upper, extrudedBox_normal_lower, add_sub_cancel_left]
        exact Int.ofNat_le.mpr hHeight
      · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
        exact hOtherWidth c hc t
    · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact (hLowerSupport c hc i hi).2
    · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact (hLowerSupport c hc j hj).2
  have hDirect : FiniteRegionTiling P (extrudedRegion movie start height direct) := by
    change FiniteRegionTiling P (extrudedRegion movie start height (U.biUnion fun c => (Cbox c).finsetCells))
    rw [extrudedRegion_biUnion]
    exact FiniteRegionTiling.biUnion U fullOther
      (fun _ hc _ hd hne => extrudedRegion_disjoint _ _ _ (hLay.2.1 hc hd hne)) hDOther
  have charge (B : HalfOpenLatticeBox 3) (j : Fin 3) (hP : (M : ℤ) ∣ B.upper j - B.lower j) :
      finiteRegionCharge (periodPalette M) B.finsetCells = 0 := by
    by_cases hO : ∀ j, B.lower j ≤ B.upper j
    · exact (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
        (periodPalette_side_dvd M) B hO j hP
    · push Not at hO
      obtain ⟨k, hk⟩ := hO
      have he : B.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hp := (B.mem_finsetCells_iff u).mp hu k
        omega
      simp [he, finiteRegionCharge]
  have hFZero : finiteRegionCharge (periodPalette M) (faces.biUnion fun f => (patch f).finsetCells) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hLay.1]
    apply Finset.sum_eq_zero
    intro f hf
    exact charge (patch f) f.1 (hN ⟨f, hf⟩).2
  have hDZero : finiteRegionCharge (periodPalette M) direct = 0 := by
    unfold finiteRegionCharge direct
    rw [Finset.sum_biUnion hLay.2.1]
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨i, _, _, hi, _⟩ := unassignedCell_two_directions hc
    apply charge (Cbox c) i
    exact (hLowerSupport c hc i hi).2
  refine ⟨selected, base, direct, hSelected, availableFaces_card_le _ _, ?_, hPair, ?_, ?_, hDirect, ?_⟩
  · intro f
    exact ⟨(hN f).1, (hN f).2, (hBase f).1, (hBase f).2⟩
  · rw [hFaceCells]
    exact hLay.2.2.1
  · rw [hFaceCells]
    exact hLay.2.2.2
  · change finiteRegionCharge (periodPalette M) (outer.finsetCells \ inner.finsetCells) = 0
    rw [← hLay.2.2.2, finiteRegionCharge_union _ _ _ hLay.2.2.1, hFZero, hDZero, add_zero]

end ContinuousRectangleTilings.StationaryColumnCollar

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_flexibleCapCollarPrimitives_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ W ≤ a.2 - a.1 ∧ (M : ℤ) ∣ a.2 - a.1) →
      (∀ j, ∃ b : Bool, (j, b) ∈ StationaryColumnCollar.availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      cutoff ≤ height →
      Nonempty (CapCollarPrimitives P M movie start height radius space outer inner) := by
  classical
  obtain ⟨cutoff, build⟩ := StationaryColumnCollar.exists_rawFlexibleCapCollar_four hP M hM radius hR
  refine ⟨cutoff, ?_⟩
  intro outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hHeight
  obtain ⟨selected, labels, direct, _, hCount, hRaw, hDis, hDirectDis, hCover, hTile, hZero⟩ :=
    build outer inner W space movie start height hNested hCut hInner hGap hAvail hSpace hW hWC hHeight
  let faces := StationaryColumnCollar.availableFaces outer inner
  let index : Fin faces.card ≃ ↥faces := faces.equivFin.symm
  let patch (p : Fin faces.card) := StationaryColumnCollar.facePatch outer inner selected (index p).val
  let portBase := fun p => labels (index p)
  have hEq : (Finset.univ : Finset (Fin faces.card)).biUnion (fun p => (patch p).finsetCells) =
      (Finset.univ : Finset ↥faces).biUnion
        (fun f => (StationaryColumnCollar.facePatch outer inner selected f.val).finsetCells) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨index p, hp⟩, fun ⟨f, hf⟩ => ⟨index.symm f, by simpa [patch] using hf⟩⟩
  exact ⟨{
    count := faces.card
    count_le := hCount
    box := patch
    normal := fun p => (index p).val.1
    side := fun p => (index p).val.2
    side_available := fun p => (index p).property
    normal_bounds := fun p => StationaryColumnCollar.facePatch_support outer inner selected (index p).val
    baseline := portBase
    normal_pos := fun p => (hRaw (index p)).1
    periodic := fun p => (hRaw (index p)).2.1
    baselines := fun p => (hRaw (index p)).2.2.1
    clear := fun p => (hRaw (index p)).2.2.2
    disjoint := fun _ _ h => hDis (fun he => h (index.injective he))
    direct := direct
    directDisjoint := hEq.symm ▸ hDirectDis
    cover := hEq.symm ▸ hCover
    positive := hTile
    charge := hZero }⟩

end ContinuousRectangleTilings

