import Theorems.RectangleTilingsStationaryColumnCollar
import Theorems.RectangleTilingsAuxiliaryExportWindows
import Theorems.RectangleTilingsReflectedOuterCap
import Theorems.RectangleTilingsPositiveFootprintPlacement

/-! Compile stationary physical collars with a private source extension. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_uniform_twoPeriodicBoxTiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ ((M : ℕ) : ℤ) ∣ B.upper i - B.lower i ∧
        ((M : ℕ) : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells := by
  classical
  have hAxes : ∀ i j : Fin 4, i ≠ j → ∃ p q : Fin 4, p ≠ q ∧
      ∀ k : Fin 4, k ≠ p → k ≠ q → k = i ∨ k = j := by decide
  have hLocal (t : Fin 4 × Fin 4) : ∃ C : ℕ, t.1 ≠ t.2 →
      ∀ B : HalfOpenLatticeBox 4, (C : ℤ) ≤ B.upper t.1 - B.lower t.1 →
      (C : ℤ) ≤ B.upper t.2 - B.lower t.2 → (∀ k, B.lower k ≤ B.upper k) →
      (∀ R ∈ P, ∀ k ≠ t.1, k ≠ t.2 → (R k : ℤ) ∣ B.upper k - B.lower k) → FiniteRegionTiling P B.finsetCells := by
    by_cases ht : t.1 = t.2
    · exact ⟨0, fun hh => (hh ht).elim⟩
    · obtain ⟨C, hC⟩ := hP.exists_twoAxisBandTiling_threshold ht
      exact ⟨C, fun _ => hC⟩
  let bound (t : Fin 4 × Fin 4) := (hLocal t).choose
  refine ⟨Finset.univ.sup bound, fun M hM B hB ⟨i, j, hne, hi, hj⟩ => ?_⟩
  obtain ⟨p, q, hpq, hRest⟩ := hAxes i j hne
  have hb : (bound (p, q) : ℤ) ≤ (Finset.univ.sup bound : ℕ) :=
    Int.ofNat_le.mpr (Finset.le_sup (f := bound) (Finset.mem_univ (p, q)))
  apply (hLocal (p, q)).choose_spec hpq B (hb.trans (hB p)) (hb.trans (hB q))
    (fun k => sub_nonneg.mp ((Int.natCast_nonneg _).trans (hB k)))
  intro R hR k hp hq
  rcases hRest k hp hq with rfl | rfl
  · exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans hi
  · exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans hj

theorem exists_twoPeriodicBoxTiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ ((M : ℕ) : ℤ) ∣ B.upper i - B.lower i ∧
        ((M : ℕ) : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells := by
  obtain ⟨C, solve⟩ := exists_uniform_twoPeriodicBoxTiling_threshold_four hP
  exact ⟨C, solve M hM⟩

namespace StationaryColumnCollar

private theorem facePatch_extension (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool)
    (f : Fin 3 × Bool) :
    let j := nextAxis f.1
    (facePatch outer inner selected f).lower j = (if selected j then inner.lower j else outer.lower j) ∧
    (facePatch outer inner selected f).upper j = (if selected j then outer.upper j else inner.upper j) := by
  simp [facePatch, HalfOpenLatticeBox.axisSlab]

private theorem facePatch_other_axis (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool)
    (f : Fin 3 × Bool) (j : Fin 3) (hFace : j ≠ f.1) (hEdge : j ≠ nextAxis f.1) :
    (facePatch outer inner selected f).lower j = inner.lower j ∧
    (facePatch outer inner selected f).upper j = inner.upper j := by
  simp [facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode,
    annularGridInterval, Function.update_of_ne hFace, Function.update_of_ne hEdge]

private theorem exists_facePatch_export_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool)
      (f : Fin 3 × Bool) (S W : ℕ) (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer → (∀ j, ((3 * C + 2 * (M : ℕ) : ℕ) : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j b, let w := annularGridInterval outer inner j (some b)
        w.2 - w.1 = 0 ∨ w.2 - w.1 = (W : ℤ)) →
      (∀ j, (j, selected j) ∈ availableFaces outer inner) → f ∈ availableFaces outer inner →
      S + 3 * C + 2 * (M : ℕ) ≤ W → (M : ℕ) ∣ W → 2 * C + (M : ℕ) ≤ height →
      ∃ Q : HalfOpenLatticeBox 4,
        let B := facePatch outer inner selected f
        let support := movie.succAbove f.1
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower f.1 ∧ Q.upper support = B.upper f.1 ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ support, (C : ℤ) ≤ Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j < (C : ℤ) + (M : ℤ)) ∧
        Q.SeparatedBy (extrudedBox movie start height inner) (S : ℤ) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) := by
  obtain ⟨C, hC, fill⟩ := hP.exists_primitiveExportAtWindow_four M hM
  refine ⟨C, hC, ?_⟩
  intro outer inner selected f S W movie start height hNested hInner hWidth hSelected hFace hW hPeriod hTime
  let B := facePatch outer inner selected f
  let j₀ := nextAxis f.1
  have hJ : j₀ ≠ f.1 := nextAxis_ne _
  have hW' : (S : ℤ) + 3 * (C : ℤ) + 2 * (M : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  have hInner' (j : Fin 3) : 3 * (C : ℤ) + 2 * (M : ℤ) ≤ inner.upper j - inner.lower j := by
    exact_mod_cast hInner j
  have hCollar (f : Fin 3 × Bool) (hf : f ∈ availableFaces outer inner) :
      (annularGridInterval outer inner f.1 (some f.2)).2 -
        (annularGridInterval outer inner f.1 (some f.2)).1 = (W : ℤ) := by
    have hp := (Finset.mem_filter.mp hf).2
    have hw := hWidth f.1 f.2
    exact hw.resolve_left (by omega)
  obtain ⟨hBLo, hBHi⟩ := facePatch_support outer inner selected f
  have hNormal : B.upper f.1 - B.lower f.1 = (W : ℤ) := by
    change (facePatch outer inner selected f).upper f.1 - (facePatch outer inner selected f).lower f.1 = _
    rw [hBLo, hBHi]
    exact hCollar f hFace
  have hNormalPos : B.lower f.1 ≤ B.upper f.1 := by omega
  have hNormalPeriod : (M : ℤ) ∣ B.upper f.1 - B.lower f.1 := by
    rw [hNormal]
    exact_mod_cast hPeriod
  let first := roundUpMultiple M (C : ℤ)
  let distance := inner.upper j₀ - inner.lower j₀
  let far := roundUpMultiple M (distance + (S : ℤ) + (C : ℤ))
  let gap (j : Fin 3) := if j = j₀ then (if selected j₀ then far else first) else first
  have hFirst := roundUpMultiple_spec M.pos (C : ℤ)
  have hFar := roundUpMultiple_spec M.pos (distance + (S : ℤ) + (C : ℤ))
  have hFirst' : (M : ℤ) ∣ first ∧ (C : ℤ) ≤ first ∧ first < (C : ℤ) + (M : ℤ) := hFirst
  have hFar' : (M : ℤ) ∣ far ∧ distance + (S : ℤ) + (C : ℤ) ≤ far ∧
      far < distance + (S : ℤ) + (C : ℤ) + (M : ℤ) := hFar
  have hGap (j : Fin 3) (hj : j ≠ f.1) : (C : ℤ) ≤ gap j ∧ (M : ℤ) ∣ gap j ∧
      gap j + 2 * (C : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j := by
    by_cases he : j = j₀
    · subst j
      obtain ⟨hl, hu⟩ := facePatch_extension outer inner selected f
      change B.lower j₀ = (if selected j₀ then inner.lower j₀ else outer.lower j₀) at hl
      change B.upper j₀ = (if selected j₀ then outer.upper j₀ else inner.upper j₀) at hu
      have hw := hCollar (j₀, selected j₀) (hSelected j₀)
      have hD : distance = inner.upper j₀ - inner.lower j₀ := rfl
      have hPhys := hInner' j₀
      cases hS : selected j₀
      · have hw' : inner.lower j₀ - outer.lower j₀ = (W : ℤ) := by
          simpa only [hS, annularGridInterval] using hw
        have he : B.upper j₀ - B.lower j₀ = distance + (W : ℤ) := by
          simp only [hS, Bool.false_eq_true, if_false] at hl hu
          change _ - _ = _
          have hl' : B.lower j₀ = outer.lower j₀ := hl
          have hu' : B.upper j₀ = inner.upper j₀ := hu
          omega
        simp only [gap, if_pos rfl, hS, Bool.false_eq_true, if_false]
        exact ⟨hFirst'.2.1, hFirst'.1, by omega⟩
      · have hw' : outer.upper j₀ - inner.upper j₀ = (W : ℤ) := by
          simpa only [hS, annularGridInterval] using hw
        have he : B.upper j₀ - B.lower j₀ = distance + (W : ℤ) := by
          simp only [hS, if_true] at hl hu
          have hl' : B.lower j₀ = inner.lower j₀ := hl
          have hu' : B.upper j₀ = outer.upper j₀ := hu
          omega
        simp only [gap, if_pos rfl, hS, if_true]
        exact ⟨by omega, hFar'.1, by omega⟩
    · have hB := facePatch_other_axis outer inner selected f j hj he
      have hw := hInner' j
      have hEqLo : B.lower j = inner.lower j := hB.1
      have hEqHi : B.upper j = inner.upper j := hB.2
      simp only [gap, if_neg he]
      exact ⟨hFirst'.2.1, hFirst'.1, by omega⟩
  obtain ⟨Q, hLo, hHi, hTop, hOut, hSize, hInside, hTile, _⟩ :=
    fill B f.1 movie start height gap hNormalPos hNormalPeriod hTime hGap
  refine ⟨Q, hLo, hHi, hTop, hSize, ⟨movie.succAbove j₀, ?_⟩, hInside, hTile⟩
  have hPortW := (hSize (movie.succAbove j₀) (fun he => hJ (Fin.succAbove_right_injective he))).2
  have hPos := hOut j₀ hJ
  obtain ⟨hl, _⟩ := facePatch_extension outer inner selected f
  change B.lower j₀ = (if selected j₀ then inner.lower j₀ else outer.lower j₀) at hl
  have hEdgeW := hCollar (j₀, selected j₀) (hSelected j₀)
  cases hS : selected j₀
  · left
    rw [extrudedBox_transverse_lower]
    have hA : B.lower j₀ = outer.lower j₀ := by simpa only [hS, Bool.false_eq_true, if_false] using hl
    have hW : inner.lower j₀ - outer.lower j₀ = (W : ℤ) := by
      simpa only [hS, annularGridInterval] using hEdgeW
    rw [hA] at hPos
    simp only [gap, if_pos rfl, hS, Bool.false_eq_true, if_false] at hPos
    omega
  · right
    rw [extrudedBox_transverse_upper]
    have hA : B.lower j₀ = inner.lower j₀ := by simpa only [hS, if_true] using hl
    rw [hA] at hPos
    simp only [gap, if_pos rfl, hS, if_true] at hPos
    have hd : distance = inner.upper j₀ - inner.lower j₀ := rfl
    omega

end StationaryColumnCollar

open StationaryColumnCollar ProjectedArray

/-- Fill the literal collar of a stationary physical column at arbitrary
fat height. At most six exports remain. Every output window lies on its
assigned edge extension, separated from the physical column by `S`. -/
theorem TwoAxisCondition.exists_stationaryCollarUpperExports_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ S : ℕ, ∃ W : ℕ, 0 < W ∧ (M : ℕ) ∣ W ∧ S ≤ W ∧
      ∀ (outer inner : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height : ℕ),
      minimum ≤ height → inner.IsNestedIn outer →
      (∀ j, (minimum : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j b, let w := annularGridInterval outer inner j (some b)
        w.2 - w.1 = 0 ∨ w.2 - w.1 = (W : ℤ)) →
      (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces outer inner) →
      let faces := availableFaces outer inner
      let shell := outer.finsetCells \ inner.finsetCells
      ∃ ports : ↥faces → HalfOpenLatticeBox 4,
        let full := extrudedRegion movie start height shell
        let omitted := Finset.univ.biUnion (fun f => (ports f).finsetCells)
        faces.card ≤ 6 ∧
        (∀ f, let support := movie.succAbove f.val.1
          let w := annularGridInterval outer inner f.val.1 (some f.val.2)
          (ports f).lower support = w.1 ∧ (ports f).upper support = w.2 ∧
          (ports f).upper support - (ports f).lower support = (W : ℤ) ∧
          (ports f).upper movie = start + (height : ℤ) ∧
          (∀ j ≠ support, 0 < (ports f).upper j - (ports f).lower j ∧
            (ports f).upper j - (ports f).lower j ≤ (minimum : ℤ)) ∧
          (ports f).SeparatedBy (extrudedBox movie start height inner) (S : ℤ)) ∧
        Pairwise (fun f g => Disjoint (ports f).finsetCells (ports g).finsetCells) ∧
        omitted ⊆ full ∧ FiniteRegionTiling P (full \ omitted) ∧
        finiteRegionCharge (periodPalette M) shell = 0 := by
  classical
  obtain ⟨C, hC, fillFace⟩ := exists_facePatch_export_four hP M hM
  obtain ⟨D, fillOther⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  let minimum := D + 3 * C + 2 * (M : ℕ)
  have hMin : 0 < minimum := by dsimp only [minimum]; omega
  refine ⟨minimum, hMin, fun S => ?_⟩
  let W := (S + minimum + 1) * (M : ℕ)
  have hSizeW : S + minimum + 1 ≤ W := by
    simpa [W] using Nat.mul_le_mul_left (S + minimum + 1) M.pos
  have hW : 0 < W := by omega
  have hWPeriod : (M : ℕ) ∣ W := dvd_mul_left _ _
  refine ⟨W, hW, hWPeriod, (by omega), ?_⟩
  intro outer inner movie start height hTime hNested hInner hGap hAvailable faces shell
  choose selected hSelected using hAvailable
  have hPhysical (j : Fin 3) : inner.lower j < inner.upper j := by
    have h := hInner j
    omega
  have hLay := collar_partition hNested hPhysical selected hSelected
  let patch (f : Fin 3 × Bool) := facePatch outer inner selected f
  let U := unassignedCells outer inner selected
  let Cbox (c : Fin 3 → Option Bool) := annularGridCell outer inner c
  have hSupport (f : ↥faces) : (patch f.val).upper f.val.1 - (patch f.val).lower f.val.1 = (W : ℤ) := by
    have hf := (Finset.mem_filter.mp f.property).2
    have h := hGap f.val.1 f.val.2
    obtain ⟨hl, hu⟩ := facePatch_support outer inner selected f.val
    change (facePatch outer inner selected f.val).upper _ - (facePatch outer inner selected f.val).lower _ = _
    rw [hl, hu]
    exact h.resolve_left (by omega)
  have hChoose (f : ↥faces) := fillFace outer inner selected f.val S W movie start height hNested
    (fun j => (Int.ofNat_le.mpr (show 3 * C + 2 * (M : ℕ) ≤ minimum by dsimp only [minimum]; omega)).trans (hInner j))
    hGap hSelected f.property (by dsimp only [minimum] at hSizeW; omega) hWPeriod
    (by dsimp only [minimum] at hTime; omega)
  choose ports hPorts using hChoose
  let fullFace (f : ↥faces) := extrudedRegion movie start height (patch f.val).finsetCells
  let fullOther (c : Fin 3 → Option Bool) := extrudedRegion movie start height (Cbox c).finsetCells
  let faceCells := Finset.univ.biUnion fullFace
  let otherCells := U.biUnion fullOther
  let omitted := Finset.univ.biUnion (fun f => (ports f).finsetCells)
  have hFullFace : faceCells = extrudedRegion movie start height (faces.biUnion fun f => (patch f).finsetCells) := by
    rw [extrudedRegion_biUnion]
    ext v
    constructor
    · intro hv
      obtain ⟨f, _, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨f.val, f.property, hv⟩
    · intro hv
      obtain ⟨f, hf, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hv⟩
  have hFullOther : otherCells = extrudedRegion movie start height (U.biUnion fun c => (Cbox c).finsetCells) :=
    (extrudedRegion_biUnion movie start height U (fun c => (Cbox c).finsetCells)).symm
  have hFullDisj : Disjoint faceCells otherCells := by
    rw [hFullFace, hFullOther]
    exact extrudedRegion_disjoint _ _ _ hLay.2.2.1
  have hShellEq : (faces.biUnion fun f => (patch f).finsetCells) ∪
      (U.biUnion fun c => (Cbox c).finsetCells) = shell := hLay.2.2.2
  have hFull : faceCells ∪ otherCells = extrudedRegion movie start height shell := by
    rw [hFullFace, hFullOther, ← hShellEq]
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  have hFD : ((Finset.univ : Finset ↥faces) : Set ↥faces).PairwiseDisjoint fullFace := by
    intro f _ g _ hne
    exact extrudedRegion_disjoint _ _ _ (hLay.1 f.property g.property (fun h => hne (Subtype.ext h)))
  have hLowerSupport (c : Fin 3 → Option Bool) (hc : c ∈ U) (j : Fin 3) (hj : c j ≠ none) :
      (Cbox c).upper j - (Cbox c).lower j = (W : ℤ) := by
    have hv := ((mem_annularGridChoices _ _ _).mp ((Finset.mem_sdiff.mp hc).1)).1 j
    cases hCode : c j with
    | none => exact (hj hCode).elim
    | some b =>
      have hw := hGap j b
      change (annularGridInterval outer inner j (c j)).2 - (annularGridInterval outer inner j (c j)).1 = _
      rw [hCode]
      exact hw.resolve_left (by
        change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2 at hv
        rw [hCode] at hv
        omega)
  have hOtherWidth (c : Fin 3 → Option Bool) (hc : c ∈ U) (j : Fin 3) :
      (D : ℤ) ≤ (Cbox c).upper j - (Cbox c).lower j := by
    cases hCode : c j with
    | none =>
      have hd := (Int.ofNat_le.mpr (show D ≤ minimum by dsimp only [minimum]; omega)).trans (hInner j)
      simpa [Cbox, annularGridCell, hCode, annularGridInterval] using hd
    | some b =>
      rw [hLowerSupport c hc j (by simp [hCode])]
      exact Int.ofNat_le.mpr (by dsimp only [minimum] at hSizeW; omega)
  have hDOther (c : Fin 3 → Option Bool) (hc : c ∈ U) : FiniteRegionTiling P (fullOther c) := by
    obtain ⟨i, j, hij, hi, hj⟩ := unassignedCell_two_directions hc
    rw [show fullOther c = extrudedRegion movie start height (Cbox c).finsetCells from rfl, extrudedRegion_box]
    apply fillOther _ ?_ ⟨movie.succAbove i, movie.succAbove j, (by exact fun h => hij (Fin.succAbove_right_injective h)), ?_, ?_⟩
    · intro k
      obtain rfl | ⟨t, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
      · rw [extrudedBox_normal_upper, extrudedBox_normal_lower, add_sub_cancel_left]
        exact Int.ofNat_le.mpr (by dsimp only [minimum] at hTime; omega)
      · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
        exact hOtherWidth c hc t
    · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower, hLowerSupport c hc i hi]
      exact_mod_cast hWPeriod
    · rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower, hLowerSupport c hc j hj]
      exact_mod_cast hWPeriod
  have hOTile : FiniteRegionTiling P otherCells := FiniteRegionTiling.biUnion U fullOther
    (fun _ hc _ hd hne => extrudedRegion_disjoint _ _ _ (hLay.2.1 hc hd hne)) hDOther
  obtain ⟨hSub, hPortDisj, hFTile, _⟩ := networkPrefix_disjointExportUnion Finset.univ fullFace
    (fun f => (ports f).finsetCells) hFD (fun f _ => (hPorts f).2.2.2.2.2.1)
    (fun f _ => (hPorts f).2.2.2.2.2.2)
  have hTile : FiniteRegionTiling P (extrudedRegion movie start height shell \ omitted) := by
    have hParts : (faceCells \ omitted) ∪ otherCells = extrudedRegion movie start height shell \ omitted := by
      rw [← hFull]
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have hn : u ∈ otherCells → u ∉ omitted := fun hO hM => Finset.disjoint_left.mp hFullDisj (hSub hM) hO
      tauto
    rw [← hParts]
    exact hFTile.union hOTile (hFullDisj.mono_left Finset.sdiff_subset)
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
  have hFCharge : finiteRegionCharge (periodPalette M) (faces.biUnion fun f => (patch f).finsetCells) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hLay.1]
    apply Finset.sum_eq_zero
    intro f hf
    change finiteRegionCharge (periodPalette M) (patch f).finsetCells = 0
    apply charge (patch f) f.1
    rw [hSupport ⟨f, hf⟩]
    exact_mod_cast hWPeriod
  have hOCharge : finiteRegionCharge (periodPalette M) (U.biUnion fun c => (Cbox c).finsetCells) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hLay.2.1]
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨i, _, _, hi, _⟩ := unassignedCell_two_directions hc
    change finiteRegionCharge (periodPalette M) (Cbox c).finsetCells = 0
    apply charge (Cbox c) i
    rw [hLowerSupport c hc i hi]
    exact_mod_cast hWPeriod
  refine ⟨ports, availableFaces_card_le outer inner, ?_,
    (fun f g hne => hPortDisj (Finset.mem_univ f) (Finset.mem_univ g) hne), ?_, hTile, ?_⟩
  · intro f
    obtain ⟨hl, hu, ht, hw, hs, _, _⟩ := hPorts f
    obtain ⟨hl', hu'⟩ := facePatch_support outer inner selected f.val
    refine ⟨hl.trans hl', hu.trans hu', ?_, ht, ?_, hs⟩
    · rw [hl, hu]
      exact hSupport f
    · intro j hj
      have h := hw j hj
      have hPos : (0 : ℤ) < C := by exact_mod_cast hC
      have hWidth : (C : ℤ) + (M : ℤ) ≤ (minimum : ℤ) := by
        exact_mod_cast (show C + (M : ℕ) ≤ minimum by dsimp only [minimum]; omega)
      exact ⟨hPos.trans_le h.1, h.2.le.trans hWidth⟩
  · rw [← hFull]
    exact hSub.trans Finset.subset_union_left
  · rw [← hShellEq, finiteRegionCharge_union _ _ _ hLay.2.2.1, hFCharge, hOCharge, add_zero]

end ContinuousRectangleTilings
