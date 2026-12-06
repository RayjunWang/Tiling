import Theorems.RectangleTilingsMarkedCapAuxiliaryCover
import Theorems.RectangleTilingsCapRoomTemplate
import Theorems.RectangleTilingsCapShoulderStretch
import Theorems.RectangleTilingsRunFragmentSeparation
import Theorems.RectangleTilingsColumnCollarPlacement

/-! Select the cap primitive count before the late physical shoulder width. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical BigOperators

private def capShoulderBox (R : HalfOpenLatticeBox 3) (w : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨fun j => R.lower j - (w : ℤ), fun j => R.upper j + (w : ℤ)⟩

private theorem capShoulder_periodCharge (M : ℕ+) (R : HalfOpenLatticeBox 3)
    (hR : ∀ j, R.lower j ≤ R.upper j) :
    finiteRegionCharge (periodPalette M) (capShoulderBox R (M : ℕ)).finsetCells =
      finiteRegionCharge (periodPalette M) R.finsetCells := by
  let O := capShoulderBox R (M : ℕ)
  have hOrd (j : Fin 3) : O.lower j ≤ O.upper j := by
    have h := hR j
    have hM := Int.natCast_nonneg (M : ℕ)
    change R.lower j - (M : ℤ) ≤ R.upper j + (M : ℤ)
    omega
  have hPhase (j : Fin 3) : O.lower j ≡ R.lower j [ZMOD (M : ℤ)] := by
    change R.lower j - (M : ℤ) ≡ R.lower j [ZMOD (M : ℤ)]
    simpa only [sub_zero] using (Int.ModEq.refl (R.lower j)).sub (Int.modEq_zero_iff_dvd.mpr (dvd_refl (M : ℤ)))
  have hLength (j : Fin 3) : Nat.ModEq (M : ℕ) (latticeBoxSideLengths O j) (latticeBoxSideLengths R j) := by
    apply Int.natCast_modEq_iff.mp
    change (((O.upper j - O.lower j).toNat : ℕ) : ℤ) ≡ (((R.upper j - R.lower j).toNat : ℕ) : ℤ) [ZMOD (M : ℤ)]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hOrd j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hR j))]
    have hu : O.upper j ≡ R.upper j [ZMOD (M : ℤ)] := by
      change R.upper j + (M : ℤ) ≡ R.upper j [ZMOD (M : ℤ)]
      simpa only [add_zero] using (Int.ModEq.refl (R.upper j)).add (Int.modEq_zero_iff_dvd.mpr (dvd_refl (M : ℤ)))
    exact hu.sub (hPhase j)
  have h := (periodPalette_twoAxisCondition M).finiteRegionCharge_eq_of_box_modEq_three (M : ℕ)
    (periodPalette_side_dvd M) O.lower R.lower (latticeBoxSideLengths O) (latticeBoxSideLengths R) hPhase hLength
  rwa [runGeometryBox_sideLengths_eq O hOrd, runGeometryBox_sideLengths_eq R hR] at h

/-- Only a bounded compressed template is tiled. Each late shoulder uses up
periodic stretch inside its own tiny template lane, leaving the exact chart
and marked arrays unchanged at all the relevant faces. -/
theorem TwoAxisCondition.exists_countedCapRoom_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) (width : ℕ) (hWidth : 0 < width) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale ≥ minimum, Nat.ModEq (M : ℕ) scale 1 →
    ∀ oldCount chartCount : ℕ, ∃ K fat limit : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ W ≥ (M : ℕ), (M : ℕ) ∣ W → ∃ roomFloor : ℕ,
    ∀ {ι : Type} (base : HalfOpenLatticeBox 3) (I : Finset ι) (E : ι → HalfOpenLatticeBox 3),
    let V := base.finsetCells \ I.biUnion fun p => (E p).finsetCells
    I.card ≤ oldCount → (∀ p ∈ I, (E p).IsNestedIn base) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
    ∀ (chart : ExteriorFatChart fat V) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3) (height : ℕ),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    ∃ n ≤ K, ∃ a : Fin n → Atom P,
    let box := fun p => arrayFootprint movie (a p) scale
    let outer := fun p => ambientColumnCollar room (box p) W
    (∀ p, (a p).height = height) ∧
    (∀ p j, room.lower j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ room.upper j) ∧
    Pairwise (fun p q => (box p).SeparatedBy (box q) ((2 * W + arrayGap : ℕ) : ℤ)) ∧
    ∃ H : AuxiliaryBasePrimitiveCover M width limit (V \ Finset.univ.biUnion (fun p => (outer p).finsetCells)),
      0 < H.count ∧ ∀ p j, (width : ℤ) ≤ (H.box p).upper j - (H.box p).lower j := by
  obtain ⟨minimum, hMinimum, compiler⟩ := exists_uniform_markedCapAuxiliaryCover M width
  refine ⟨minimum, hMinimum, ?_⟩
  intro scale hScale hPhase oldCount chartCount
  obtain ⟨K, select⟩ := exists_uniform_outerCapArrays_diagonal_in_room M movie hM oldCount
  let smallBound := scale * (M : ℕ) + 2 * (M : ℕ)
  obtain ⟨fat, clear, limit, hFat, build⟩ := compiler chartCount K smallBound
  refine ⟨K, fat, limit, hFat, ?_⟩
  intro arrayGap W hW hPeriod
  let earlyGap := 2 * (M : ℕ) + clear + arrayGap + 1
  let keep := max fat (footprintPackingWidth (M : ℕ) scale earlyGap K)
  let N := 2 * chartCount + (oldCount + oldCount + 2)
  let expansion := 2 * K * (W - (M : ℕ))
  let roomFloor := capRoomTemplateWidth (M : ℕ) keep N expansion
  refine ⟨roomFloor, ?_⟩
  intro ι base I E V hCount hNest hApart hZero chart mark room height hChart hRoom hSize
  obtain ⟨cuts, hCutsCard, hCells, _⟩ := chart.exists_markedCutAtlas (fun _ => 0)
    (fun _ => Fin.elim0) chartCount 0 hChart (fun _ => le_rfl)
  let levels (j : Fin 3) := cuts j ∪ (I.image (fun p => (E p).lower j) ∪ I.image (fun p => (E p).upper j)) ∪
    ({base.lower j, base.upper j} : Finset ℤ)
  have hLevels (j : Fin 3) : (levels j).card ≤ N := by
    have h0 := hCutsCard j
    have h1 := Finset.card_image_le (s := I) (f := fun p => (E p).lower j)
    have h2 := Finset.card_image_le (s := I) (f := fun p => (E p).upper j)
    have h3 := Finset.card_union_le (I.image (fun p => (E p).lower j)) (I.image (fun p => (E p).upper j))
    have h4 := Finset.card_union_le (cuts j) (I.image (fun p => (E p).lower j) ∪ I.image (fun p => (E p).upper j))
    have h5 : ({base.lower j, base.upper j} : Finset ℤ).card ≤ 2 :=
      (Finset.card_insert_le (a := base.lower j) (s := {base.upper j})).trans (by simp)
    have h6 := Finset.card_union_le (cuts j ∪ (I.image (fun p => (E p).lower j) ∪ I.image (fun p => (E p).upper j)))
      ({base.lower j, base.upper j} : Finset ℤ)
    change (levels j).card ≤ _ at h6
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    dsimp only [N]
    omega
  obtain ⟨low, high, C, hSelection, hCompSize, hCutFree, hRead, hExtra⟩ :=
    exists_capRoomTemplate M keep N expansion (hFat.trans_le (le_max_left _ _)) levels hLevels room hSize
  let L (j : Fin 3) := insert (low j) (insert (high j) (levels j))
  let oldCut (j : Fin 3) {u : ℤ} (hu : u ∈ levels j) : u ∈ L j :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hCellLevel (v : Fin chart.count) : UsesCuts levels (chart.cell v) := by
    intro j
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (hCells v j).1),
      Finset.mem_union_left _ (Finset.mem_union_left _ (hCells v j).2)⟩
  have hCellCuts (v : Fin chart.count) : UsesCuts L (chart.cell v) := fun j =>
    ⟨oldCut j (hCellLevel v j).1, oldCut j (hCellLevel v j).2⟩
  have hBCut : UsesCuts L base := fun j => ⟨oldCut j (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
    oldCut j (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have hECut (p : ι) (hp : p ∈ I) : UsesCuts L (E p) := fun j =>
    ⟨oldCut j (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p => (E p).lower j) hp)))),
     oldCut j (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p => (E p).upper j) hp))))⟩
  let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
  let comp := compressCutBox C selected
  have hSCut : UsesCuts L selected := fun _ =>
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let compressed := Finset.univ.biUnion fun v => (compressCutBox C (chart.cell v)).finsetCells
  let chart' : ExteriorFatChart fat compressed := chart.compressCuts C (Int.ofNat_lt.mpr hFat)
    (Int.ofNat_le.mpr (le_max_left _ _)) hCellCuts
  let base' := compressCutBox C base
  let old' (p : ι) := compressCutBox C (E p)
  let V' := base'.finsetCells \ I.biUnion fun p => (old' p).finsetCells
  let f (j : Fin 3) := (C j).stretch
  have hf : ∀ j, StrictMono (f j) := fun j => (C j).mono
  have hRead' (j : Fin 3) : f j (comp.lower j) = low j ∧ f j (comp.upper j) = high j := hRead j
  have hv' : stretchRegion f V' = V := by
    dsimp only [V', base', old', V]
    rw [stretchRegion_sdiff f hf, stretch_compressed_cutFamily C I E hECut,
      stretchRegion_box f hf, stretched_compressCutBox C base hBCut]
  have hChart' : compressed = V' := by
    have hEq : stretchRegion f compressed = stretchRegion f V' := by
      rw [hv']
      exact chart.stretch_compressed_chart C hCellCuts
    exact Finset.Subset.antisymm ((stretchRegion_subset_iff f hf _ _).mp hEq.le)
      ((stretchRegion_subset_iff f hf _ _).mp hEq.ge)
  have hNest' (p : ι) (hp : p ∈ I) : (old' p).IsNestedIn base' :=
    compressCutBox_nested C (hECut p hp) hBCut (hNest p hp)
  have hPair' : (I : Set ι).PairwiseDisjoint fun p => (old' p).finsetCells := by
    intro p hp q hq hne
    apply (stretchRegion_disjoint_iff f hf _ _).mp
    rw [stretchRegion_box f hf, stretchRegion_box f hf, stretched_compressCutBox C _ (hECut p hp),
      stretched_compressCutBox C _ (hECut q hq)]
    exact hApart hp hq hne
  have hDiv (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hBaseOrd (j : Fin 3) : base.lower j ≤ base.upper j := by
    let u := (chart.cell mark).lower
    have hu : u ∈ (chart.cell mark).finsetCells := ((chart.cell mark).mem_finsetCells_iff u).mpr fun k =>
      ⟨le_rfl, lt_of_sub_pos ((Int.ofNat_lt.mpr hFat).trans_le (chart.width mark k))⟩
    have hb := (base.mem_finsetCells_iff u).mp (Finset.sdiff_subset (chart.cell_subset mark hu)) j
    exact hb.1.trans hb.2.le
  have hZ' : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V' = 0 := by
    change finiteRegionCharge _ (base'.finsetCells \ I.biUnion (fun p => (old' p).finsetCells)) = 0
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr fun p hp => (hNest' p hp).finsetCells_subset),
      finiteRegionCharge_compressCutBox_eq C (hP.deleteAxisPalette movie) hDiv hBCut hBaseOrd,
      finiteRegionCharge_compressed_cutFamily_eq C (hP.deleteAxisPalette movie) hDiv I E hECut
        (fun p hp j => (hNest p hp j).2.1) hApart,
      ← finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr fun p hp => (hNest p hp).finsetCells_subset)]
    exact hZero
  have hCompNest : comp.IsNestedIn (chart'.cell mark) :=
    compressCutBox_nested C hSCut (hCellCuts mark) (fun j => ⟨(hRoom j).1.trans (hSelection j).1,
      (hSelection j).2.1, (hSelection j).2.2.trans (hRoom j).2.2⟩)
  have hCompSub : comp.finsetCells ⊆ V' := hCompNest.finsetCells_subset.trans (hChart' ▸ chart'.cell_subset mark)
  have hPack (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale earlyGap K : ℤ) ≤ comp.upper j - comp.lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hCompSize j)
  obtain ⟨n, hn, a, hHeight, hInset, hOrder, hCharge⟩ :=
    select base' I old' hCount hNest' hPair' hZ' scale earlyGap height comp hPhase hPack hCompSub
  let B (p : Fin n) := arrayFootprint movie (a p) scale
  let O (p : Fin n) := capShoulderBox (B p) (M : ℕ)
  have hBoxWidth (p : Fin n) (j : Fin 3) :
      (scale : ℤ) ≤ (B p).upper j - (B p).lower j ∧ (B p).upper j - (B p).lower j ≤ ((scale * (M : ℕ) : ℕ) : ℤ) := by
    have hS := (deleteAxisBox movie (a p).tile.val j).pos
    have hT := Nat.le_of_dvd M.pos (hM _ (a p).tile.property (movie.succAbove j))
    change (scale : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j - (arrayFootprint movie (a p) scale).lower j ∧
      _ ≤ ((scale * (M : ℕ) : ℕ) : ℤ)
    rw [arrayFootprint_width]
    exact ⟨Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hS), Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hT)⟩
  have hP0 (p : Fin n) (j : Fin 3) : (B p).lower j < (B p).upper j :=
    lt_of_sub_pos ((Int.ofNat_lt.mpr (hMinimum.trans_le hScale)).trans_le (hBoxWidth p j).1)
  have hGap (j : Fin 3) (p : Fin n) : comp.lower j + (clear : ℤ) ≤ (O p).lower j ∧
      (O p).upper j + (clear : ℤ) ≤ comp.upper j := by
    obtain ⟨hl, hu⟩ := hInset p j
    change comp.lower j + (earlyGap : ℤ) ≤ (B p).lower j at hl
    change (B p).upper j + (earlyGap : ℤ) ≤ comp.upper j at hu
    have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
    have hM' := Int.natCast_nonneg (M : ℕ)
    have ha := Int.natCast_nonneg arrayGap
    change _ ≤ (B p).lower j - (M : ℤ) ∧ (B p).upper j + (M : ℤ) + (clear : ℤ) ≤ _
    exact ⟨by omega, by omega⟩
  have hNear (p : Fin n) : (O p).IsNestedIn comp := by
    intro k
    obtain ⟨hl, hu⟩ := hGap k p
    have hc := Int.natCast_nonneg clear
    have hM' := Int.natCast_nonneg (M : ℕ)
    have hp := hP0 p k
    change comp.lower k + (clear : ℤ) ≤ (B p).lower k - (M : ℤ) at hl
    change (B p).upper k + (M : ℤ) + (clear : ℤ) ≤ comp.upper k at hu
    change comp.lower k ≤ (B p).lower k - (M : ℤ) ∧
      (B p).lower k - (M : ℤ) ≤ (B p).upper k + (M : ℤ) ∧
      (B p).upper k + (M : ℤ) ≤ comp.upper k
    exact ⟨by omega, by omega, by omega⟩
  have hOPair : Pairwise fun p q => (O p).SeparatedBy (O q) (clear : ℤ) := by
    have ordered (p q : Fin n) (hpq : p.val < q.val) : (O p).upper 0 + (clear : ℤ) ≤ (O q).lower 0 := by
      have ho := hOrder p q hpq 0
      have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
      have ha := Int.natCast_nonneg arrayGap
      change (B p).upper 0 + (earlyGap : ℤ) ≤ (B q).lower 0 at ho
      change (B p).upper 0 + (M : ℤ) + (clear : ℤ) ≤ (B q).lower 0 - (M : ℤ)
      omega
    intro p q hpq
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with h | h
    · exact ⟨0, Or.inl (ordered p q h)⟩
    · exact ⟨0, Or.inr (ordered q p h)⟩
  have hSmallSize (p : Fin n) (j : Fin 3) : (minimum : ℤ) ≤ (O p).upper j - (O p).lower j ∧
      (O p).upper j - (O p).lower j ≤ (smallBound : ℤ) := by
    have hw := hBoxWidth p j
    have hs := Int.ofNat_le.mpr hScale
    have hm := Int.natCast_nonneg (M : ℕ)
    change _ ≤ ((B p).upper j + (M : ℤ)) - ((B p).lower j - (M : ℤ)) ∧
      ((B p).upper j + (M : ℤ)) - ((B p).lower j - (M : ℤ)) ≤ _
    dsimp only [smallBound]
    push_cast
    exact ⟨by omega, by omega⟩
  have hNeutral : finiteRegionCharge (periodPalette M) (compressed \ Finset.univ.biUnion (fun p => (O p).finsetCells)) = 0 := by
    have hSub : (Finset.univ.biUnion fun p => (O p).finsetCells) ⊆ compressed :=
      Finset.biUnion_subset.mpr fun p _ => ((hNear p).finsetCells_subset.trans hCompNest.finsetCells_subset).trans
        (chart'.cell_subset mark)
    have hDisO : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun p => (O p).finsetCells) :=
      fun _ _ _ _ h => (hOPair h).disjoint_finsetCells (Int.natCast_nonneg clear)
    have hDisB : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun p => (B p).finsetCells) := by
      intro p _ q _ hn
      apply (hDisO (Set.mem_univ _) (Set.mem_univ _) hn).mono
      · exact (show (B p).IsNestedIn (O p) from fun j => by
          have hp := hP0 p j; have hm := Int.natCast_nonneg (M : ℕ)
          change (B p).lower j - (M : ℤ) ≤ _ ∧ _ ≤ _ ∧ _ ≤ (B p).upper j + (M : ℤ)
          omega).finsetCells_subset
      · exact (show (B q).IsNestedIn (O q) from fun j => by
          have hp := hP0 q j; have hm := Int.natCast_nonneg (M : ℕ)
          change (B q).lower j - (M : ℤ) ≤ _ ∧ _ ≤ _ ∧ _ ≤ (B q).upper j + (M : ℤ)
          omega).finsetCells_subset
    have hEq : finiteRegionCharge (periodPalette M) (Finset.univ.biUnion (fun p => (O p).finsetCells)) =
        finiteRegionCharge (periodPalette M) (Finset.univ.biUnion (fun p => (B p).finsetCells)) := by
      unfold finiteRegionCharge
      rw [Finset.sum_biUnion (by simpa only [Finset.coe_univ] using hDisO),
        Finset.sum_biUnion (by simpa only [Finset.coe_univ] using hDisB)]
      exact Finset.sum_congr rfl (fun p _ => capShoulder_periodCharge M (B p) (fun j => (hP0 p j).le))
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hEq, hCharge, hChart', sub_self]
  obtain ⟨H, hHW⟩ := build chart' mark n O hChart hn
    (fun p j => ⟨(hCompNest j).1.trans (hNear p j).1, (hNear p j).2.1,
      (hNear p j).2.2.trans (hCompNest j).2.2⟩) hSmallSize
    (fun p j => ⟨Or.inr (by have h := (hGap j p).1; have := (hCompNest j).1; omega),
      Or.inr (by have h := (hGap j p).2; have := (hCompNest j).2.2; omega)⟩) hOPair hNeutral
  -- Stretch the same bounded template cover in its reserved physical room.
  have hRoomPos (j : Fin 3) : comp.lower j < comp.upper j := by
    have h := hCompSize j
    exact lt_of_sub_pos ((Int.ofNat_lt.mpr (hFat.trans_le (le_max_left _ _))).trans_le h)
  have hExtra' (j : Fin 3) : (2 * (n : ℤ)) * ((W : ℤ) - (M : ℤ)) ≤
      f j (comp.upper j) - f j (comp.lower j) - (comp.upper j - comp.lower j) := by
    rw [(hRead' j).1, (hRead' j).2]
    have hh : (2 * (n : ℤ)) * ((W : ℤ) - (M : ℤ)) ≤ (expansion : ℤ) := by
      dsimp only [expansion]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hW]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn) (by decide))
        (sub_nonneg.mpr (Int.ofNat_le.mpr hW))
    exact hh.trans (hExtra j)
  have hWP : (M : ℤ) ∣ (W : ℤ) - (M : ℤ) := dvd_sub (by exact_mod_cast hPeriod) (dvd_refl _)
  have hStrictInset (p : Fin n) (j : Fin 3) : comp.lower j < (B p).lower j - (M : ℤ) ∧
      (B p).upper j + (M : ℤ) < comp.upper j := by
    have hl := (hInset p j).1
    have hu := (hInset p j).2
    change comp.lower j + (earlyGap : ℤ) ≤ (B p).lower j at hl
    change (B p).upper j + (earlyGap : ℤ) ≤ comp.upper j at hu
    have hE : (M : ℤ) < earlyGap := Int.ofNat_lt.mpr (by dsimp only [earlyGap]; omega)
    omega
  have hOrder' (p q : Fin n) (h : p.val < q.val) (j : Fin 3) :
      (B p).upper j + (M : ℤ) ≤ (B q).lower j - (M : ℤ) := by
    have h := hOrder p q h j
    change (B p).upper j + (earlyGap : ℤ) ≤ (B q).lower j at h
    have he : 2 * (M : ℤ) ≤ earlyGap := by exact_mod_cast (show 2 * (M : ℕ) ≤ earlyGap by dsimp only [earlyGap]; omega)
    omega
  obtain ⟨g, hg, hGphase, hGedge, hGrow⟩ := exists_extendingDiagonalCapShoulder M n B comp.lower comp.upper
    hRoomPos f hf (fun j => (C j).phase) (M : ℤ) (W : ℤ) (Int.ofNat_lt.mpr M.pos)
    (Int.ofNat_le.mpr hW) hWP hStrictInset hP0 hOrder' hExtra'
  let placed (p : Fin n) : Atom P := {a p with anchor := fun j => g j ((B p).lower j)}
  have hFoot (p : Fin n) : arrayFootprint movie (placed p) scale = stretchedLatticeBox g (B p) := by
    apply HalfOpenLatticeBox.ext
    · rfl
    · funext j
      have hw := arrayFootprint_width movie (placed p) scale j
      have hw' := arrayFootprint_width movie (a p) scale j
      have h := (hGrow p j).1
      change (arrayFootprint movie (placed p) scale).upper j = g j ((B p).upper j)
      change (arrayFootprint movie (placed p) scale).upper j - g j ((B p).lower j) = _ at hw
      change (B p).upper j - (B p).lower j = ((scale * (deleteAxisBox movie (a p).tile.val j : ℕ) : ℕ) : ℤ) at hw'
      change _ = ((scale * (deleteAxisBox movie (a p).tile.val j : ℕ) : ℕ) : ℤ) at hw
      omega
  have hRealMargin (p : Fin n) (j : Fin 3) :
      room.lower j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ (arrayFootprint movie (placed p) scale).lower j ∧
      (arrayFootprint movie (placed p) scale).upper j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ room.upper j := by
    have hl := (hInset p j).1
    have hu := (hInset p j).2
    have hG := hGrow p j
    have h0 := (hSelection j).1
    have h1 := (hSelection j).2.2
    change room.lower j ≤ low j at h0
    change high j ≤ room.upper j at h1
    have hL := hGedge j (comp.lower j) (Or.inl le_rfl)
    have hU := hGedge j (comp.upper j) (Or.inr le_rfl)
    rw [(hRead' j).1] at hL
    rw [(hRead' j).2] at hU
    have hx := intervalLength_le_of_strictMono _ (hg j) (hNear p j).1
    have hy := intervalLength_le_of_strictMono _ (hg j) (hNear p j).2.2
    change g j ((B p).lower j - (M : ℤ)) - g j (comp.lower j) ≥ (B p).lower j - (M : ℤ) - comp.lower j at hx
    change g j (comp.upper j) - g j ((B p).upper j + (M : ℤ)) ≥ comp.upper j - ((B p).upper j + (M : ℤ)) at hy
    change comp.lower j + (earlyGap : ℤ) ≤ (B p).lower j at hl
    change (B p).upper j + (earlyGap : ℤ) ≤ comp.upper j at hu
    have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
    have hm := Int.natCast_nonneg (M : ℕ)
    have hc := Int.natCast_nonneg clear
    rw [hG.2.1, hL] at hx
    rw [hG.2.2, hU] at hy
    rw [hFoot]
    change _ ≤ g j ((B p).lower j) ∧ g j ((B p).upper j) + _ ≤ _
    push_cast
    exact ⟨by omega, by omega⟩
  have hOuter (p : Fin n) : stretchedLatticeBox g (O p) = ambientColumnCollar room (arrayFootprint movie (placed p) scale) W := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · rw [hFoot]
      have hn := (hRealMargin p j).1
      have hw := Int.ofNat_lt.mpr (M.pos.trans_le hW)
      have hneq : (stretchedLatticeBox g (B p)).lower j ≠ room.lower j := by rw [hFoot] at hn; push_cast at hn; omega
      change g j ((B p).lower j - (M : ℤ)) = _
      simpa only [ambientColumnCollar, hneq, if_false] using (hGrow p j).2.1
    · rw [hFoot]
      have hn := (hRealMargin p j).2
      have hw := Int.ofNat_lt.mpr (M.pos.trans_le hW)
      have hneq : (stretchedLatticeBox g (B p)).upper j ≠ room.upper j := by rw [hFoot] at hn; push_cast at hn; omega
      change g j ((B p).upper j + (M : ℤ)) = _
      simpa only [ambientColumnCollar, hneq, if_false] using (hGrow p j).2.2
  have hWidePair : Pairwise fun p q => (arrayFootprint movie (placed p) scale).SeparatedBy
      (arrayFootprint movie (placed q) scale) ((2 * W + arrayGap : ℕ) : ℤ) := by
    have step (p q : Fin n) (hpq : p.val < q.val) : (arrayFootprint movie (placed p) scale).upper 0 +
        ((2 * W + arrayGap : ℕ) : ℤ) ≤ (arrayFootprint movie (placed q) scale).lower 0 := by
      have ho := hOrder p q hpq 0
      have hSep := hOrder' p q hpq 0
      have h := intervalLength_le_of_strictMono _ (hg 0) (show (O p).upper 0 ≤ (O q).lower 0 from hSep)
      change g 0 ((B q).lower 0 - (M : ℤ)) - g 0 ((B p).upper 0 + (M : ℤ)) ≥
        (B q).lower 0 - (M : ℤ) - ((B p).upper 0 + (M : ℤ)) at h
      rw [(hGrow q 0).2.1, (hGrow p 0).2.2] at h
      rw [hFoot p, hFoot q]
      change g 0 ((B p).upper 0) + _ ≤ g 0 ((B q).lower 0)
      change (B p).upper 0 + (earlyGap : ℤ) ≤ (B q).lower 0 at ho
      have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
      have hc := Int.natCast_nonneg clear
      push_cast
      omega
    intro p q hpq
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with h | h
    · exact ⟨0, Or.inl (step p q h)⟩
    · exact ⟨0, Or.inr (step q p h)⟩
  have hCell (v : Fin chart.count) : stretchedLatticeBox g (chart'.cell v) = chart.cell v := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · change g j ((C j).compressed ((chart.cell v).lower j)) = (chart.cell v).lower j
      rw [hGedge j _ (hCutFree j _ (hCellLevel v j).1)]
      exact (C j).recovers _ (hCellCuts v j).1
    · change g j ((C j).compressed ((chart.cell v).upper j)) = (chart.cell v).upper j
      rw [hGedge j _ (hCutFree j _ (hCellLevel v j).2)]
      exact (C j).recovers _ (hCellCuts v j).2
  have hCore : stretchRegion g compressed = V := by
    dsimp only [compressed]
    rw [stretchRegion_biUnion]
    exact (Finset.biUnion_congr rfl
      (fun v _ => (stretchRegion_box g hg _).trans (congrArg HalfOpenLatticeBox.finsetCells (hCell v)))).trans chart.cover
  have hShell : stretchRegion g (compressed \ Finset.univ.biUnion (fun p => (O p).finsetCells)) =
      V \ Finset.univ.biUnion (fun p => (ambientColumnCollar room (arrayFootprint movie (placed p) scale) W).finsetCells) := by
    rw [stretchRegion_sdiff g hg, hCore, stretchRegion_biUnion]
    congr 1
    exact Finset.biUnion_congr rfl (fun p _ => (stretchRegion_box g hg _).trans (congrArg HalfOpenLatticeBox.finsetCells (hOuter p)))
  have hHPos : 0 < H.count := by
    let u := comp.lower
    have hu : u ∈ comp.finsetCells := (comp.mem_finsetCells_iff u).mpr (fun j => ⟨le_rfl, hRoomPos j⟩)
    have hu' : u ∈ compressed := hChart'.symm ▸ hCompSub hu
    have hOff : u ∉ Finset.univ.biUnion (fun p => (O p).finsetCells) := by
      intro h
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
      have hL := ((O p).mem_finsetCells_iff u).mp hp 0
      exact (not_le_of_gt (hStrictInset p 0).1) hL.1
    have hl : u ∈ compressed \ Finset.univ.biUnion (fun p => (O p).finsetCells) := Finset.mem_sdiff.mpr ⟨hu', hOff⟩
    rw [← H.cover] at hl
    obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hl
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨D, hDCount, hD⟩ := H.exists_capRoomStretch hWidth hHW g hg hGphase
  exact ⟨n, hn, placed, hHeight, hRealMargin, hWidePair, D.castRegion hShell, hDCount.symm ▸ hHPos, hD⟩

end ContinuousRectangleTilings
