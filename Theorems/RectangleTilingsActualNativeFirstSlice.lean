import Theorems.RectangleTilingsEventExteriorLedger
import Theorems.RectangleTilingsActualEventTagModes
import Theorems.RectangleTilingsDirectionalCapSlices

/-! Derive the native input charge from the whole original physical residual. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

private theorem mem_insertNth_box {B : HalfOpenLatticeBox 4} (movie : Fin 4) (z : ℤ) (u : Site 3) :
    Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie z u ∈ B.finsetCells ↔
      (B.lower movie ≤ z ∧ z < B.upper movie) ∧ u ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    refine ⟨by simpa only [Fin.insertNth_apply_same] using h movie, ?_⟩
    intro j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h (movie.succAbove j)
  · rintro ⟨hz, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [Fin.insertNth_apply_same] using hz
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h k

/-- A base-run footprint is neutral on every actual movie slice,
since its original long width is a period multiple in a retained
coordinate. This holds for the raw hole before any reserve is chosen. -/
theorem DirectionalHoleAdmissible.rawBaseRun_projected_charge_zero
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {M g0 B0 G : ℕ}
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) {movie : Fin 4} {A B : HalfOpenLatticeBox 4}
    {kind : DirectionalHoleKind movie} (hB : DirectionalHoleAdmissible A B movie M g0 B0 G kind)
    (hRun : kind.isBaseRun = true) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox B movie).finsetCells = 0 := by
  cases kind with
  | bounded => simp [DirectionalHoleKind.isBaseRun] at hRun
  | movieLong => simp [DirectionalHoleKind.isBaseRun] at hRun
  | baseRun axis hAxis =>
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hAxis
    have hSides (R : Box 3) (hr : R ∈ deleteAxisPalette P movie) (k : Fin 3) : (R k : ℕ) ∣ M := by
      obtain ⟨r, hR, rfl⟩ := Finset.mem_image.mp hr
      exact hM r hR (movie.succAbove k)
    apply (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hSides
      (projectedLatticeBox B movie) (fun k => (hB.nested (movie.succAbove k)).2.1) j
    change (M : ℤ) ∣ B.upper (movie.succAbove j) - B.lower (movie.succAbove j)
    rw [hj]
    exact hB.side_condition.1

/-- Whole-domain neutrality determines the actual band-local native
inventory. Original run footprints disappear only after proving their
projected neutrality, and holes from other bands disappear by the
literal first-slice readback. -/
theorem actualNativeSlice_charge_eq_ambient
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {ι : Type}
    (M g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (z : ℤ)
    (hz : A.lower movie ≤ z ∧ z < A.upper movie)
    (hBand : band.lower ≤ z ∧ z < band.upper)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M g0 B0 G (kind i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (B i).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun i => (B i).finsetCells)) = 0) :
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let len (i : ι) := ((B i).upper movie - (B i).lower movie).toNat
    let F (i : ι) := (projectedLatticeBox (B i) movie).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z
      (S.biUnion fun i => extrudedRegion movie ((B i).lower movie) (len i) (F i))) =
      finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox A movie).finsetCells := by
  classical
  intro S len F
  let active := I.filter fun i => (B i).lower movie ≤ z ∧ z < (B i).upper movie
  let native := active.filter fun i => (kind i).isBaseRun = false
  let run := active.filter fun i => (kind i).isBaseRun = true
  let Q := deleteAxisPalette P movie
  let base := (projectedLatticeBox A movie).finsetCells
  have hWhole : projectedRegionSlice movie z (I.biUnion fun i => (B i).finsetCells) = active.biUnion F := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_biUnion, active, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨hTime, hX⟩ := (mem_insertNth_box (B := B i) movie z x).mp hx
      exact ⟨i, ⟨hi, hTime⟩, hX⟩
    · rintro ⟨i, ⟨hi, hTime⟩, hx⟩
      exact ⟨i, hi, (mem_insertNth_box (B := B i) movie z x).mpr ⟨hTime, hx⟩⟩
  have hNorm : projectedRegionSlice movie z A.finsetCells = base := by
    ext x
    exact (mem_projectedRegionSlice _ _ _ _).trans
      ((mem_insertNth_box (B := A) movie z x).trans (and_iff_right hz))
  have hInside : active.biUnion F ⊆ base := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    have hN : (projectedLatticeBox (B i) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => (hGeom i (Finset.mem_filter.mp hi).1).nested (movie.succAbove j)
    exact hN.finsetCells_subset hx
  have hAmbient := finiteRegionCharge_projectedSlice_eq_zero P movie z _ hZero
  rw [projectedRegionSlice_sdiff, hNorm, hWhole, finiteRegionCharge_sdiff_of_subset _ _ _ hInside, sub_eq_zero] at hAmbient
  have hNative : activeProjectedPorts S (fun i => (B i).lower movie) len z = native := by
    ext i
    simp only [activeProjectedPorts, active, native, Finset.mem_filter,
      show S = regularPhysicalMovieBandInventory I B movie kind band from rfl, mem_regularPhysicalMovieBandInventory]
    constructor
    · rintro ⟨⟨⟨hi, _⟩, hn⟩, ht⟩
      have hLen : (len i : ℤ) = (B i).upper movie - (B i).lower movie :=
        Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom i hi).nested movie).2.1)
      rw [hLen] at ht
      exact ⟨⟨hi, ht.1, by omega⟩, hn⟩
    · rintro ⟨⟨hi, ht⟩, hn⟩
      have hLen : (len i : ℤ) = (B i).upper movie - (B i).lower movie :=
        Int.toNat_of_nonneg (sub_nonneg.mpr ((hGeom i hi).nested movie).2.1)
      exact ⟨⟨⟨hi, z, hBand, ht⟩, hn⟩,
        ⟨ht.1, by rw [hLen]; omega⟩⟩
  rw [projectedRegionSlice_extrudedRegion_biUnion, hNative]
  have hDual : active.biUnion F = native.biUnion F ∪ run.biUnion F := by
    ext x
    simp only [native, run, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨i, hi, hx⟩
      cases he : (kind i).isBaseRun
      · exact Or.inl ⟨i, ⟨hi, he⟩, hx⟩
      · exact Or.inr ⟨i, ⟨hi, he⟩, hx⟩
    · rintro (⟨i, ⟨hi, _⟩, hx⟩ | ⟨i, ⟨hi, _⟩, hx⟩) <;> exact ⟨i, hi, hx⟩
  have hSeparate : (active : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hiX hjX
    obtain ⟨hi', ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hT⟩ := Finset.mem_filter.mp hj
    exact Finset.disjoint_left.mp (hPair hi' hj' hne)
      ((mem_insertNth_box (B := B i) movie z x).mpr ⟨ht, hiX⟩)
      ((mem_insertNth_box (B := B j) movie z x).mpr ⟨hT, hjX⟩)
  have hDis : Disjoint (native.biUnion F) (run.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro x hn hr
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hi', he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hf⟩ := Finset.mem_filter.mp hj
    have hne : i ≠ j := fun h => (Bool.false_ne_true (he.symm.trans (h ▸ hf)))
    exact Finset.disjoint_left.mp (hSeparate hi' hj' hne) hxi hxj
  have hRun : finiteRegionCharge Q (run.biUnion F) = 0 := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun _ hi _ hj h => hSeparate (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hi', hr⟩ := Finset.mem_filter.mp hi
    exact (hGeom i (Finset.mem_filter.mp hi').1).rawBaseRun_projected_charge_zero hP hM hr
  rw [hDual, finiteRegionCharge_union _ _ _ hDis, hRun, add_zero] at hAmbient
  exact hAmbient.symm

/-- The same whole-domain calculation at the exact lower band cut. -/
theorem actualNativeFirstSlice_charge_eq_ambient
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {ι : Type}
    (M g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (band : EventInterval)
    (hz : A.lower movie ≤ band.lower ∧ band.lower < A.upper movie)
    (hBand : band.lower < band.upper)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M g0 B0 G (kind i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (B i).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun i => (B i).finsetCells)) = 0) :
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let len (i : ι) := ((B i).upper movie - (B i).lower movie).toNat
    let F (i : ι) := (projectedLatticeBox (B i) movie).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie band.lower
      (S.biUnion fun i => extrudedRegion movie ((B i).lower movie) (len i) (F i))) =
      finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox A movie).finsetCells :=
  actualNativeSlice_charge_eq_ambient hP M g0 B0 G hM A I B movie kind band band.lower hz ⟨le_rfl, hBand⟩ hGeom hPair hZero

end ContinuousRectangleTilings
