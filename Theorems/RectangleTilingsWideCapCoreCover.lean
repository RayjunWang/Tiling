import Theorems.RectangleTilingsWideFiniteCutCompression
import Theorems.RectangleTilingsChartAuxiliaryCover

/-! A spaced literal cap-core chart has a count-controlled auxiliary
cover with arbitrarily wide true primitive boxes. The template alphabet
and number of primitives stay fixed while the requested width grows. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem exists_uniform_wideCapCoreCover_with_cut_gaps (M : ℕ+) (chartCount levelCount : ℕ) :
    ∃ fat limit : ℕ, 0 < fat ∧
    ∀ {V : Finset (Site 3)} (A : ExteriorFatChart fat V) (levels : Fin 3 → Finset ℤ)
      (late : ℕ) (stride : ℤ),
    A.count ≤ chartCount → 1 ≤ stride → (late : ℤ) ≤ stride → (M : ℤ) ∣ stride - 1 →
    (∀ j, (levels j).Nonempty ∧ (levels j).card ≤ levelCount) →
    (∀ j, ∀ x ∈ levels j, ∀ y ∈ levels j, x < y → stride * ((fat : ℤ) + (M : ℤ)) ≤ y - x) →
    (∀ v, UsesCuts levels (A.cell v)) → finiteRegionCharge (periodPalette M) V = 0 →
    ∃ H : AuxiliaryBasePrimitiveCover M late limit V,
      (∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j) ∧
      ∀ p j x, x ∈ levels j →
        ((H.box p).lower j = x ∨ (late : ℤ) ≤ |(H.box p).lower j - x|) ∧
        ((H.box p).upper j = x ∨ (late : ℤ) ≤ |(H.box p).upper j - x|) := by
  obtain ⟨_, _, compile⟩ := exists_uniform_chartAuxiliaryCover M 1
  obtain ⟨fat, _, limit, hFat, _, compile⟩ := compile chartCount 0 0 levelCount
  refine ⟨fat, limit, hFat, ?_⟩
  intro V A levels late stride hCount hStride hLate hStrideM hLevels hSpace hCells hZero
  let W (j : Fin 3) := Classical.choice (exists_wideFiniteCutCompression (levels j) M fat stride hFat hStride hStrideM (hSpace j))
  have prepare (j : Fin 3) := (W j).as_finiteCutCompression hFat hStride (hLevels j).1
  choose D hD hMaps using prepare
  let φ (j : Fin 3) := (W j).stretch
  have hφ (j : Fin 3) : StrictMono (φ j) := (W j).mono hStride
  have hFatI : (0 : ℤ) < fat := Int.ofNat_lt.mpr hFat
  let core := Finset.univ.biUnion fun v => (compressCutBox D (A.cell v)).finsetCells
  let chart : ExteriorFatChart fat core := A.compressCuts D hFatI le_rfl hCells
  let L (j : Fin 3) := (levels j).image (D j).compressed
  have hL (j : Fin 3) : (L j).card ≤ levelCount := Finset.card_image_le.trans (hLevels j).2
  have hLC (v : Fin chart.count) : UsesCuts L (chart.cell v) := fun j =>
    ⟨Finset.mem_image_of_mem _ (hCells v j).1, Finset.mem_image_of_mem _ (hCells v j).2⟩
  have hCharge : finiteRegionCharge (periodPalette M) core = 0 :=
    (A.charge_compressCuts D (periodPalette_twoAxisCondition M) (periodPalette_side_dvd M) hFatI le_rfl hCells).trans hZero
  let emptyHoles (_ : Fin chart.count) (p : Fin 0) : HalfOpenLatticeBox 3 := Fin.elim0 p
  have hShell : core \ Finset.univ.biUnion (fun v : Fin chart.count =>
      Finset.univ.biUnion (fun p : Fin 0 => (emptyHoles v p).finsetCells)) = core := by
    apply Finset.sdiff_eq_self_of_disjoint
    apply Finset.disjoint_left.mpr
    intro _ _ h
    obtain ⟨_, _, hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, _⟩ := Finset.mem_biUnion.mp hv
    exact p.elim0
  obtain ⟨H, _⟩ := compile chart (fun _ => 0) emptyHoles L hCount (fun _ => le_rfl)
    (fun _ p => p.elim0) (fun _ p => p.elim0) (fun _ p => p.elim0) (fun _ p => p.elim0)
    hL hLC (fun _ p => p.elim0) (hShell.symm ▸ hCharge)
  let H' := H.castRegion hShell
  have hWide (j : Fin 3) (x y : ℤ) (hxy : x < y) : (late : ℤ) ≤ φ j y - φ j x := by
    have h := (W j).expands x y hxy.le
    have hb := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ y - x by omega) (show 0 ≤ stride by omega)
    rw [mul_one] at hb
    exact hLate.trans (hb.trans h)
  obtain ⟨Hwide, _, hWidth, hImage⟩ := H'.widen_by_stretch_with_endpoints φ hφ (fun j => (W j).admissible) hWide Nat.one_pos
  have hMap (j : Fin 3) (u : ℤ) (hu : u ∈ levels j) : φ j ((D j).compressed u) = u := by
    rw [hD j]
    exact (W j).recovers u hu
  have hReturn : stretchRegion φ core = V := by
    change stretchRegion φ (Finset.univ.biUnion fun v => (compressCutBox D (A.cell v)).finsetCells) = V
    rw [stretchRegion_biUnion]
    calc
      _ = Finset.univ.biUnion (fun v => (A.cell v).finsetCells) := by
        apply Finset.biUnion_congr rfl
        intro v _
        rw [stretchRegion_box _ hφ]
        congr 1
        apply HalfOpenLatticeBox.ext <;> funext j
        · exact hMap j _ (hCells v j).1
        · exact hMap j _ (hCells v j).2
      _ = V := A.cover
  have hCutGap (j : Fin 3) (z : ℤ) {u : ℤ} (hu : u ∈ levels j) :
      φ j z = u ∨ (late : ℤ) ≤ |φ j z - u| := by
    rw [← hMap j u hu]
    rcases lt_trichotomy z ((D j).compressed u) with hl | he | hh
    · right
      have h := hWide j _ _ hl
      rw [abs_of_nonpos (sub_nonpos.mpr ((hφ j) hl).le)]
      omega
    · exact Or.inl (congrArg (φ j) he)
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr ((hφ j) hh).le)]
      exact hWide j _ _ hh
  refine ⟨Hwide.castRegion hReturn, hWidth, ?_⟩
  intro p j x hx
  obtain ⟨⟨lo, hLo⟩, ⟨hi, hHi⟩⟩ := hImage p j
  change ((Hwide.box p).lower j = x ∨ (late : ℤ) ≤ |(Hwide.box p).lower j - x|) ∧
    ((Hwide.box p).upper j = x ∨ (late : ℤ) ≤ |(Hwide.box p).upper j - x|)
  rw [hLo, hHi]
  exact ⟨hCutGap j lo hx, hCutGap j hi hx⟩

theorem exists_uniform_wideCapCoreCover (M : ℕ+) (chartCount levelCount : ℕ) :
    ∃ fat limit : ℕ, 0 < fat ∧
    ∀ {V : Finset (Site 3)} (A : ExteriorFatChart fat V) (levels : Fin 3 → Finset ℤ)
      (late : ℕ) (stride : ℤ),
    A.count ≤ chartCount → 1 ≤ stride → (late : ℤ) ≤ stride → (M : ℤ) ∣ stride - 1 →
    (∀ j, (levels j).Nonempty ∧ (levels j).card ≤ levelCount) →
    (∀ j, ∀ x ∈ levels j, ∀ y ∈ levels j, x < y → stride * ((fat : ℤ) + (M : ℤ)) ≤ y - x) →
    (∀ v, UsesCuts levels (A.cell v)) → finiteRegionCharge (periodPalette M) V = 0 →
    ∃ H : AuxiliaryBasePrimitiveCover M late limit V,
      ∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j := by
  obtain ⟨fat, limit, hFat, build⟩ := exists_uniform_wideCapCoreCover_with_cut_gaps M chartCount levelCount
  refine ⟨fat, limit, hFat, ?_⟩
  intro V A levels late stride hCount hStride hLate hPer hCard hGap hCuts hCharge
  obtain ⟨H, hWidth, _⟩ := build A levels late stride hCount hStride hLate hPer hCard hGap hCuts hCharge
  exact ⟨H, hWidth⟩

end ContinuousRectangleTilings
