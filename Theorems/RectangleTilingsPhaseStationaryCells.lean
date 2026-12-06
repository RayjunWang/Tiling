import Theorems.RectangleTilingsPeriodicCellPhaseProcessor
import Theorems.RectangleTilingsSpanningDirectionalFiller

/-! Read physical movie columns along the normal of a central phase strip. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def phaseNormalClip {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (a b : ℤ) : HalfOpenLatticeBox d :=
  B.axisSlab i (max a (B.lower i)) (min b (B.upper i))

theorem mem_phaseNormalClip {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (a b : ℤ) (u : Site d) :
    u ∈ (phaseNormalClip B i a b).finsetCells ↔
      u ∈ B.finsetCells ∧ a ≤ u i ∧ u i < b := by
  have hB : u ∈ B.finsetCells ↔ B.lower i ≤ u i ∧ u i < B.upper i ∧
      ∀ j ≠ i, B.lower j ≤ u j ∧ u j < B.upper j := by
    simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) u
  rw [phaseNormalClip, B.mem_axisSlab_finsetCells, hB]
  constructor
  · rintro ⟨hl, hr, hBase⟩
    exact ⟨⟨(le_max_right _ _).trans hl, hr.trans_le (min_le_right _ _), hBase⟩,
      (le_max_left _ _).trans hl, hr.trans_le (min_le_left _ _)⟩
  · rintro ⟨⟨hl, hr, hBase⟩, ha, hb⟩
    exact ⟨max_le ha hl, lt_min hb hr, hBase⟩

/-- The original stationary boxes may touch at entire faces. Cutting out
the central interval keeps exactly all portions in that interval. -/
theorem phaseNormalClip_biUnion {d : ℕ} {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox d)
    (i : Fin d) (a b : ℤ) :
    (I.biUnion fun p => (phaseNormalClip (B p) i a b).finsetCells) =
      (I.biUnion fun p => (B p).finsetCells).filter (fun u => a ≤ u i ∧ u i < b) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_phaseNormalClip]
  constructor
  · rintro ⟨p, hp, hu, hA, hB⟩
    exact ⟨⟨p, hp, hu⟩, hA, hB⟩
  · rintro ⟨⟨p, hp, hu⟩, hA, hB⟩
    exact ⟨p, hp, hu, hA, hB⟩

/-- A full movie-period prism, read in a different normal direction,
is a literal stationary carrier with a projected periodic side. -/
theorem phaseNormalClip_movieCell_readback (movie i : Fin 4) (hne : i ≠ movie)
    (time : ℤ) (height M : ℕ) (hM : M ∣ height) (C : HalfOpenLatticeBox 3) (a b : ℤ) :
    let B := extrudedBox movie time height C
    let E := phaseNormalClip B i a b
    let lo := max a (B.lower i)
    let hi := min b (B.upper i)
    let width := (hi - lo).toNat
    let base := projectedLatticeBox E i
    lo ≤ hi →
    E.finsetCells = extrudedRegion i lo width base.finsetCells ∧
    lo + (width : ℤ) = hi ∧
    ∃ j, (M : ℤ) ∣ base.upper j - base.lower j := by
  intro B E lo hi width base hOrder
  have hCast : (width : ℤ) = hi - lo := Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)
  have hLength : lo + (width : ℤ) = hi := by omega
  have hLow : E.lower i = lo := Function.update_self _ _ _
  have hHigh : E.upper i = lo + (width : ℤ) := by
    rw [hLength]
    exact Function.update_self _ _ _
  have hE := extrudedBox_projected_eq_of_normal_endpoints E i lo width hLow hHigh
  refine ⟨?_, hLength, ?_⟩
  · rw [extrudedRegion_box, hE]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    refine ⟨j, ?_⟩
    change (M : ℤ) ∣ E.upper (i.succAbove j) - E.lower (i.succAbove j)
    rw [hj]
    change (M : ℤ) ∣ Function.update B.upper i hi movie - Function.update B.lower i lo movie
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm]
    simp only [B, extrudedBox_normal_upper, extrudedBox_normal_lower, add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hM

end ContinuousRectangleTilings

