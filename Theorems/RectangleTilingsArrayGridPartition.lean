import Theorems.RectangleTilingsArrayGridPlacement
import Theorems.RectangleTilingsSpatialArrayStageFamily

/-! Periodic array strips exactly cover a rectangular machine room. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

theorem arrayGridStrip_lower (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).lower axis = B.lower axis + (s : ℤ) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_upper (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) :
    (arrayGridStrip B axis width s).upper axis = B.lower axis + ((s : ℤ) + 1) * (width : ℤ) := by
  simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab]

theorem arrayGridStrip_width (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width s : ℕ) (j : Fin 3) :
    (arrayGridStrip B axis width s).upper j - (arrayGridStrip B axis width s).lower j =
      if j = axis then (width : ℤ) else B.upper j - B.lower j := by
  by_cases h : j = axis
  · subst j
    simp [arrayGridStrip_lower, arrayGridStrip_upper, add_mul]
  · simp [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, h]

theorem arrayGridStrip_periodic (B : HalfOpenLatticeBox 3) (axis : Fin 3) (M width s : ℕ)
    (hPeriod : (M : ℤ) ∣ (width : ℤ)) (hB : ∀ j, (M : ℤ) ∣ B.upper j - B.lower j) :
    ∀ j, (M : ℤ) ∣ (arrayGridStrip B axis width s).upper j -
      (arrayGridStrip B axis width s).lower j := by
  intro j
  rw [arrayGridStrip_width]
  split
  · exact hPeriod
  · exact hB j

theorem arrayGridStrips_pairwiseDisjoint (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width count : ℕ) :
    Pairwise (fun s t : Fin count =>
      Disjoint (arrayGridStrip B axis width s.val).finsetCells
        (arrayGridStrip B axis width t.val).finsetCells) := by
  have order (s t : Fin count) (h : s.val < t.val) :
      (arrayGridStrip B axis width s.val).upper axis ≤ (arrayGridStrip B axis width t.val).lower axis := by
    rw [arrayGridStrip_upper, arrayGridStrip_lower]
    have hStep : (s.val : ℤ) + 1 ≤ (t.val : ℤ) := by omega
    have hMul := mul_le_mul_of_nonneg_right hStep (Int.natCast_nonneg width)
    omega
  intro s t hn
  have hne : s.val ≠ t.val := fun h => hn (Fin.ext h)
  apply Finset.disjoint_left.mpr
  intro u hs ht
  have hS := ((arrayGridStrip B axis width s.val).mem_finsetCells_iff _).mp hs axis
  have hT := ((arrayGridStrip B axis width t.val).mem_finsetCells_iff _).mp ht axis
  rcases lt_or_gt_of_ne hne with h | h
  · exact hS.2.not_ge ((order s t h).trans hT.1)
  · exact hT.2.not_ge ((order t s h).trans hS.1)

theorem arrayGridStrips_cover (B : HalfOpenLatticeBox 3) (axis : Fin 3) (width count : ℕ)
    (hWidth : 0 < width)
    (hB : B.upper axis = B.lower axis + (count : ℤ) * (width : ℤ)) :
    (Finset.univ : Finset (Fin count)).biUnion (fun s => (arrayGridStrip B axis width s.val).finsetCells) =
      B.finsetCells := by
  ext u
  have hW : (0 : ℤ) < (width : ℤ) := by exact_mod_cast hWidth
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    apply (B.mem_finsetCells_iff _).mpr
    intro j
    have h := ((arrayGridStrip B axis width s.val).mem_finsetCells_iff _).mp hs j
    by_cases he : j = axis
    · subst j
      rw [arrayGridStrip_lower, arrayGridStrip_upper] at h
      have hl := mul_nonneg (Int.natCast_nonneg s.val) hW.le
      have hu := mul_le_mul_of_nonneg_right (show (s.val : ℤ) + 1 ≤ count by omega) hW.le
      rw [hB]
      constructor <;> omega
    · simpa [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h
  · intro hu
    have h := (B.mem_finsetCells_iff _).mp hu
    let z := u axis - B.lower axis
    let q := z / (width : ℤ)
    have hz : 0 ≤ z := sub_nonneg.mpr (h axis).1
    have hq : 0 ≤ q := Int.ediv_nonneg hz hW.le
    have hqWidth : q * (width : ℤ) ≤ z := Int.ediv_mul_le _ hW.ne'
    have hUp : z < (q + 1) * (width : ℤ) := by
      have hrem := Int.emod_lt_of_pos z hW
      have he := Int.mul_ediv_add_emod z (width : ℤ)
      dsimp only [q]
      rw [add_mul, one_mul]
      rw [mul_comm (z / (width : ℤ))]
      omega
    have hTotal : z < (count : ℤ) * (width : ℤ) := by
      have hh := (h axis).2
      rw [hB] at hh
      exact sub_lt_iff_lt_add'.mpr hh
    have hQcount : q < count := by
      by_contra! hn
      exact hTotal.not_ge ((mul_le_mul_of_nonneg_right hn hW.le).trans hqWidth)
    let f : Fin count := ⟨q.toNat, by exact_mod_cast (Int.toNat_of_nonneg hq).symm ▸ hQcount⟩
    refine ⟨f, ((arrayGridStrip B axis width f.val).mem_finsetCells_iff _).mpr ?_⟩
    intro j
    by_cases he : j = axis
    · subst j
      rw [arrayGridStrip_lower, arrayGridStrip_upper, show (f.val : ℤ) = q from Int.toNat_of_nonneg hq]
      change 0 ≤ u axis - B.lower axis at hz
      change q * (width : ℤ) ≤ u axis - B.lower axis at hqWidth
      change u axis - B.lower axis < (q + 1) * (width : ℤ) at hUp
      omega
    · simpa [arrayGridStrip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using h j

end ContinuousRectangleTilings.ProjectedArray

