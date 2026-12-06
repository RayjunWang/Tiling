import Theorems.RectangleTilingsLiteralOuterCapStages
import Theorems.RectangleTilingsActualArrayWord

/-! Exact outside charge for the actual free collector interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem mem_literalMovie_ambient (ambient : HalfOpenLatticeBox 4) (movie : Fin 4) (u : Site 4) :
    u ∈ ambient.finsetCells ↔
      ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧
        movie.removeNth u ∈ (projectedLatticeBox ambient movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h
    exact ⟨(h movie).1, (h movie).2, fun j => h (movie.succAbove j)⟩
  · rintro ⟨hl, hu, ht⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact ⟨hl, hu⟩
    · exact ht k

/-- The free collector contributes zero original charge. Consequently
the two literal outside regions have opposite charges, which is the raw
balance premise required by the actual placed-array word theorem. The
upper outside region includes the arbitrary-height final cap. -/
theorem literalFreeInterval_outer_balance {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLength : 0 < length)
    (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    (hPeriod : ∀ R ∈ P, (R movie : ℕ) ∣ length) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := I.biUnion (fun p => (B p).finsetCells)
    let leftHeight := (lo - ambient.lower movie).toNat
    let rightHeight := (ambient.upper movie - (lo + (length : ℤ))).toNat
    finiteRegionCharge P (extrudedRegion movie (ambient.lower movie) leftHeight base \ physical) +
      finiteRegionCharge P (extrudedRegion movie (lo + (length : ℤ)) rightHeight base \ physical) = 0 := by
  intro base physical leftHeight rightHeight
  let left := extrudedRegion movie (ambient.lower movie) leftHeight base
  let middle := extrudedRegion movie lo length base
  let right := extrudedRegion movie (lo + (length : ℤ)) rightHeight base
  have hLeft : (leftHeight : ℤ) = lo - ambient.lower movie := Int.toNat_of_nonneg (by omega)
  have hRight : (rightHeight : ℤ) = ambient.upper movie - (lo + (length : ℤ)) := Int.toNat_of_nonneg (by omega)
  have hCover : (left ∪ right) ∪ middle = ambient.finsetCells := by
    ext u
    rw [mem_literalMovie_ambient ambient movie u]
    simp only [left, middle, right, Finset.mem_union, mem_extrudedRegion]
    change (((ambient.lower movie ≤ u movie ∧ u movie < ambient.lower movie + (leftHeight : ℤ) ∧
        movie.removeNth u ∈ base) ∨
      (lo + (length : ℤ) ≤ u movie ∧ u movie < lo + (length : ℤ) + (rightHeight : ℤ) ∧
        movie.removeNth u ∈ base)) ∨
      (lo ≤ u movie ∧ u movie < lo + (length : ℤ) ∧ movie.removeNth u ∈ base)) ↔
      (ambient.lower movie ≤ u movie ∧ u movie < ambient.upper movie ∧ movie.removeNth u ∈ base)
    rw [hLeft, hRight]
    rw [show ambient.lower movie + (lo - ambient.lower movie) = lo by ring,
      show lo + (length : ℤ) + (ambient.upper movie - (lo + (length : ℤ))) = ambient.upper movie by ring]
    have hLH : lo ≤ lo + (length : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg _)
    constructor
    · rintro ((⟨hl, hu, hb⟩ | ⟨hl, hu, hb⟩) | ⟨hl, hu, hb⟩)
      · exact ⟨hl, hu.trans_le (hLH.trans hSpan.2), hb⟩
      · exact ⟨(hSpan.1.trans hLH).trans hl, hu, hb⟩
      · exact ⟨hSpan.1.trans hl, hu.trans_le hSpan.2, hb⟩
    · rintro ⟨hl, hu, hb⟩
      by_cases hLo : u movie < lo
      · exact Or.inl (Or.inl ⟨hl, hLo, hb⟩)
      · by_cases hHi : u movie < lo + (length : ℤ)
        · exact Or.inr ⟨le_of_not_gt hLo, hHi, hb⟩
        · exact Or.inl (Or.inr ⟨le_of_not_gt hHi, hu, hb⟩)
  have hLM : Disjoint left middle := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hm := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hRM : Disjoint right middle := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hr := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hm := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hLR : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hr := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hMiddleIn : middle ⊆ ambient.finsetCells := by
    rw [← hCover]
    exact Finset.subset_union_right
  have hRead : middle \ physical = (ambient.finsetCells \ physical) ∩ middle := by
    ext u
    have hSub : u ∈ middle → u ∈ ambient.finsetCells := fun hu => hMiddleIn hu
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  obtain ⟨hExact, _, hNeutral⟩ := stationaryMovieInterval_exact ambient I B movie lo length J hJ
    hLength hSpan hFixed hZero
  have hMiddleZero : finiteRegionCharge P (middle \ physical) = 0 := by
    rw [hRead, ← hExact]
    exact finiteRegionCharge_extruded_zero_of_projected_zero P movie lo length hPeriod _ hNeutral
  have hRawCover : ((left \ physical) ∪ (right \ physical)) ∪ (middle \ physical) =
      ambient.finsetCells \ physical := by
    rw [← hCover]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hRawDis : Disjoint ((left \ physical) ∪ (right \ physical)) (middle \ physical) :=
    Finset.disjoint_union_left.mpr
      ⟨hLM.mono Finset.sdiff_subset Finset.sdiff_subset, hRM.mono Finset.sdiff_subset Finset.sdiff_subset⟩
  have hc := finiteRegionCharge_union P ((left \ physical) ∪ (right \ physical)) (middle \ physical) hRawDis
  rw [hRawCover, hZero, hMiddleZero, add_zero] at hc
  rw [finiteRegionCharge_union P _ _ (hLR.mono Finset.sdiff_subset Finset.sdiff_subset)] at hc
  exact hc.symm

end ContinuousRectangleTilings
