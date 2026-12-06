import Theorems.RectangleTilingsEarlyWallCapAtlas
import Theorems.RectangleTilingsCompressedNativeInput
import Theorems.RectangleTilingsCutAtlasReadback

/-! Transport an actual physical chart into the region before wall reserves are restored. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

def shortenBox {d : ℕ} (A : HalfOpenLatticeBox d) (reserve : ℤ) (B : HalfOpenLatticeBox d) :
    HalfOpenLatticeBox d :=
  stretchedLatticeBox (fun j => shorten (A.lower j) (A.upper j) reserve) B

theorem restore_shortenBox {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) :
    stretchedLatticeBox (fun j => restore (A.lower j) (A.upper j) reserve) (shortenBox A reserve B) = B := by
  apply HalfOpenLatticeBox.ext
  · exact funext fun j => recover_of_eligible (hRoom j) hReserve (hB j).1
  · exact funext fun j => recover_of_eligible (hRoom j) hReserve (hB j).2

theorem shorten_le_iff {lo hi reserve x y : ℤ} (hReserve : 0 ≤ reserve)
    (hRoom : lo + 2 * reserve < hi) (hx : EligibleCut lo hi reserve x) (hy : EligibleCut lo hi reserve y) :
    shorten lo hi reserve x ≤ shorten lo hi reserve y ↔ x ≤ y := by
  rw [← (restore_strictMono (lo := lo) (hi := hi) hReserve).le_iff_le,
    recover_of_eligible hRoom hReserve hx, recover_of_eligible hRoom hReserve hy]

theorem shortenBox_isNestedIn {d : ℕ} {A B C : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hC : EligibleBox A C reserve) (h : B.IsNestedIn C) :
    (shortenBox A reserve B).IsNestedIn (shortenBox A reserve C) :=
  fun j => ⟨(shorten_le_iff hReserve (hRoom j) (hC j).1 (hB j).1).mpr (h j).1,
    (shorten_le_iff hReserve (hRoom j) (hB j).1 (hB j).2).mpr (h j).2.1,
    (shorten_le_iff hReserve (hRoom j) (hB j).2 (hC j).2).mpr (h j).2.2⟩

/-- Interior-to-interior clearance is unchanged. A clearance measurement
with a physical wall endpoint only needs enough surplus for that endpoint. -/
theorem shorten_width_of_boundarySurplus {lo hi reserve x y need : ℤ}
    (hRoom : lo + 2 * reserve < hi) (hReserve : 0 ≤ reserve)
    (hx : EligibleCut lo hi reserve x) (hy : EligibleCut lo hi reserve y)
    (hxy : x < y)
    (hWidth : need + (if x = lo then reserve else 0) + (if y = hi then reserve else 0) ≤ y - x) :
    need ≤ shorten lo hi reserve y - shorten lo hi reserve x := by
  have hxHi : x ≠ hi := by
    rcases hy with hy | hy | hy <;> omega
  have hyLo : y ≠ lo := by
    rcases hx with hx | hx | hx <;> omega
  rcases hx with hx | hx | hx
  · subst x
    rcases hy with hy | hy | hy
    · contradiction
    · subst y
      have h : ¬ hi ≤ lo := by omega
      simp only [shorten, le_refl, if_true, h, if_false] at *
      omega
    · have hL : ¬ y ≤ lo := by omega
      have hH : ¬ hi ≤ y := by omega
      have hN : y ≠ hi := by omega
      simp only [shorten, le_refl, if_true, hL, hH, hN, if_false] at *
      omega
  · contradiction
  · rcases hy with hy | hy | hy
    · contradiction
    · subst y
      have hL : ¬ x ≤ lo := by omega
      have hH : ¬ hi ≤ x := by omega
      have hr : ¬ hi ≤ lo := by omega
      have hN : x ≠ lo := by omega
      simp only [shorten, le_refl, if_true, hL, hH, hr, hN, if_false] at *
      omega
    · have hxN : x ≠ lo := by omega
      have hyN : y ≠ hi := by omega
      simp only [hxN, hyN, if_false, add_zero] at hWidth
      rwa [shortened_gap_interior hReserve hx hy]

theorem shortenBox_width {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve need : ℤ}
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j) (hReserve : 0 ≤ reserve)
    (hB : EligibleBox A B reserve) (j : Fin d) (hPositive : B.lower j < B.upper j)
    (hWidth : need + (if B.lower j = A.lower j then reserve else 0) +
      (if B.upper j = A.upper j then reserve else 0) ≤ B.upper j - B.lower j) :
    need ≤ (shortenBox A reserve B).upper j - (shortenBox A reserve B).lower j :=
  shorten_width_of_boundarySurplus (hRoom j) hReserve (hB j).1 (hB j).2 hPositive hWidth

theorem shortenBox_fatFace {A B C : HalfOpenLatticeBox 3} {reserve fat : ℤ}
    (hReserve : 0 ≤ reserve) (hf : 0 < fat)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hC : EligibleBox A C reserve)
    (hFace : FatRectangularFaceAdjacent (fat + 2 * reserve) B C) :
    FatRectangularFaceAdjacent fat (shortenBox A reserve B) (shortenBox A reserve C) := by
  obtain ⟨i, hCut, hWide⟩ := hFace
  refine ⟨i, hCut.imp (congrArg (shorten (A.lower i) (A.upper i) reserve))
    (congrArg (shorten (A.lower i) (A.upper i) reserve)), ?_⟩
  intro j hj
  let lo := max (B.lower j) (C.lower j)
  let hi := min (B.upper j) (C.upper j)
  let cut := shorten (A.lower j) (A.upper j) reserve
  have hOld : fat + 2 * reserve ≤ hi - lo := hWide j hj
  have hLo : EligibleCut (A.lower j) (A.upper j) reserve lo := by
    by_cases h : B.lower j ≤ C.lower j
    · simpa only [lo, max_eq_right h] using (hC j).1
    · simpa only [lo, max_eq_left (le_of_not_ge h)] using (hB j).1
  have hHi : EligibleCut (A.lower j) (A.upper j) reserve hi := by
    by_cases h : B.upper j ≤ C.upper j
    · simpa only [hi, min_eq_left h] using (hB j).2
    · simpa only [hi, min_eq_right (le_of_not_ge h)] using (hC j).2
  have hL : max (cut (B.lower j)) (cut (C.lower j)) = cut lo := by
    by_cases h : B.lower j ≤ C.lower j
    · rw [max_eq_right ((shorten_le_iff hReserve (hRoom j) (hB j).1 (hC j).1).mpr h), show lo = C.lower j from max_eq_right h]
    · have ht := le_of_not_ge h
      rw [max_eq_left ((shorten_le_iff hReserve (hRoom j) (hC j).1 (hB j).1).mpr ht), show lo = B.lower j from max_eq_left ht]
  have hU : min (cut (B.upper j)) (cut (C.upper j)) = cut hi := by
    by_cases h : B.upper j ≤ C.upper j
    · rw [min_eq_left ((shorten_le_iff hReserve (hRoom j) (hB j).2 (hC j).2).mpr h), show hi = B.upper j from min_eq_left h]
    · have ht := le_of_not_ge h
      rw [min_eq_right ((shorten_le_iff hReserve (hRoom j) (hC j).2 (hB j).2).mpr ht), show hi = C.upper j from min_eq_right ht]
  change fat ≤ min (cut (B.upper j)) (cut (C.upper j)) - max (cut (B.lower j)) (cut (C.lower j))
  rw [hU, hL]
  exact shorten_width_of_boundarySurplus (hRoom j) hReserve hLo hHi (by omega)
    (by split_ifs <;> omega)

def shortenExteriorChart {fat reserve : ℤ} {A : HalfOpenLatticeBox 3} {U : Finset (Site 3)}
    (C : ExteriorFatChart (fat + 2 * reserve) U) (hf : 0 < fat)
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hCuts : ∀ v, EligibleBox A (C.cell v) reserve) :
    ExteriorFatChart fat (Finset.univ.biUnion fun v => (shortenBox A reserve (C.cell v)).finsetCells) := by
  let φ j := restore (A.lower j) (A.upper j) reserve
  have hm (j : Fin 3) : StrictMono (φ j) := restore_strictMono hReserve
  refine ⟨C.count, fun v => shortenBox A reserve (C.cell v), C.root, rfl, ?_, ?_, ?_⟩
  · intro v w hvw
    have h : Disjoint (shortenBox A reserve (C.cell v)).finsetCells (shortenBox A reserve (C.cell w)).finsetCells := by
      apply (stretchRegion_disjoint_iff φ hm _ _).mp
      rw [stretchRegion_box φ hm, stretchRegion_box φ hm,
        restore_shortenBox hReserve hRoom (hCuts v), restore_shortenBox hReserve hRoom (hCuts w)]
      exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (C.disjoint hvw)
        (((C.cell v).mem_finsetCells_iff x).mp hx) (((C.cell w).mem_finsetCells_iff x).mp hy)
    exact Set.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp h
      (((shortenBox A reserve (C.cell v)).mem_finsetCells_iff x).mpr hx)
      (((shortenBox A reserve (C.cell w)).mem_finsetCells_iff x).mpr hy)
  · intro v j
    have h := C.width v j
    exact shortenBox_width hRoom hReserve (hCuts v) j (by omega) (by split_ifs <;> omega)
  · intro v
    exact (C.connected v).mono fun v w => shortenBox_fatFace hReserve hf hRoom (hCuts v) (hCuts w)

def shortenCohortInput {fat reserve : ℤ} {A window : HalfOpenLatticeBox 3} {U : Finset (Site 3)}
    (C : CohortInputBoxChart (fat + 2 * reserve) U window) (hf : 0 < fat)
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hCuts : ∀ v, EligibleBox A (C.box v) reserve) (hWindow : EligibleBox A window reserve) :
    CohortInputBoxChart fat (Finset.univ.biUnion fun v => (shortenBox A reserve (C.box v)).finsetCells)
      (shortenBox A reserve window) := by
  let D := shortenExteriorChart C.asExteriorChart hf hReserve hRoom hCuts
  refine ⟨D.count, C.count_le, D.cell, D.root, D.width, ?_, D.cover, ?_, D.connected⟩
  · intro a b hne
    exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (D.disjoint hne)
      (((D.cell a).mem_finsetCells_iff x).mp hx) (((D.cell b).mem_finsetCells_iff x).mp hy)
  · exact shortenBox_fatFace hReserve hf hRoom (hCuts C.entrance) hWindow C.attaches

end ContinuousRectangleTilings.EarlyWallReserve
