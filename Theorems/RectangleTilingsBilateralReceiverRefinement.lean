import Theorems.RectangleTilingsBilateralReceiverPatch
import Theorems.RectangleTilingsBoundedReceiverRefinement
import Theorems.RectangleTilingsPrivateWrapperHoles

/-! Carve both literal boundary receiver prefixes in one global chart refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem bilateralReceiverPrefix_zero (host inner : HalfOpenLatticeBox 3) (reflected : Bool) :
    (bilateralReceiverPrefix host inner reflected 0).finsetCells = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  have hh := ((bilateralReceiverPrefix host inner reflected 0).mem_finsetCells_iff u).mp hu 0
  cases reflected <;> simp only [bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab,
    Function.update_self, Nat.cast_zero, sub_zero, add_zero, Bool.false_eq_true, if_false, if_true] at hh <;> omega

theorem ExteriorFatChart.refine_bilateralReceivers_preserving
    {coarse fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (hFat : 0 < fat) (hCoarse : 28 * (28 * fat + 1) < coarse)
    (inner : Fin A.count → HalfOpenLatticeBox 3) (lowerDepth upperDepth : Fin A.count → ℕ)
    (hNest : ∀ v, (inner v).IsNestedIn (A.cell v))
    (hNormal : ∀ v, (inner v).lower 0 = (A.cell v).lower 0 ∧ (inner v).upper 0 = (A.cell v).upper 0)
    (hInner : ∀ v j, ((28 * fat + 1 : ℕ) : ℤ) ≤ (inner v).upper j - (inner v).lower j)
    (hLower : ∀ v j, j ≠ 0 → ((28 * fat + 1 : ℕ) : ℤ) ≤ (inner v).lower j - (A.cell v).lower j)
    (hUpper : ∀ v j, j ≠ 0 → ((28 * fat + 1 : ℕ) : ℤ) ≤ (A.cell v).upper j - (inner v).upper j)
    (hMiddle : ∀ v, ((28 * fat + 1 : ℕ) : ℤ) ≤ (A.cell v).upper 0 - (upperDepth v : ℤ) -
      ((A.cell v).lower 0 + lowerDepth v))
    (hClosedLower : ∀ v, 0 < lowerDepth v → A.closedFace v 0 false)
    (hClosedUpper : ∀ v, 0 < upperDepth v → A.closedFace v 0 true) :
    let low := fun v => bilateralReceiverPrefix (A.cell v) (inner v) false (lowerDepth v)
    let high := fun v => bilateralReceiverPrefix (A.cell v) (inner v) true (upperDepth v)
    let middle := fun v => bilateralReceiverMiddle (A.cell v) (inner v) (lowerDepth v) (upperDepth v)
    let holes := fun v => (low v).finsetCells ∪ (high v).finsetCells
    ∃ C : ExteriorFatChart fat (region \ Finset.univ.biUnion holes),
      C.count ≤ 28 * A.count ∧
      (∀ v, lowerDepth v = 0 → upperDepth v = 0 → ∃ w, C.cell w = A.cell v) ∧
      ∀ v, 0 < lowerDepth v ∨ 0 < upperDepth v → ∃ w, C.cell w = middle v := by
  classical
  intro low high middle holes
  let mid := 28 * fat + 1
  let pieces (v : Fin A.count) := (A.cell v).finsetCells \ holes v
  have hMid : (0 : ℤ) < mid := by dsimp [mid]; omega
  have hCoarseMid : mid ≤ coarse := by dsimp [mid]; omega
  have hLocal (v : Fin A.count) : ∃ Q : ExteriorFatChart mid (pieces v), Q.count ≤ 28 ∧
      (lowerDepth v = 0 → upperDepth v = 0 → ∃ w, Q.cell w = A.cell v) ∧
      (0 < lowerDepth v ∨ 0 < upperDepth v → ∃ w, Q.cell w = middle v) := by
    by_cases hv : 0 < lowerDepth v ∨ 0 < upperDepth v
    · obtain ⟨Q, hQ, mark, hMark⟩ := exists_bilateralReceiverPatch (A.cell v) (inner v) (lowerDepth v)
        (upperDepth v) mid hMid (hNest v) (hNormal v) (hInner v) (hLower v) (hUpper v) (hMiddle v)
      exact ⟨Q, hQ, fun hl hu => (by omega : False).elim, fun _ => ⟨mark, hMark⟩⟩
    · have hl : lowerDepth v = 0 := by omega
      have hu : upperDepth v = 0 := by omega
      have hHoles : holes v = ∅ := by simp only [holes, low, high, hl, hu, bilateralReceiverPrefix_zero, Finset.union_empty]
      have hPiece : pieces v = (A.cell v).finsetCells := by simp only [pieces, hHoles, Finset.sdiff_empty]
      let Q := ExteriorFatChart.singleBox mid (A.cell v) (fun j => (Int.ofNat_le.mpr hCoarseMid).trans (A.width v j))
      let Q' : ExteriorFatChart mid (pieces v) :=
        ⟨Q.count, Q.cell, Q.root, Q.cover.trans hPiece.symm, Q.disjoint, Q.width, Q.connected⟩
      exact ⟨Q', by change 1 ≤ 28; decide, fun _ _ => ⟨Q.root, rfl⟩, fun hh => (hv hh).elim⟩
  choose patch hCount hPreserve hMiddleCell using hLocal
  have hInside (v) : pieces v ⊆ (A.cell v).finsetCells := Finset.sdiff_subset
  have hFree (v) (axis : Fin 3) (side : Bool) : A.closedFace v axis (!side) ∨
      ∀ x ∈ (A.cell v).finsetCells,
        (if side then x axis = (A.cell v).lower axis else x axis + 1 = (A.cell v).upper axis) → x ∈ pieces v := by
    by_cases ha : axis = 0
    · subst axis
      cases side
      · by_cases hu : 0 < upperDepth v
        · exact Or.inl (hClosedUpper v hu)
        · right
          have hZero : upperDepth v = 0 := by omega
          intro x hx hFace
          apply Finset.mem_sdiff.mpr ⟨hx, ?_⟩
          intro hh
          rcases Finset.mem_union.mp hh with hl | hu
          · have hLow := ((low v).mem_finsetCells_iff x).mp hl 0
            simp only [low, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
              Bool.false_eq_true, if_false] at hLow
            have hM := hMiddle v
            simp only [Bool.false_eq_true, if_false] at hFace
            omega
          · change x ∈ (bilateralReceiverPrefix (A.cell v) (inner v) true (upperDepth v)).finsetCells at hu
            rw [hZero, bilateralReceiverPrefix_zero] at hu
            exact Finset.notMem_empty _ hu
      · by_cases hl : 0 < lowerDepth v
        · exact Or.inl (hClosedLower v hl)
        · right
          have hZero : lowerDepth v = 0 := by omega
          intro x hx hFace
          apply Finset.mem_sdiff.mpr ⟨hx, ?_⟩
          intro hh
          rcases Finset.mem_union.mp hh with hl | hu
          · change x ∈ (bilateralReceiverPrefix (A.cell v) (inner v) false (lowerDepth v)).finsetCells at hl
            rw [hZero, bilateralReceiverPrefix_zero] at hl
            exact Finset.notMem_empty _ hl
          · have hHigh := ((high v).mem_finsetCells_iff x).mp hu 0
            simp only [high, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self, if_true] at hHigh
            have hM := hMiddle v
            simp only [if_true] at hFace
            omega
    · right
      intro x hx hFace
      apply Finset.mem_sdiff.mpr ⟨hx, ?_⟩
      intro hh
      have hBounds : (inner v).lower axis ≤ x axis ∧ x axis < (inner v).upper axis := by
        rcases Finset.mem_union.mp hh with hl | hu
        · simpa only [low, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne ha] using
            ((low v).mem_finsetCells_iff x).mp hl axis
        · simpa only [high, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne ha] using
            ((high v).mem_finsetCells_iff x).mp hu axis
      have hL := hLower v axis ha
      have hU := hUpper v axis ha
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hFace <;> omega
  obtain ⟨C₀, hNewCount, hNewCells⟩ := A.refine_boundedReceiverCells_preserving 28 (by decide) hFat hCoarse
    pieces patch hCount hInside hFree
  have hHoleSubset (v) : holes v ⊆ (A.cell v).finsetCells := by
    intro x hx
    rcases Finset.mem_union.mp hx with hl | hu
    · have hh := ((low v).mem_finsetCells_iff x).mp hl
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hj : j = 0
      · subst j
        have hn := hh 0
        simp only [low, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
          Bool.false_eq_true, if_false] at hn
        have hm := hMiddle v
        exact ⟨hn.1, by omega⟩
      · have hn := hh j
        simp only [low, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at hn
        exact ⟨(hNest v j).1.trans hn.1, hn.2.trans_le (hNest v j).2.2⟩
    · have hh := ((high v).mem_finsetCells_iff x).mp hu
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      by_cases hj : j = 0
      · subst j
        have hn := hh 0
        simp only [high, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self, if_true] at hn
        have hm := hMiddle v
        exact ⟨by omega, hn.2⟩
      · have hn := hh j
        simp only [high, bilateralReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at hn
        exact ⟨(hNest v j).1.trans hn.1, hn.2.trans_le (hNest v j).2.2⟩
  have hDisjoint : Pairwise fun v w => Disjoint (A.cell v).finsetCells (A.cell w).finsetCells := by
    intro v w hvw
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (A.disjoint hvw)
      (((A.cell v).mem_finsetCells_iff x).mp hx) (((A.cell w).mem_finsetCells_iff x).mp hy)
  have hRegion : Finset.univ.biUnion pieces = region \ Finset.univ.biUnion holes := by
    change (Finset.univ.biUnion fun v => (A.cell v).finsetCells \ holes v) = _
    rw [PrivateWrapper.biUnion_sdiff_owned _ _ hDisjoint hHoleSubset, A.cover]
  let C : ExteriorFatChart fat (region \ Finset.univ.biUnion holes) :=
    ⟨C₀.count, C₀.cell, C₀.root, C₀.cover.trans hRegion, C₀.disjoint, C₀.width, C₀.connected⟩
  refine ⟨C, hNewCount, ?_, ?_⟩
  · intro v hl hu
    obtain ⟨w, hw⟩ := hPreserve v hl hu
    obtain ⟨z, hz⟩ := hNewCells v w
    exact ⟨z, hz.trans hw⟩
  · intro v hv
    obtain ⟨w, hw⟩ := hMiddleCell v hv
    obtain ⟨z, hz⟩ := hNewCells v w
    exact ⟨z, hz.trans hw⟩

end ContinuousRectangleTilings
