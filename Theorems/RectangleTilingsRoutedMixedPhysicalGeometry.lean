import Theorems.RectangleTilingsRoutedPhysicalFiller

/-! Local input clearance and wider output spacing in the same receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.RoutedFragmentHoles.Family

open BoundedHoleSchedule

variable {V E : Type} {P : Finset (Box 3)} {cell : V → HalfOpenLatticeBox 3} {M a K gap : ℕ}
    (F : RoutedFragmentHoles.Family (E := E) P cell M a K gap)

/-- Existing bounded fragments may keep the smaller local clearance.
Only the newly routed interfaces are placed at the larger gap. -/
theorem mixed_physical_geometry {ι : Type} [Fintype E] (minimum bound margin separation : ℕ)
    (hMin : 0 < minimum) (hMinA : minimum ≤ a) (hMargin : margin ≤ gap) (hSep : separation ≤ gap)
    (old : Finset ι) (H : ι → HalfOpenLatticeBox 3) (v : V)
    (hOrdered : (cell v).lower 0 ≤ (cell v).upper 0)
    (hNested : ∀ p ∈ old, (H p).IsNestedIn (cell v))
    (hThickness : ∀ p ∈ old, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
      (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hBoundary : ∀ p ∈ old, ∀ j,
      ((H p).lower j = (cell v).lower j ∨ (margin : ℤ) ≤ (H p).lower j - (cell v).lower j) ∧
      ((H p).upper j = (cell v).upper j ∨ (margin : ℤ) ≤ (cell v).upper j - (H p).upper j))
    (hOldSep : (old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (separation : ℤ))
    (hOuter : Pairwise fun e f => Disjoint (F.outer e).frame.box.cells (F.outer f).frame.box.cells)
    (hAvoid : ∀ e, (v = (F.outer e).frame.lowerCell ∨ v = (F.outer e).frame.upperCell) →
      Disjoint (F.outer e).frame.box.finsetCells (old.biUnion (fun p => (H p).finsetCells))) :
    Geometry minimum (max bound (2 * (a * M))) margin (separation : ℤ)
      ((cell v).lower 0) (depth (cell v)) (footprint (cell v)) (F.allIndices old v) (F.allBox H v) := by
  let total := max bound (2 * (a * M))
  have ha : 0 < a := hMin.trans_le hMinA
  have hA : (minimum : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr hMinA
  have hO : (bound : ℤ) ≤ (total : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hP : 2 * ((a * M : ℕ) : ℤ) ≤ (total : ℤ) := by exact_mod_cast le_max_right bound (2 * (a * M))
  have hm : (margin : ℤ) ≤ (gap : ℤ) := Int.ofNat_le.mpr hMargin
  have hs : (separation : ℤ) ≤ (gap : ℤ) := Int.ofNat_le.mpr hSep
  have hOldPos (p : ι) (hp : p ∈ old) (j : Fin 3) : (H p).lower j < (H p).upper j := by
    have h := (hThickness p hp j).1
    have hn : (0 : ℤ) < minimum := by exact_mod_cast hMin
    omega
  have hBounds (p : ι ⊕ F.Index) (hp : p ∈ F.allIndices old v) (j : Fin 3) :
      (minimum : ℤ) ≤ (F.allBox H v p).upper j - (F.allBox H v p).lower j ∧
      (F.allBox H v p).upper j - (F.allBox H v p).lower j ≤ (total : ℤ) := by
    cases p with
    | inl p =>
      obtain ⟨hl, hu⟩ := hThickness p (Finset.inl_mem_disjSum.mp hp) j
      exact ⟨hl, hu.trans hO⟩
    | inr p =>
      obtain ⟨hl, hu, _⟩ := F.thickness v p j
      exact ⟨hA.trans hl, hu.trans hP⟩
  have hSides (p : ι ⊕ F.Index) (hp : p ∈ F.allIndices old v) (j : Fin 3) :
      ((F.allBox H v p).lower j = (cell v).lower j ∨
        (margin : ℤ) ≤ (F.allBox H v p).lower j - (cell v).lower j) ∧
      ((F.allBox H v p).upper j = (cell v).upper j ∨
        (margin : ℤ) ≤ (cell v).upper j - (F.allBox H v p).upper j) := by
    cases p with
    | inl p => exact hBoundary p (Finset.inl_mem_disjSum.mp hp) j
    | inr p =>
      obtain ⟨hl, hu⟩ := F.boundary_clearance ha v p (Finset.inr_mem_disjSum.mp hp) j
      exact ⟨hl.imp id (fun h => hm.trans h), hu.imp id (fun h => hm.trans h)⟩
  have hPair : (F.allIndices old v : Set (ι ⊕ F.Index)).Pairwise fun p q =>
      (F.allBox H v p).SeparatedBy (F.allBox H v q) (separation : ℤ) := by
    intro p hp q hq hne
    cases p with
    | inl p =>
      cases q with
      | inl q =>
        exact hOldSep (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq)
          (fun h => hne (congrArg Sum.inl h))
      | inr q =>
        obtain ⟨j, hj⟩ := (F.fragment_old_separated ha old H v hOldPos hAvoid q
          (Finset.inr_mem_disjSum.mp hq) p (Finset.inl_mem_disjSum.mp hp)).lower_gap hs
        exact ⟨j, hj.symm⟩
    | inr p =>
      cases q with
      | inl q =>
        exact (F.fragment_old_separated ha old H v hOldPos hAvoid p
          (Finset.inr_mem_disjSum.mp hp) q (Finset.inl_mem_disjSum.mp hq)).lower_gap hs
      | inr q =>
        exact (F.separated ha hOuter v (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq)
          (fun h => hne (congrArg Sum.inr h))).lower_gap hs
  exact geometry_of_ambient (cell v) hOrdered minimum total margin separation (F.allIndices old v) (F.allBox H v)
    (F.all_nested ha old H v hNested) (fun p hp j => (hBounds p hp j).1) (fun p hp j => (hBounds p hp j).2)
    (fun p hp j => (hSides p hp j).1) (fun p hp j => (hSides p hp j).2) hPair

end ContinuousRectangleTilings.RoutedFragmentHoles.Family
