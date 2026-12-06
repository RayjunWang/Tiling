import Theorems.RectangleTilingsStartingDirectGuard
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary

/-! Direct guard neighborhoods stay inside the real rounded receiver after clipping to physical walls. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

/-- The furthest endpoint of the direct collar in each oriented coordinate. -/
def directUpper (C : StartingColumnCollar) : Site 3 :=
  ![(C.footprintWidth 0 : ℤ) + max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ),
    (C.footprintWidth 1 : ℤ) + (C.collarWidth 0 : ℤ),
    (C.footprintWidth 2 : ℤ) + (C.collarWidth 1 : ℤ)]

theorem directBase_subset_directHull (C : StartingColumnCollar) :
    C.directBase ⊆ (openCornerBox C.anchor C.reflected 0 C.directUpper).finsetCells := by
  intro x hx
  have hu₀ : (C.extensionWidth 0 : ℤ) ≤ max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ) := le_max_left _ _
  have hu₁ : (C.extensionWidth 1 : ℤ) ≤ max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ) := le_max_right _ _
  have hn : (0 : ℤ) ≤ max (C.extensionWidth 0 : ℤ) (C.extensionWidth 1 : ℤ) :=
    (Int.natCast_nonneg _).trans hu₀
  simp only [directBase, Finset.mem_union, face, corner, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_openCornerRect, Nat.cast_add] at hx
  rw [mem_openCornerBox]
  intro j
  fin_cases j <;> simp [directUpper] <;> omega

/-- Reserve at a near face can be supplied by geometric slack or by
the actual ambient wall. No points beyond that wall enter this halo. -/
theorem directGuard_clipped_subset_enclosure (C : StartingColumnCollar)
    (B Q : HalfOpenLatticeBox 3) (lo hi : Site 3) (guard : ℤ)
    (hNear : ∀ j, lo j + guard ≤ 0 ∨ lo j = openCornerAmbientLo C.anchor C.reflected B j)
    (hFar : ∀ j, C.directUpper j + guard ≤ hi j)
    (hQ : ∀ j, Q.lower j < Q.upper j) (hIn : Q.finsetCells ⊆ C.directBase) :
    (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆
      (openCornerBox C.anchor C.reflected lo hi).finsetCells := by
  let H := openCornerBox C.anchor C.reflected 0 C.directUpper
  have hNest := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hQ
    (hIn.trans C.directBase_subset_directHull)
  intro x hx
  obtain ⟨hqx, hbx⟩ := Finset.mem_inter.mp hx
  have hq := ((Q.guardNeighborhood guard).mem_finsetCells_iff _).mp hqx
  have hb := (B.mem_finsetCells_iff _).mp hbx
  apply (mem_openCornerBox _ _ _ _ _).mpr
  intro j
  have hJn := hNest j
  have hq' := hq j
  have hb' := hb j
  have hFar' := hFar j
  change Q.lower j - guard ≤ x j ∧ x j < Q.upper j + guard at hq'
  change H.lower j ≤ Q.lower j ∧ Q.lower j ≤ Q.upper j ∧ Q.upper j ≤ H.upper j at hJn
  rcases hNear j with h | h
  · cases hs : C.reflected j <;>
      simp [H, openCornerBox, openCornerCoordinate, hs] at hJn ⊢ <;> omega
  · cases hs : C.reflected j <;>
      simp [H, openCornerBox, openCornerCoordinate, openCornerAmbientLo, hs] at hJn h ⊢ <;> omega

/-- The clipped halo can only meet part of a cohort assigned to this
same receiver. The other local receivers and all late regions are irrelevant
once their literal disjointness with this rounded receiver is established. -/
theorem directGuard_avoids_of_clipped_enclosure
    (Q B R : HalfOpenLatticeBox 3) (guard : ℤ) (near far : Finset (Site 3))
    (hClip : (Q.guardNeighborhood guard).finsetCells ∩ B.finsetCells ⊆ R.finsetCells)
    (hNear : Disjoint near (Q.guardNeighborhood guard).finsetCells)
    (hFar : Disjoint far R.finsetCells) (hIn : far ⊆ B.finsetCells) :
    Disjoint (near ∪ far) (Q.guardNeighborhood guard).finsetCells := by
  refine Finset.disjoint_union_left.mpr ⟨hNear, Finset.disjoint_left.mpr ?_⟩
  intro x hx hq
  exact Finset.disjoint_left.mp hFar hx (hClip (Finset.mem_inter.mpr ⟨hq, hIn hx⟩))

end ContinuousRectangleTilings.StartingColumnCollar

