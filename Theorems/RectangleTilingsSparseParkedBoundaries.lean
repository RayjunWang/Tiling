import Theorems.RectangleTilingsBoundaryHeightNormalization
import Theorems.RectangleTilingsSparseRelationRealization
import Theorems.RectangleTilingsBottomEmission

/-! The sparse parking invariants track the actual parked anchors. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages SparseDetours

/-- Literal endpoint height offsets do not affect the normalized
parking geometry. -/
theorem Boundary_normalized_isSparse {a g S : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2}
    (B : Boundary a)
    (hMargin : ∀ p ∈ B.anchors, BoundaryMargin a g base p)
    (hSep : ∀ p ∈ B.anchors, ∀ q ∈ B.anchors, p ≠ q → (square a p).SeparatedBy (square a q) (S : ℤ)) :
    IsSparse M base S g (B.normalizeHeights M) :=
  ⟨fun p _ => phaseHeight_bounds M (B.height p), hMargin, hSep⟩

/-- The union of old and new parked packets has the exact sum of their
anchor counts. -/
theorem IsSparse.append_with_count {a g S : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2}
    {A B : Boundary a} (hA : IsSparse M base S g A) (hB : IsSparse M base S g B)
    (ha : 0 < a) (hd : Disjoint A.footprints B.footprints)
    (hCross : ∀ p ∈ B.anchors, ∀ q ∈ A.anchors, (square a p).SeparatedBy (square a q) (S : ℤ)) :
    IsSparse M base S g (A.append B hd) ∧ (A.append B hd).anchors.card = A.anchors.card + B.anchors.card :=
  ⟨hA.append hB hd hCross, Finset.card_union_of_disjoint (A.anchor_disjoint B ha hd)⟩

/-- Strict sparse margins give the thick-or-contact geometry for the
stationary squares in a physical absorption stage. -/
theorem IsSparse.bottomPortClearance {a g S C : ℕ} {M : ℕ+} {base : HalfOpenLatticeBox 2} {X : Boundary a}
    (h : IsSparse M base S g X) (ha : C ≤ a) (hg : 6 * C ≤ g) (hS : g ≤ S)
    (hBase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j) :
    BottomPortClearance C base X.anchors (square a) := by
  have hc : (C : ℤ) ≤ g := Int.ofNat_le.mpr (by omega)
  have ha' : (C : ℤ) ≤ a := Int.ofNat_le.mpr ha
  have hsep : 6 * (C : ℤ) ≤ S := by exact_mod_cast hg.trans hS
  refine ⟨hBase, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    have hm := h.margin p hp j
    change base.lower j ≤ p j ∧ p j ≤ p j + (a : ℤ) ∧ p j + (a : ℤ) ≤ base.upper j
    omega
  · intro p _ j
    change (C : ℤ) ≤ p j + (a : ℤ) - p j
    omega
  · intro p hp j
    have hm := (h.margin p hp j).1
    exact Or.inr (by change (C : ℤ) ≤ p j - base.lower j; omega)
  · intro p hp j
    have hm := (h.margin p hp j).2
    exact Or.inr (by change (C : ℤ) ≤ base.upper j - (p j + (a : ℤ)); omega)
  · exact fun p hp q hq hn => (h.separated p hp q hq hn).lower_gap hsep

end ContinuousRectangleTilings.SparseRelationRealization
