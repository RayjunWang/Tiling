import Theorems.RectangleTilingsCausalOutsideBank
import Theorems.RectangleTilingsPositiveParkedChainFamily

/-! The full set of original and parked connectors is disjoint. A
source stays clear of every preselected envelope, including future ones. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

theorem original_disjoint
    (hSame : ∀ p q : Key D, p ≠ q → p.1 = q.1 →
      Disjoint (originalAt D p).outgoing.footprint.finsetCells (originalAt D q).outgoing.footprint.finsetCells) :
    Pairwise fun p q : Key D => Disjoint (originalAt D p).cells (originalAt D q).cells := by
  intro p q hne
  by_cases hCell : p.1 = q.1
  · exact (originalAt D p).disjoint_of_lane_disjoint (originalAt D q) (hSame p q hne hCell)
  have hRead {p q : Key D} (h : p.1.val < q.1.val) :
      (C.cell p.1.val).upper ≤ (C.cell q.1.val).lower := by
    rw [C.cell_upper p.1.isLt, C.cell_lower q.1.isLt]
    exact C.cut_mono h q.1.isLt.le
  rcases lt_or_gt_of_ne (fun h : p.1.val = q.1.val => hCell (Fin.ext h)) with h | h
  · exact (originalAt D p).disjoint_of_ordered_times (originalAt D q)
      (((D p.1).original_end p.2).trans ((hRead h).trans ((D q.1).original_start q.2)))
  · exact ((originalAt D q).disjoint_of_ordered_times (originalAt D p)
      (((D q.1).original_end q.2).trans ((hRead h).trans ((D p.1).original_start p.2)))).symm

theorem channels_disjoint_from_preselectedBank
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
    (key : Key D ↪ τ) (hKey : ∀ p, key p ∈ I)
    (hDest : ∀ p, (parkedAt D p).outgoing.footprint.IsNestedIn
      (L.box (key p, (parkedAt D p).outgoing.normal)))
    (hAway : ∀ p q, q ∈ I → ∀ n,
      Disjoint (L.box (q, n)).finsetCells (originalAt D p).outgoing.footprint.finsetCells)
    (hSame : ∀ p q : Key D, p ≠ q → p.1 = q.1 →
      Disjoint (originalAt D p).outgoing.footprint.finsetCells (originalAt D q).outgoing.footprint.finsetCells) :
    (∀ p q : Key D, Disjoint (originalAt D p).cells (parkedAt D q).cells) ∧
      Pairwise fun p q : Key D =>
        Disjoint ((originalAt D p).cells ∪ (parkedAt D p).cells)
          ((originalAt D q).cells ∪ (parkedAt D q).cells) := by
  have hCross (p q : Key D) : Disjoint (originalAt D p).cells (parkedAt D q).cells :=
    (originalAt D p).disjoint_of_lane_disjoint (parkedAt D q)
      ((hAway p (key q) (hKey q) (parkedAt D q).outgoing.normal).symm.mono_right
        (hDest q).finsetCells_subset)
  have hPark (p q : Key D) (hne : p ≠ q) : Disjoint (parkedAt D p).cells (parkedAt D q).cells := by
    apply (parkedAt D p).disjoint_of_lane_disjoint (parkedAt D q)
    have hp : (key p, (parkedAt D p).outgoing.normal) ∈ I.product Finset.univ :=
      Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩
    have hq : (key q, (parkedAt D q).outgoing.normal) ∈ I.product Finset.univ :=
      Finset.mem_product.mpr ⟨hKey q, Finset.mem_univ _⟩
    have hApart := L.separated hp hq (fun he => hne (key.injective (congrArg Prod.fst he)))
    exact (hApart.disjoint_finsetCells (Int.natCast_nonneg gap)).mono
      (hDest p).finsetCells_subset (hDest q).finsetCells_subset
  refine ⟨hCross, fun p q hne => ?_⟩
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨original_disjoint D hSame hne, hCross p q⟩,
      Finset.disjoint_union_right.mpr ⟨(hCross q p).symm, hPark p q hne⟩⟩

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch
