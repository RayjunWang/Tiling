import Theorems.RectangleTilingsPrescribedArrayBirth
import Theorems.RectangleTilingsArrayTimeReversal

/-! Place a neutral birth or death between the literal array boundaries. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

theorem neutral_row_of_footprintCharge_zero {n k : ℕ} (M : ℕ+) (a : Fin n → Atom P)
    (hHeight : ∀ j, (a j).height = k)
    (hZero : ∑ j, footprintCharge M movie (a j) = 0) :
    inventoryCharge M movie (indexedArrayInventory a) = 0 := by
  change (((Finset.univ : Finset (Fin n)).val.map a).map (atomCharge M movie)).sum = 0
  rw [Multiset.map_map]
  change ∑ j, atomCharge M movie (a j) = 0
  simp only [atomCharge, hHeight, ← Finset.sum_mul, ← map_sum, hZero, map_zero, zero_mul]

/-- A prescribed neutral birth carries the exact chosen arrays and
the actual top outlets into the interface used by the movie. -/
theorem positiveArrayBirthStage_of_prescribed {M : ℕ+} {upper bound n k height : ℕ}
    (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ)
    (R : GroupedArrayTopExports P M movie upper bound (start + (k : ℤ)) (start + (height : ℤ))
      (B.finsetCells \ arrayRowBase movie scale a))
    (hScale : 0 < scale) (hHeight : ∀ j, (a j).height = k) (hk : k ≤ height)
    (hInside : ∀ j, (arrayFootprint movie (a j) scale).finsetCells ⊆ B.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (arrayFootprint movie (a p) scale).finsetCells
      (arrayFootprint movie (a q) scale).finsetCells)
    (hTile : FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells \
      (arrayOutputTail Finset.univ movie scale start height a ∪ R.region))) :
    ∃ A : ArrayBoundary P movie scale,
      A.carriers.card = n ∧
      (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧
        A.atom ((a j).tile, (a j).anchor) = a j) ∧
      (∀ p ∈ A.carriers, A.height p = k) ∧
      PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A R.region start height := by
  classical
  obtain ⟨A, hCard, hAtom, _, hTail, hRead⟩ :=
    ArrayBoundary.exists_of_placed (movie := movie) (Finset.univ : Finset (Fin n)) a hScale (fun {_} _ {_} _ hd => hPair hd)
  have hFit : A.Fits B.finsetCells height := by
    intro p hp
    obtain ⟨q, _, hEq⟩ := hRead p hp
    exact ⟨(congrArg Atom.height hEq).trans_le ((hHeight q).trans_le hk), by simpa only [hEq] using hInside q⟩
  have hPort : R.region ⊆ extrudedRegion movie start height (B.finsetCells \ arrayRowBase movie scale a) := by
    intro u hu
    have hm := R.contained hu
    change u ∈ extrudedRegion movie (start + (k : ℤ))
      (start + (height : ℤ) - (start + (k : ℤ))).toNat _ at hm
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hk, Int.toNat_natCast] at hm
    have h := (mem_extrudedRegion _ _ _ _ _).mp hm
    have hK : (k : ℤ) ≤ height := by exact_mod_cast hk
    refine (mem_extrudedRegion _ _ _ _ _).mpr ⟨?_, ?_, h.2.2⟩
    · have := h.1
      omega
    · have hh := h.2.1
      rw [Nat.cast_sub hk] at hh
      omega
  have hPortSub : R.region ⊆ extrudedRegion movie start height B.finsetCells := by
    intro u hu
    obtain ⟨hlo, hhi, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hlo, hhi, (Finset.mem_sdiff.mp hx).1⟩
  have hDis : Disjoint R.region (A.above start height) := by
    rw [hTail start height]
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (mem_extrudedRegion _ _ _ _ _).mp (hPort hu)
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp h.2.2).2 (Finset.mem_biUnion.mpr
      ⟨j, hj, (mem_extrudedRegion _ _ _ _ _).mp hv |>.2.2⟩)
  have hEmpty : (ArrayBoundary.empty P movie scale).below start = ∅ := by
    simp [ArrayBoundary.empty, ArrayBoundary.below, arrayInputPrefix]
  refine ⟨A, by simpa using hCard, (fun j => hAtom j (Finset.mem_univ _)), ?_,
    by simp [ArrayBoundary.Fits, ArrayBoundary.empty], hFit, hPortSub, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, _, he⟩ := hRead p hp
    exact (congrArg Atom.height he).trans (hHeight j)
  · rw [hEmpty]
    simp
  · rwa [hEmpty, Finset.empty_union]
  · rw [hEmpty, Finset.empty_union, hTail start height, Finset.union_comm]
    exact hTile

end ContinuousRectangleTilings.ProjectedArray

