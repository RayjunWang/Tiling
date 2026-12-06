import Theorems.RectangleTilingsTerminalEscapeChart
import Theorems.RectangleTilingsMultiplesTiling

/-! Positive original-tile fillings of the literal local escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours

/-- The actual local escape is positively tileable by original tiles.
This uses the real disjoint partition, not merely a charge computation. -/
theorem exists_local_escape_tiling {P : Finset (Box 3)} (R : ↥P)
    (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hR : ∀ j, (R.val j : ℤ) ∣ a) (hHeight : (a : ℤ) ∣ height)
    (hOrdered : ∀ j, T.lower j ≤ T.upper j)
    (hT : ∀ j, (a : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (a : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (a : ℤ) y (T.lower 1))
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    FiniteRegionTiling P (tailPrismCells start height (cells a T q y)) := by
  classical
  let S := live a T q y
  let C (i : Index) := tailPrismBox start height (primitive a T q y i)
  have hCover : S.biUnion (fun i => (C i).finsetCells) = tailPrismCells start height (cells a T q y) := by
    rw [← live_cover a T q y hOrdered hX]
    ext z
    simp only [Finset.mem_biUnion, C, ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨i, hi, hl, hu, hp⟩
      exact ⟨hl, hu, i, hi, hp⟩
    · rintro ⟨hl, hu, i, hi, hp⟩
      exact ⟨i, hi, hl, hu, hp⟩
  rw [← hCover]
  apply FiniteRegionTiling.biUnion
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    change z ∈ (tailPrismBox start height (primitive a T q y i)).finsetCells at hzi
    change z ∈ (tailPrismBox start height (primitive a T q y j)).finsetCells at hzj
    rw [← tailPrismCells_box] at hzi hzj
    exact Finset.disjoint_left.mp (primitive_disjoint a T q y (hOrdered 1) hX hij)
      ((mem_tailPrismCells _ _ _ z).mp hzi).2.2 ((mem_tailPrismCells _ _ _ z).mp hzj).2.2
  · intro i hi
    have hCO (j : Fin 3) : (C i).lower j ≤ (C i).upper j := by
      refine Fin.cases ?_ (fun j => ?_) j
      · change start ≤ start + (height : ℤ)
        omega
      · exact ((mem_live _ _ _ _ _).mp hi j).le
    have hCD (j : Fin 3) : (R.val j : ℤ) ∣ (C i).upper j - (C i).lower j := by
      revert j
      refine Fin.cases ?_ (fun j => ?_)
      · change (R.val 0 : ℤ) ∣ start + (height : ℤ) - start
        have hd := (hR 0).trans hHeight
        simpa only [add_sub_cancel_left] using hd
      · exact (hR j.succ).trans (primitive_side_divisible a a T q y (dvd_refl _) hT hQ hy i j)
    obtain ⟨tiles, _, hDisj, hTiles⟩ := exists_multipleGridTiling (C i) R hCO hCD
    exact ⟨tiles, hDisj, hTiles⟩

theorem local_escape_charge_zero {P : Finset (Box 3)} (R : ↥P)
    (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hR : ∀ j, (R.val j : ℤ) ∣ a) (hHeight : (a : ℤ) ∣ height)
    (hOrdered : ∀ j, T.lower j ≤ T.upper j)
    (hT : ∀ j, (a : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (a : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (a : ℤ) y (T.lower 1))
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    finiteRegionCharge P (tailPrismCells start height (cells a T q y)) = 0 :=
  (exists_local_escape_tiling R a T q y start height hR hHeight hOrdered hT hQ hy hX).charge_eq_zero

end ContinuousRectangleTilings.TerminalEscapePartition
