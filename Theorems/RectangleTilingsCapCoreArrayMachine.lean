import Theorems.RectangleTilingsCapCoreChartRoom
import Theorems.RectangleTilingsClearArrayMachineGrid
import Theorems.RectangleTilingsMixedCapCollars

/-! Place the actual global endpoint machine in a cell of the mixed cap chart. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def capCoreMachineRoom (M : ℕ+) (length : Fin 3 → ℕ)
    (count width gap margin : ℕ) : ℕ :=
  Finset.univ.sup fun j => (count + 1) * ((length j + width + 2 * gap + 1) * (M : ℕ)) + 2 * margin

/-- The cap chart and all endpoint cells are constructed together.
Physical guards can extend far in one coordinate. Only an actual
short side of each guard participates in the room budget. -/
theorem MixedCapCollars.exists_coreArrayMachine {ι κ : Type}
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {B : HalfOpenLatticeBox 3}
    {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad : ℕ} {radius space : ℤ}
    (fat count : ℕ) (hFat : 0 < fat)
    (O : κ → HalfOpenLatticeBox 3) (obstacles : Finset κ)
    (rows cols width depth side margin outerMargin gap bound n : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols)
    (hRows : 0 < rows) (hCols : 0 < cols) (hWidth : 0 < width) (hDepth : 0 < depth)
    (hWP : (M : ℕ) ∣ width) (hDP : (M : ℕ) ∣ depth)
    (hSide : 0 < side) (hSP : (M : ℕ) ∣ side)
    (hSize : 2 * margin + side ≤ width)
    (hDepthSize : 2 * margin + side + n * (side + margin) ≤ depth)
    (hCount : obstacles.card ≤ count)
    (hOrdered : ∀ p ∈ obstacles, ∀ j, (O p).lower j ≤ (O p).upper j)
    (hShort : ∀ p ∈ obstacles, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ)) :
    let length : Fin 3 → ℕ := ![rows * width, cols * width, depth]
    let room := capCoreMachineRoom M length count bound gap outerMargin
    let C := 27 * max fat room + 1
    ∀ (X : MixedCapCollars P M movie B I F start height pad C radius space),
    (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion fun p => (X.outer p).finsetCells),
    ∃ machine : HalfOpenLatticeBox 3, ∃ cell : Fin n → HalfOpenLatticeBox 3,
      A.count ≤ ((2 * I.card + 2) * (2 * I.card + 2)) ^ 3 + 27 * I.card ∧
      machine.IsNestedIn (A.cell A.root) ∧
      (∀ j, machine.upper j - machine.lower j = (length j : ℤ)) ∧
      (∀ p ∈ obstacles, machine.SeparatedBy (O p) (gap : ℤ)) ∧
      (∀ p j, (cell p).upper j - (cell p).lower j = (side : ℤ)) ∧
      (∀ p, (cell p).IsNestedIn machine ∧ (cell p).IsNestedIn (A.cell A.root)) ∧
      (∀ p j (S : HalfOpenLatticeBox 3), (S = arrayGridStrip machine 0 width (row p).val ∨
        S = arrayGridStrip machine 1 width (col p).val) →
        S.lower j + (margin : ℤ) ≤ (cell p).lower j ∧ (cell p).upper j + (margin : ℤ) ≤ S.upper j) ∧
      Pairwise (fun p q => (cell p).SeparatedBy (cell q) (margin : ℤ)) := by
  intro length room C X hB
  have hMin (p : ι) (hp : p ∈ I) (j : Fin 3) : (C : ℤ) ≤ (X.outer p).upper j - (X.outer p).lower j :=
    (Int.ofNat_le.mpr (le_max_right pad C)).trans (X.fat p hp j)
  obtain ⟨A, hA, hRoom⟩ := exists_capCoreChart_with_room I B X.outer fat room hFat hB
    X.nested hMin X.nonspanning X.wall_lower X.wall_upper X.separated
  have hAvail (j : Fin 3) : ((((obstacles.card + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ)
      + 2 * (outerMargin : ℤ) ≤ (A.cell A.root).upper j - (A.cell A.root).lower j := by
    have hC : (obstacles.card + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) + 2 * outerMargin ≤ room := by
      apply le_trans _ (Finset.le_sup (f := fun j : Fin 3 =>
        (count + 1) * ((length j + bound + 2 * gap + 1) * (M : ℕ)) + 2 * outerMargin) (Finset.mem_univ j))
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hCount)) _
    have h := (Int.ofNat_le.mpr hC).trans (hRoom A.root j)
    push_cast at h ⊢
    exact h
  obtain ⟨machine, cell, hNest, hLength, _, hAway, hSideWidth, hCell, hStrips, hApart⟩ :=
    exists_clearArrayMachineEndpointGrid (A.cell A.root) obstacles O M rows cols width depth side margin
      outerMargin gap bound n row col hRows hCols hWidth hDepth hWP hDP hSide hSP hSize hDepthSize hOrdered
      hShort hAvail
  exact ⟨A, machine, cell, hA, hNest, hLength, hAway, hSideWidth,
    (fun p => ⟨hCell p, fun j => ⟨((hNest j).1.trans (hCell p j).1),
      (hCell p j).2.1, (hCell p j).2.2.trans (hNest j).2.2⟩⟩), hStrips, hApart⟩

end ContinuousRectangleTilings

