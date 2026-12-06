import Theorems.RectangleTilingsCapCoreArrayMachine
import Theorems.RectangleTilingsInwardChartCapStage

/-! Build the inward cap on the actual shared array machine rather
than taking a cap chart or endpoint room as input. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_mixedCapWithMachine_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor pad : ℕ) (hPad : 0 < pad) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C minScale capHeight : ℕ, ∃ radius : ℤ, 0 < C ∧ floor ≤ C ∧ 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound arrayGap : ℕ, ∃ room fat arrayBound portBound : ℕ, 0 < fat ∧
    ∀ {ι κ : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 3),
    I.card ≤ countBound →
    let physical := I.biUnion fun p => (F p).finsetCells
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    ∀ (O : κ → HalfOpenLatticeBox 3) (obstacles : Finset κ)
      (obsCount rows cols width depth side margin outerMargin gap bound n : ℕ)
      (row : Fin n → Fin rows) (col : Fin n → Fin cols) (out : Fin n)
      (start : ℤ) (height : ℕ) (space : ℤ),
    0 < rows → 0 < cols → 0 < width → 0 < depth → (M : ℕ) ∣ width → (M : ℕ) ∣ depth →
    0 < side → (M : ℕ) ∣ side → 2 * margin + side ≤ width →
    2 * margin + side + n * (side + margin) ≤ depth →
    obstacles.card ≤ obsCount → room ≤ side →
    (∀ p ∈ obstacles, ∀ j, (O p).lower j ≤ (O p).upper j) →
    (∀ p ∈ obstacles, ∃ j, (O p).upper j - (O p).lower j ≤ (bound : ℤ)) →
    (row out).val = height % (M : ℕ) + 1 → (col out).val = 0 → capHeight ≤ height →
    let length : Fin 3 → ℕ := ![rows * width, cols * width, depth]
    let roomFloor := capCoreMachineRoom M length obsCount bound gap outerMargin
    let coarse := 27 * max fat roomFloor + 1
    ∀ (X : MixedCapCollars P M movie B I F start height pad coarse radius space),
    (∀ j, (coarse : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
    ∃ machine : HalfOpenLatticeBox 3, ∃ cell : Fin n → HalfOpenLatticeBox 3,
    ∃ A : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
    ∃ ports : LiteralMoviePorts M movie start (C + (M : ℕ)) portBound false channels,
      (∀ j, machine.upper j - machine.lower j = (length j : ℤ)) ∧
      (∀ p ∈ obstacles, machine.SeparatedBy (O p) (gap : ℤ)) ∧
      (∀ p, (cell p).IsNestedIn machine) ∧
      (∀ p j, (cell p).upper j - (cell p).lower j = (side : ℤ)) ∧
      (∀ p j (S : HalfOpenLatticeBox 3), (S = arrayGridStrip machine 0 width (row p).val ∨
        S = arrayGridStrip machine 1 width (col p).val) →
        S.lower j + (margin : ℤ) ≤ (cell p).lower j ∧ (cell p).upper j + (margin : ℤ) ≤ S.upper j) ∧
      Pairwise (fun p q => (cell p).SeparatedBy (cell q) (margin : ℤ)) ∧
      A.carriers.card ≤ arrayBound ∧ (∀ p ∈ A.carriers, A.height p = height) ∧
      A.OutputRoomSlots M machine width arrayGap ∧
      (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
      Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
      (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) space) ∧
      (∀ p (q : ↥I), (X.collars q).count = 0 → (ports.footprint p).SeparatedBy (X.outer q.val) 0) ∧
      (∀ p j, movie.succAbove j = ports.normal p →
        ((ports.footprint p).lower j = B.lower j ∨ (pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j) ∧
        ((ports.footprint p).upper j = B.upper j ∨ (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) ∧
      PositiveArrayStage B.finsetCells A (ArrayBoundary.empty P movie scale)
        (extrudedRegion movie start height physical ∪ channels) start height ∧
      (∀ p j, movie.succAbove j ≠ ports.normal p →
        B.lower j + guard ≤ (ports.footprint p).lower j ∧
        (ports.footprint p).upper j + guard ≤ B.upper j) ∧
      (∀ p j, movie.succAbove j = ports.normal p →
        (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
        ((pad : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨
          (pad : ℤ) ≤ B.upper j - (ports.footprint p).upper j)) := by
  obtain ⟨C, minScale, capHeight, radius, hC, hFloor, hMin, hRad, compile⟩ :=
    hP.exists_inwardChartCapStage_four M hM movie floor pad hPad guard hGuard
  refine ⟨C, minScale, capHeight, radius, hC, hFloor, hMin, hRad, ?_⟩
  intro scale hScale hPhase countBound arrayGap
  let chartCount := ((2 * countBound + 2) * (2 * countBound + 2)) ^ 3 + 27 * countBound
  obtain ⟨room, fat, clearance, arrayBound, portBound, hFat, hGap, compile⟩ :=
    compile scale hScale hPhase countBound chartCount arrayGap
  refine ⟨room, fat, arrayBound, portBound, hFat, ?_⟩
  intro ι κ I B F hCount physical hZero O obstacles obsCount rows cols width depth side margin outerMargin gap bound n
    row col out start height space hRows hCols hWidth hDepth hWP hDP hSide hSP hSize hDepthSize
    hObs hRoom hOrder hShort hRow hCol hHeight length roomFloor coarse X hB hBaseSpan
  obtain ⟨A, machine, cell, hA, hMachine, hLength, hAway, hWidthCell, hNestCell, hStrips, hCellApart⟩ :=
    MixedCapCollars.exists_coreArrayMachine fat obsCount hFat O obstacles rows cols width depth side margin
      outerMargin gap bound n row col hRows hCols hWidth hDepth hWP hDP hSide hSP hSize hDepthSize
      hObs hOrder hShort X hB
  have hACount : A.count ≤ chartCount := by
    have hc := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hCount) 2
    have hp := Nat.pow_le_pow_left (Nat.mul_le_mul hc hc) 3
    exact hA.trans (Nat.add_le_add hp (Nat.mul_le_mul_left 27 hCount))
  have hCellRoom (j : Fin 3) : (room : ℤ) ≤ (cell out).upper j - (cell out).lower j :=
    (Int.ofNat_le.mpr hRoom).trans (hWidthCell out j).ge
  have hGap' (j : Fin 3) (Q : HalfOpenLatticeBox 3)
      (hQ : Q = arrayGridStrip machine 0 width (row out).val ∨
        Q = arrayGridStrip machine 1 width (col out).val) :
      Q.lower j ≤ (cell out).lower j ∧ (cell out).lower j ≤ (cell out).upper j ∧
        (cell out).upper j ≤ Q.upper j := by
    obtain ⟨hl, hu⟩ := hStrips out j Q hQ
    have hm := Int.natCast_nonneg margin
    exact ⟨by omega, (hNestCell out).1 j |>.2.1, by omega⟩
  have hR : (cell out).IsNestedIn (arrayGridStrip machine 0 width (height % (M : ℕ) + 1)) := by
    rw [← hRow]
    exact fun j => hGap' j _ (Or.inl rfl)
  have hL : (cell out).IsNestedIn (arrayGridStrip machine 1 width 0) := by
    rw [← hCol]
    exact fun j => hGap' j _ (Or.inr rfl)
  have hEdis : (I : Set ι).PairwiseDisjoint (fun p => (X.outer p).finsetCells) :=
    fun _ hp _ hq hn => (X.separated hp hq hn).disjoint_finsetCells (by positivity)
  have hEW (p : ι) (hp : p ∈ I) (j : Fin 3) :
      (pad : ℤ) ≤ (X.outer p).upper j - (X.outer p).lower j :=
    (Int.ofNat_le.mpr (le_max_left pad coarse)).trans (X.fat p hp j)
  have hMargin (q : ↥I) (p : Fin (X.collars q).count) :
      let j := (X.collars q).normal p
      (pad : ℤ) ≤ ((X.collars q).box p).upper j - ((X.collars q).box p).lower j ∧
      B.lower j + (pad : ℤ) ≤ ((X.collars q).box p).lower j ∧
      ((X.collars q).box p).upper j + (pad : ℤ) ≤ B.upper j :=
    ⟨X.port_width q p, X.port_wall q p⟩
  obtain ⟨D, U, S, hD, hHeights, hSlots, hWidths, hGuardS, hPhysical, hAvoid, hNormals, hStage, hTransverse, hNormal⟩ :=
    compile I B X.outer F hCount X.inner X.nested hEdis hEW hBaseSpan hZero A A.root machine (cell out) width hACount
      (hNestCell out).2 hCellRoom start height space hHeight hR hL X.collars hMargin X.outside
  exact ⟨machine, cell, D, U, S, hLength, hAway, (fun p => (hNestCell p).1), hWidthCell, hStrips,
    hCellApart, hD, hHeights, hSlots, hWidths, hGuardS, hPhysical, hAvoid, hNormals, hStage, hTransverse, hNormal⟩

end ContinuousRectangleTilings

