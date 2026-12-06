import Theorems.RectangleTilingsChartJointCapOpenPorts
import Theorems.RectangleTilingsFinalCapChartOutlets

/-! The mixed positive chart cap ends on the exact machine endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_inwardChartCapStage_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor pad : ℕ) (hPad : 0 < pad) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C minScale capHeight : ℕ, ∃ radius : ℤ, 0 < C ∧ floor ≤ C ∧ 0 < minScale ∧ 0 < radius ∧
    ∀ scale ≥ minScale, Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound chartCount arrayGap : ℕ, ∃ room fat clearance arrayBound portBound : ℕ,
      0 < fat ∧ arrayGap ≤ clearance ∧
      ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3),
      I.card ≤ countBound → (∀ p ∈ I, (F p).IsNestedIn (E p)) → (∀ p ∈ I, (E p).IsNestedIn B) →
      ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
      (∀ p ∈ I, ∀ j, (pad : ℤ) ≤ (E p).upper j - (E p).lower j) →
      (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ B.upper j - B.lower j) →
      let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
      let physical := I.biUnion fun p => (F p).finsetCells
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
      ∀ (A : ExteriorFatChart fat core) (mark : Fin A.count) (machine cell : HalfOpenLatticeBox 3)
        (gridWidth : ℕ),
      A.count ≤ chartCount → cell.IsNestedIn (A.cell mark) →
      (∀ j, (room : ℤ) ≤ cell.upper j - cell.lower j) →
      ∀ (start : ℤ) (height : ℕ) (space : ℤ), capHeight ≤ height →
      cell.IsNestedIn (arrayGridStrip machine 0 gridWidth (height % (M : ℕ) + 1)) →
      cell.IsNestedIn (arrayGridStrip machine 1 gridWidth 0) →
      (collars : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)) →
      (∀ (q : ↥I) (p : Fin (collars q).count), let j := (collars q).normal p
        (pad : ℤ) ≤ ((collars q).box p).upper j - ((collars q).box p).lower j ∧
        B.lower j + (pad : ℤ) ≤ ((collars q).box p).lower j ∧
        ((collars q).box p).upper j + (pad : ℤ) ≤ B.upper j) →
      (∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy (E p) 0 → Q.SeparatedBy (F p) space) →
      ∃ A : ArrayBoundary P movie scale, ∃ channels : Finset (Site 4),
      ∃ ports : LiteralMoviePorts M movie start (C + (M : ℕ)) portBound false channels,
        A.carriers.card ≤ arrayBound ∧ (∀ p ∈ A.carriers, A.height p = height) ∧
        A.OutputRoomSlots M machine gridWidth arrayGap ∧
        (∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j) ∧
        Pairwise (fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard) ∧
        (∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (F q) space) ∧
        (∀ p (q : ↥I), (collars q).count = 0 → (ports.footprint p).SeparatedBy (E q.val) 0) ∧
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
  obtain ⟨C, minScale, capHeight, radius, hC, hFloor, hScalePos, hRadius, compile⟩ :=
    hP.exists_jointChartCapOpenPorts_four M hM movie floor pad hPad guard hGuard
  refine ⟨C, minScale, capHeight, radius, hC, hFloor, hScalePos, hRadius, ?_⟩
  intro scale hScale hPhase countBound chartCount arrayGap
  obtain ⟨room, fat, clearance, arrayBound, portBound, hFat, hGap, compile⟩ :=
    compile scale hScale hPhase countBound chartCount arrayGap
  refine ⟨room, fat, clearance, arrayBound, portBound, hFat, hGap, ?_⟩
  intro ι I B E F hCount hF hE hApart hEW hBaseSpan core physical hZero X mark machine cell gridWidth hChart hCell hRoom
    start height space hHeight hRow hCol collars hCollarMargin hOuter
  obtain ⟨k, hk, a, U, S, hType, hArrayRoom, hArrayApart, hArrayCore, hWidth, hGuarded, hPhys, hAvoid, hMargin,
    hDis, hSub, hTile, hTransverse, hNormal⟩ :=
    compile I B E F hCount hF hE hApart hEW hBaseSpan hZero X mark cell hChart hCell hRoom start height space
      hHeight collars hCollarMargin hOuter
  have hPSub : physical ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr fun p hp => (hF p hp).finsetCells_subset.trans (hE p hp).finsetCells_subset
  have hGap' : (arrayGap : ℤ) ≤ clearance := Int.ofNat_le.mpr hGap
  have hARoom (p : Fin k) (j : Fin 3) :
      cell.lower j + (arrayGap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (arrayGap : ℤ) ≤ cell.upper j := by
    obtain ⟨hl, hu⟩ := hArrayRoom p j
    change cell.lower j + (clearance : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j at hl
    change (arrayFootprint movie (a p) scale).upper j + (clearance : ℤ) ≤ cell.upper j at hu
    exact ⟨by omega, by omega⟩
  obtain ⟨A, V, ports, hCard, hHt, hSlots, hWidths, hSep, ⟨e, hRead⟩, hStage⟩ :=
    exists_finalCapOf_chartOutlets a (hScalePos.trans_le hScale) B.finsetCells physical machine cell gridWidth
      arrayGap height start U S hPSub hType hRow hCol hARoom
      (fun _ _ h => (hArrayApart h).lower_gap hGap') hWidth guard hGuarded
      (hArrayCore.trans Finset.sdiff_subset) hDis hSub hTile
  refine ⟨A, V, ports, hCard.le.trans hk, hHt, hSlots, hWidths, hSep, ?_, ?_, ?_, hStage, ?_, ?_⟩
  · intro p q hq
    rw [(hRead p).1]
    exact hPhys (e p) q hq
  · intro p q hq
    rw [(hRead p).1]
    exact hAvoid (e p) q hq
  · intro p j hj
    rw [(hRead p).1]
    exact hMargin (e p) j (hj.trans (hRead p).2.1)
  · intro p j hj
    rw [(hRead p).1]
    exact hTransverse (e p) j (fun he => hj (he.trans (hRead p).2.1.symm))
  · intro p j hj
    rw [(hRead p).1]
    exact hNormal (e p) j (hj.trans (hRead p).2.1)

end ContinuousRectangleTilings

