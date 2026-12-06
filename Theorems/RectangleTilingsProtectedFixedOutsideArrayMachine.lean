import Theorems.RectangleTilingsFixedOutsideArrayMachine
import Theorems.RectangleTilingsProtectedParallelArrayMovie

/-! Protected matrix ports with the actual outside endpoints fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure FixedOutsideSplitArrayMachine (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (scale : ℕ)
    (room : HalfOpenLatticeBox 3) (A B : ArrayBoundary P movie scale)
    (start : ℤ) (H mid : ℕ) where
  input : ArrayBoundary P movie scale
  output : ArrayBoundary P movie scale
  forward : Finset (Site 4)
  backward : Finset (Site 4)
  input_join : A.PhaseMatched M input
  output_join : output.PhaseMatched M B
  parts : ParallelArrayMovieParts M room.finsetCells input output forward backward start H mid
  forward_charge : regionChargeToArrayLaurent P M movie (finiteRegionCharge P forward) = 0
  backward_charge : regionChargeToArrayLaurent P M movie (finiteRegionCharge P backward) = 0

/-- All numeric compiler thresholds precede the physical endpoint
locations. The actual residue inventories and room slots then give a
positive machine with exact joins to both original outside arrays. -/
theorem exists_positive_protected_splitArrayMovie_with_fixed_outside {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room exportBound : ℕ,
    ∀ (n : ℕ) (t : Fin n → ArrayTrack P) (A B : ArrayBoundary P movie scale)
      (grid : HalfOpenLatticeBox 3) (width : ℕ) (start : ℤ) (mid : ℕ),
    (M : ℕ) ∣ mid → H ≤ mid → n ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap n ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap n : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M →
    ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M →
    (∀ j, (t j).source.height < (M : ℕ)) →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    (∀ r : Fin (M : ℕ),
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory ((Finset.univ : Finset (Fin n)).val.map t)) r) = 0 ∧
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie) r) = 0) →
    ∃ machine : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid,
      (∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ))
          (((M : ℕ) + 1) * exportBound) true machine.forward,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) ∧
      (∃ S : LiteralMoviePorts M movie (start + ((H + mid : ℕ) : ℤ)) (C + (M : ℕ))
          (((M : ℕ) + 1) * exportBound) false machine.backward,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) := by
  obtain ⟨D, hD, compile⟩ := exists_positive_protected_parallelArrayMoviePartsOnGrid_four hP movie
  refine ⟨D, hD, fun M hM hDM floor guard hGuard => ?_⟩
  obtain ⟨minimum, H, C, hMin, hHPos, hH, hC, hFloor, compile⟩ := compile M hM hDM floor guard hGuard
  refine ⟨minimum, H, C, hMin, hHPos, hH, hC, hFloor, fun scale hs ha maxCount => ?_⟩
  obtain ⟨gap, room, exportBound, compile⟩ := compile scale hs ha maxCount
  refine ⟨gap, room, exportBound, ?_⟩
  intro n t A B grid width start mid hMid hMidLarge hCount hWidth hWP hRoom hRW hPeriod hDimensions
    hPacking hDepth hInput hOutput hHeight hInputSlots hOutputSlots hInputSep hOutputSep hBalance
  have hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ grid.upper 0 - grid.lower 0 := by
    rw [hDimensions 0 (by decide)]
    omega
  have hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ grid.upper 1 - grid.lower 1 := by
    rw [hDimensions 1 (by decide)]
    omega
  obtain ⟨a, hFixed, hAtoms, hFits, hSep, hInputKeys, hOutputKeys⟩ :=
    exists_outsideArrayTrackPlacement_with_fixed_ends M hM n gap width ha grid t A B hInput hOutput
      hHeight hInputSlots hOutputSlots hInputSep hOutputSep hPacking hDepth hRows hCols
  obtain ⟨L, R, F, G, hL, hR, hLH, hRH, _, ⟨parts⟩, hF, hG, hFPorts, hGPorts⟩ :=
    compile Finset.univ t a grid width start mid hMid hMidLarge (by simpa only [Finset.card_univ, Fintype.card_fin] using hCount)
      hWidth hWP hRoom hRW hPeriod hDimensions (fun j _ => hAtoms j) (fun j _ => hFits j)
      (fun {_} _ {_} _ hn => hSep hn) hBalance
  obtain ⟨hLeft, hRight⟩ := outsideArrayMachine_phaseMatched_of_shift M n (H + mid) (dvd_add hH hMid) t a A B L R hInput hOutput hHeight
    hFixed hInputKeys hOutputKeys hL hR (fun j hj => hLH j (Finset.mem_univ _) hj)
      (fun j hj => hRH j (Finset.mem_univ _) hj)
  obtain ⟨SF, hFWidths, hFSep⟩ := hFPorts
  obtain ⟨SG, hGWidths, hGSep⟩ := hGPorts
  exact ⟨⟨L, R, F, G, hLeft, hRight, parts, hF, hG⟩,
    ⟨SF, hFWidths, hFSep⟩, ⟨SG, hGWidths, hGSep⟩⟩

/-- All numeric compiler thresholds precede the physical endpoint
locations. The actual residue inventories and room slots then give a
positive machine with exact joins to both original outside arrays. -/
theorem exists_positive_protected_parallelArrayMovie_with_fixed_outside {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ gap room exportBound : ℕ,
    ∀ (n : ℕ) (t : Fin n → ArrayTrack P) (A B : ArrayBoundary P movie scale)
      (grid : HalfOpenLatticeBox 3) (width : ℕ) (start : ℤ),
    n ≤ maxCount → 0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap n ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap n : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M →
    ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M →
    (∀ j, (t j).source.height < (M : ℕ)) →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    (∀ r : Fin (M : ℕ),
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.birthInventory ((Finset.univ : Finset (Fin n)).val.map t)) r) = 0 ∧
      inventoryCharge M movie (phaseHeightRow M (ArrayTrack.deathInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie) r) = 0) →
    ∃ machine : FixedOutsideArrayMachine P M movie scale grid A B start H (C + (M : ℕ)) exportBound,
      (∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ))
          (((M : ℕ) + 1) * exportBound) true machine.forward,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) ∧
      (∃ S : LiteralMoviePorts M movie (start + ((H + H : ℕ) : ℤ)) (C + (M : ℕ))
          (((M : ℕ) + 1) * exportBound) false machine.backward,
        (∀ j k, k ≠ S.normal j → (C : ℤ) ≤ (S.box j).upper k - (S.box j).lower k ∧
          (S.box j).upper k - (S.box j).lower k < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun j k => (projectedLatticeBox (S.box j) movie).SeparatedBy
          (projectedLatticeBox (S.box k) movie) guard)) := by
  obtain ⟨D, hD, build⟩ := exists_positive_protected_splitArrayMovie_with_fixed_outside hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor guard hGuard
  obtain ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, build⟩ := build M hM hDM floor guard hGuard
  refine ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, ?_⟩
  intro scale hs ha count
  obtain ⟨gap, room, bound, build⟩ := build scale hs ha count
  refine ⟨gap, room, bound, ?_⟩
  intro n t A B grid width start hCount hWidth hWP hRoom hRW hPeriod hDimensions
    hPacking hDepth hInput hOutput hHeight hInputSlots hOutputSlots hInputSep hOutputSep hBalance
  obtain ⟨X, hFPorts, hGPorts⟩ := build n t A B grid width start H hH le_rfl hCount hWidth hWP
    hRoom hRW hPeriod hDimensions hPacking hDepth hInput hOutput hHeight hInputSlots hOutputSlots
    hInputSep hOutputSep hBalance
  obtain ⟨F, hf, hfs⟩ := hFPorts
  obtain ⟨G, hg, hgs⟩ := hGPorts
  exact ⟨⟨X.input, X.output, X.forward, X.backward, X.input_join, X.output_join,
    X.parts.positive (fun T hT => hM T hT movie) hH hH, X.forward_charge, X.backward_charge, ⟨F⟩, ⟨G⟩⟩,
    ⟨F, hf, hfs⟩, ⟨G, hg, hgs⟩⟩

end ContinuousRectangleTilings.ProjectedArray
