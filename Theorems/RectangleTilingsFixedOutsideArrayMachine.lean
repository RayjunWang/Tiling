import Theorems.RectangleTilingsOutsideArrayMachineJoins
import Theorems.RectangleTilingsPositiveParallelArrayMovie

/-! Positive periodic machine with the literal actual outside endpoints fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure FixedOutsideArrayMachine (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (scale : ℕ)
    (room : HalfOpenLatticeBox 3) (A B : ArrayBoundary P movie scale)
    (start : ℤ) (H upper exportBound : ℕ) where
  input : ArrayBoundary P movie scale
  output : ArrayBoundary P movie scale
  forward : Finset (Site 4)
  backward : Finset (Site 4)
  input_join : ArrayBoundary.PhaseMatched (M : ℕ) A input
  output_join : ArrayBoundary.PhaseMatched (M : ℕ) output B
  positive : PositiveArrayStage room.finsetCells input output (forward ∪ backward) start (H + H + H)
  forward_charge : regionChargeToArrayLaurent P M movie (finiteRegionCharge P forward) = 0
  backward_charge : regionChargeToArrayLaurent P M movie (finiteRegionCharge P backward) = 0
  forward_ports : Nonempty (LiteralMoviePorts M movie (start + (H : ℤ)) upper
    (((M : ℕ) + 1) * exportBound) true forward)
  backward_ports : Nonempty (LiteralMoviePorts M movie (start + ((H + H : ℕ) : ℤ)) upper
    (((M : ℕ) + 1) * exportBound) false backward)

/-- All numeric compiler thresholds precede the physical endpoint
locations. The actual residue inventories and room slots then give a
positive machine with exact joins to both original outside arrays. -/
theorem exists_positive_parallelArrayMovie_with_fixed_outside {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum H upper : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < upper ∧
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
    Nonempty (FixedOutsideArrayMachine P M movie scale grid A B start H upper exportBound) := by
  obtain ⟨D, hD, compile⟩ := exists_positive_parallelArrayMovieOnGrid_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, H, upper, hMin, hHPos, hH, hUpper, compile⟩ := compile M hM hDM
  refine ⟨minimum, H, upper, hMin, hHPos, hH, hUpper, fun scale hs ha maxCount => ?_⟩
  obtain ⟨gap, room, exportBound, compile⟩ := compile scale hs ha maxCount
  refine ⟨gap, room, exportBound, ?_⟩
  intro n t A B grid width start hCount hWidth hWP hRoom hRW hPeriod hDimensions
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
  obtain ⟨L, R, F, G, hL, hR, hLH, hRH, hPositive, hF, hG, hFPorts, hGPorts⟩ :=
    compile Finset.univ t a grid width start (by simpa only [Finset.card_univ, Fintype.card_fin] using hCount)
      hWidth hWP hRoom hRW hPeriod hDimensions (fun j _ => hAtoms j) (fun j _ => hFits j)
      (fun {_} _ {_} _ hn => hSep hn) hBalance
  obtain ⟨hLeft, hRight⟩ := outsideArrayMachine_phaseMatched M n H hH t a A B L R hInput hOutput hHeight
    hFixed hInputKeys hOutputKeys hL hR (fun j hj => hLH j (Finset.mem_univ _) hj)
      (fun j hj => hRH j (Finset.mem_univ _) hj)
  exact ⟨⟨L, R, F, G, hLeft, hRight, hPositive, hF, hG, hFPorts, hGPorts⟩⟩

end ContinuousRectangleTilings.ProjectedArray
