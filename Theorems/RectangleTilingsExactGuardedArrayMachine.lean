import Theorems.RectangleTilingsExactProtectedArrayMachine
import Theorems.RectangleTilingsGuardedParallelArrayMovie

/-! Match both guarded literal machine faces to the actual outside arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

def GuardedArrayMachineFace {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    (U : ArrayBoundary P movie scale) (ports : Finset (Site 4)) (face : ℤ)
    (forward : Bool) (C bound space : ℕ) (guard : ℤ) : Prop :=
  ∃ S : LiteralMoviePorts M movie face (C + (M : ℕ)) (((M : ℕ) + 1) * bound) forward ports,
    (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
      (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
    Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
    (∀ p q, q ∈ U.carriers → (S.footprint p).SeparatedBy (arrayFootprint movie (U.atom q) scale) (space : ℤ))

def GuardedExactArrayMachineData {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {grid : HalfOpenLatticeBox 3} {A B : ArrayBoundary P movie scale} {start : ℤ} {H mid : ℕ}
    (X : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid)
    (C bound space countBound : ℕ) (guard : ℤ) : Prop :=
  let U := X.parts.middleInput
  U.carriers.card ≤ countBound ∧
    (∀ p ∈ U.carriers, U.height p < (M : ℕ) ∧
      ∀ j, grid.lower j + (space : ℤ) ≤ (arrayFootprint movie (U.atom p) scale).lower j ∧
        (arrayFootprint movie (U.atom p) scale).upper j + (space : ℤ) ≤ grid.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (arrayFootprint movie (U.atom p) scale).SeparatedBy
        (arrayFootprint movie (U.atom q) scale) (space : ℤ)) ∧
    GuardedArrayMachineFace (M := M) U X.forward (start + (H : ℤ)) true C bound space guard ∧
    GuardedArrayMachineFace (M := M) U X.backward (start + ((H + mid : ℕ) : ℤ)) false C bound space guard

theorem exists_positive_guarded_splitArrayMovie_with_fixed_outside_countFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount : ℕ, ∃ exportBound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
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
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_guardedParallelArrayMoviePartsOnGrid_countFirst_four hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, compile⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMin, hHPos, hH, compile⟩ := compile guard hGuard
  refine ⟨minimum, H, hMin, hHPos, hH, fun scale hs ha maxCount => ?_⟩
  obtain ⟨exportBound, compile⟩ := compile scale hs ha maxCount
  refine ⟨exportBound, ?_⟩
  intro space
  obtain ⟨gap, room, compile⟩ := compile space
  refine ⟨gap, room, ?_⟩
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
  obtain ⟨L, R, F, G, hL, hR, hLH, hRH, _, parts, hSize, hMargins, hApart, hF, hG, hFPorts, hGPorts⟩ :=
    compile Finset.univ t a grid width start mid hMid hMidLarge (by simpa only [Finset.card_univ, Fintype.card_fin] using hCount)
      hWidth hWP hRoom hRW hPeriod hDimensions (fun j _ => hAtoms j) (fun j _ => hFits j)
      (fun {_} _ {_} _ hn => hSep hn) hBalance
  obtain ⟨hLeft, hRight⟩ := outsideArrayMachine_phaseMatched_of_shift M n (H + mid) (dvd_add hH hMid) t a A B L R hInput hOutput hHeight
    hFixed hInputKeys hOutputKeys hL hR (fun j hj => hLH j (Finset.mem_univ _) hj)
      (fun j hj => hRH j (Finset.mem_univ _) hj)
  exact ⟨⟨L, R, F, G, hLeft, hRight, parts, hF, hG⟩, hSize, hMargins, hApart, hFPorts, hGPorts⟩

theorem exists_positive_guarded_splitArrayMovie_with_fixed_outside_widthFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount space : ℕ, ∃ gap room exportBound : ℕ,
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
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_positive_guarded_splitArrayMovie_with_fixed_outside_countFirst hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨minimum, H, hMin, hHPos, hH, build⟩ := build guard hGuard
  refine ⟨minimum, H, hMin, hHPos, hH, fun scale hs ha N space => ?_⟩
  obtain ⟨exportBound, build⟩ := build scale hs ha N
  obtain ⟨gap, room, build⟩ := build space
  exact ⟨gap, room, exportBound, build⟩

theorem exists_positive_guarded_splitArrayMovie_with_fixed_outside {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ (floor : ℕ) (guard : ℤ), 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ maxCount space : ℕ, ∃ gap room exportBound : ℕ,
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
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_positive_guarded_splitArrayMovie_with_fixed_outside_widthFirst hP movie
  refine ⟨D, hD, fun M hM hDM floor guard hGuard => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  obtain ⟨minimum, H, hMin, hHPos, hH, build⟩ := build guard hGuard
  exact ⟨minimum, H, C, hMin, hHPos, hH, hC, hFloor, build⟩

theorem exists_guarded_splitMachine_of_exact_outside_charge_countFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount exportBound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ (A B : ArrayBoundary P movie scale) (grid : HalfOpenLatticeBox 3)
      (width : ℕ) (start left right : ℤ) (mid : ℕ),
    (M : ℕ) ∣ mid → H ≤ mid → A.carriers.card ≤ N → B.carriers.card ≤ N → right ≡ left [ZMOD (M : ℤ)] →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right)) →
    0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap maxCount ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap maxCount : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    ∃ machine : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid,
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_positive_guarded_splitArrayMovie_with_fixed_outside_countFirst hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor
  obtain ⟨C, hC, hFloor, compile⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨minimum, H, hMin, hHP, hH, compile⟩ := compile guard hGuard
  refine ⟨minimum, H, hMin, hHP, hH, ?_⟩
  intro scale hs hScale N
  obtain ⟨maxCount, select⟩ := ArrayBoundary.exists_bounded_indexed_tracks_of_exact_below_charge M movie hM N
  obtain ⟨exportBound, compile⟩ := compile scale hs hScale maxCount
  refine ⟨maxCount, exportBound, ?_⟩
  intro space
  obtain ⟨gap, room, compile⟩ := compile space
  refine ⟨gap, room, ?_⟩
  intro A B grid width start left right mid hMid hMidLarge hA hB hStart hBalance hW hWP hRoom hRW hPeriod hDim
    hPack hDepth hInput hOutput hInputSep hOutputSep
  obtain ⟨n, track, hn, hIn, hOut, hHeight, hCharge⟩ :=
    select A B hScale hA hB left right hStart hBalance
  have hMono := footprintPackingWidth_mono (M : ℕ) scale gap hn
  exact compile n track A B grid width start mid hMid hMidLarge hn hW hWP hRoom hRW hPeriod hDim (hMono.trans hPack)
    ((Int.ofNat_le.mpr hMono).trans hDepth) hIn hOut hHeight hInput hOutput hInputSep hOutputSep hCharge

theorem exists_guarded_splitMachine_of_exact_outside_charge_widthFirst {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum H : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N space : ℕ, ∃ maxCount gap room exportBound : ℕ,
    ∀ (A B : ArrayBoundary P movie scale) (grid : HalfOpenLatticeBox 3)
      (width : ℕ) (start left right : ℤ) (mid : ℕ),
    (M : ℕ) ∣ mid → H ≤ mid → A.carriers.card ≤ N → B.carriers.card ≤ N → right ≡ left [ZMOD (M : ℤ)] →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right)) →
    0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap maxCount ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap maxCount : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    ∃ machine : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid,
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_guarded_splitMachine_of_exact_outside_charge_countFirst hP movie
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨minimum, H, hMin, hHPos, hH, build⟩ := build guard hGuard
  refine ⟨minimum, H, hMin, hHPos, hH, fun scale hs ha N space => ?_⟩
  obtain ⟨maxCount, exportBound, build⟩ := build scale hs ha N
  obtain ⟨gap, room, build⟩ := build space
  exact ⟨maxCount, gap, room, exportBound, build⟩

theorem exists_guarded_splitMachine_of_exact_outside_charge {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∀ guard : ℤ, 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N space : ℕ, ∃ maxCount gap room exportBound : ℕ,
    ∀ (A B : ArrayBoundary P movie scale) (grid : HalfOpenLatticeBox 3)
      (width : ℕ) (start left right : ℤ) (mid : ℕ),
    (M : ℕ) ∣ mid → H ≤ mid → A.carriers.card ≤ N → B.carriers.card ≤ N → right ≡ left [ZMOD (M : ℤ)] →
    regionChargeToArrayLaurent P M movie (finiteRegionCharge P (A.below left)) =
      regionChargeToArrayLaurent P M movie (finiteRegionCharge P (B.below right)) →
    0 < width → (M : ℤ) ∣ (width : ℤ) →
    (∀ j, (room : ℤ) ≤ grid.upper j - grid.lower j) → room ≤ width →
    (∀ j, (M : ℤ) ∣ grid.upper j - grid.lower j) →
    (∀ j : Fin 3, j ≠ 2 → grid.upper j = grid.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)) →
    footprintPackingWidth (M : ℕ) scale gap maxCount ≤ width →
    (footprintPackingWidth (M : ℕ) scale gap maxCount : ℤ) ≤ grid.upper 2 - grid.lower 2 →
    A.InputRoomSlots M grid width gap → B.OutputRoomSlots M grid width gap →
    ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
    ((B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ)) →
    ∃ machine : FixedOutsideSplitArrayMachine P M movie scale grid A B start H mid,
      GuardedExactArrayMachineData machine C exportBound space maxCount guard := by
  obtain ⟨D, hD, compile⟩ := exists_guarded_splitMachine_of_exact_outside_charge_widthFirst hP movie
  refine ⟨D, hD, fun M hM hDM floor guard hGuard => ?_⟩
  obtain ⟨C, hC, hFloor, build⟩ := compile M hM hDM floor
  obtain ⟨minimum, H, hMin, hHP, hH, build⟩ := build guard hGuard
  exact ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, build⟩

end ContinuousRectangleTilings.ProjectedArray
