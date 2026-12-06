import Theorems.RectangleTilingsExactOutsideArrayTracks
import Theorems.RectangleTilingsProtectedFixedOutsideArrayMachine

/-! The central machine takes only the exact outside arrays, their
comparison of physical charges, and their prescribed grid. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000

namespace ContinuousRectangleTilings.ProjectedArray

theorem exists_protected_splitMachine_of_exact_outside_charge {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∀ guard : ℤ, 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount gap room exportBound : ℕ,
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
  obtain ⟨D, hD, compile⟩ := exists_positive_protected_splitArrayMovie_with_fixed_outside hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor guard hGuard
  obtain ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, compile⟩ := compile M hM hDM floor guard hGuard
  refine ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, ?_⟩
  intro scale hs hScale N
  obtain ⟨maxCount, select⟩ := ArrayBoundary.exists_bounded_indexed_tracks_of_exact_below_charge M movie hM N
  obtain ⟨gap, room, exportBound, compile⟩ := compile scale hs hScale maxCount
  refine ⟨maxCount, gap, room, exportBound, ?_⟩
  intro A B grid width start left right mid hMid hMidLarge hA hB hStart hBalance hW hWP hRoom hRW hPeriod hDim
    hPack hDepth hInput hOutput hInputSep hOutputSep
  obtain ⟨n, track, hn, hIn, hOut, hHeight, hCharge⟩ :=
    select A B hScale hA hB left right hStart hBalance
  have hMono := footprintPackingWidth_mono (M : ℕ) scale gap hn
  exact compile n track A B grid width start mid hMid hMidLarge hn hW hWP hRoom hRW hPeriod hDim (hMono.trans hPack)
    ((Int.ofNat_le.mpr hMono).trans hDepth) hIn hOut hHeight hInput hOutput hInputSep hOutputSep hCharge

theorem exists_protected_machine_of_exact_outside_charge {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ floor : ℕ, ∀ guard : ℤ, 0 ≤ guard →
    ∃ minimum H C : ℕ, 0 < minimum ∧ 0 < H ∧ (M : ℕ) ∣ H ∧ 0 < C ∧ floor ≤ C ∧
    ∀ scale : ℕ, minimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ N : ℕ, ∃ maxCount gap room exportBound : ℕ,
    ∀ (A B : ArrayBoundary P movie scale) (grid : HalfOpenLatticeBox 3)
      (width : ℕ) (start left right : ℤ),
    A.carriers.card ≤ N → B.carriers.card ≤ N → right ≡ left [ZMOD (M : ℤ)] →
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
  obtain ⟨D, hD, build⟩ := exists_protected_splitMachine_of_exact_outside_charge hP movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM floor guard hGuard
  obtain ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, build⟩ := build M hM hDM floor guard hGuard
  refine ⟨minimum, H, C, hMin, hHP, hH, hC, hFloor, ?_⟩
  intro scale hs ha count
  obtain ⟨maxCount, gap, room, bound, build⟩ := build scale hs ha count
  refine ⟨maxCount, gap, room, bound, ?_⟩
  intro A B grid width start left right hA hB hPhase hCharge hw hwp hRoom hrw hPeriod hDims hPack hDepth
    hInput hOutput hInputSep hOutputSep
  obtain ⟨X, hFP, hGP⟩ := build A B grid width start left right H hH le_rfl hA hB hPhase hCharge hw hwp
    hRoom hrw hPeriod hDims hPack hDepth hInput hOutput hInputSep hOutputSep
  obtain ⟨F, hf, hfs⟩ := hFP
  obtain ⟨G, hg, hgs⟩ := hGP
  exact ⟨⟨X.input, X.output, X.forward, X.backward, X.input_join, X.output_join,
    X.parts.positive (fun T hT => hM T hT movie) hH hH, X.forward_charge, X.backward_charge, ⟨F⟩, ⟨G⟩⟩,
    ⟨F, hf, hfs⟩, ⟨G, hg, hgs⟩⟩

end ContinuousRectangleTilings.ProjectedArray
