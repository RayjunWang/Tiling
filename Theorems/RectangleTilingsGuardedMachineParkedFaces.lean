import Theorems.RectangleTilingsBilateralMachineUnaryParking
import Theorems.RectangleTilingsMachineEmitterUnaryGeometry
import Theorems.RectangleTilingsExactGuardedArrayMachine

/-! Park the original guarded machine outlets with a single joint choice. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray
open scoped Classical

structure GuardedParkingFace {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {cells : Finset (Site 4)}
    (S : LiteralMoviePorts M movie face upper countBound forward cells)
    (U : ArrayBoundary P movie scale) (minimum space : ℕ) (guard : ℤ) : Prop where
  widths : ∀ p j, j ≠ S.normal p → (minimum : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
    (S.box p).upper j - (S.box p).lower j < (minimum : ℤ) + (M : ℤ)
  pair : Pairwise fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard
  tracks : ∀ p q, q ∈ U.carriers →
    (S.footprint p).SeparatedBy (arrayFootprint movie (U.atom q) scale) (space : ℤ)

theorem exists_uniform_guardedMachineParkedFaces_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ C exportBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (Q : MachineRecodingTiming M start H middle collar center)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace countBound : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := C + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ C → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3,
      ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X C exportBound trackSpace countBound guard →
    ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ T : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
      Nonempty (BilateralMachineUnaryParking (P := P) Q S T base J obstacle gap margin minWidth slotNeed) ∧
      GuardedParkingFace S X.parts.middleInput C trackSpace guard ∧
      GuardedParkingFace T X.parts.middleInput C trackSpace guard := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_bilateralMachineUnaryParking_earlyTransverse_four hP M movie hM
  refine ⟨transverse, hTransverse, ?_⟩
  intro minWidth slotNeed
  obtain ⟨slot, hSlot, hNeed, hPeriod, build⟩ := build minWidth slotNeed
  refine ⟨slot, hSlot, hNeed, hPeriod, ?_⟩
  intro C exportBound obstacleCount sourceBound obstacleBound gap margin
  let portCount := ((M : ℕ) + 1) * exportBound
  obtain ⟨room, hRoom, build⟩ := build portCount portCount obstacleCount sourceBound obstacleBound gap margin
  refine ⟨room, hRoom, ?_⟩
  intro κ ν ambient events I old side width depth insideMargin outsideMargin gridGap scale H middle collar center
    start L R G X Q J obstacle trackSpace countBound guard base upper ports
    hSource hUpper hMargin hTime hTimePer hWide hCount hObs hData
  obtain ⟨S, hSW, hPS, hTS⟩ := hData.2.2.2.1
  obtain ⟨T, hTW, hPT, hTT⟩ := hData.2.2.2.2
  obtain ⟨hSL, hTL, _, _, _, _⟩ := X.literal_source_endpoints_in_sharedRoom G S T
  have hSW' (p : Fin S.count) (j : Fin 4) (hj : j ≠ S.normal p) :
      (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j := (hSW p j hj).1
  have hTW' (p : Fin T.count) (j : Fin 4) (hj : j ≠ T.normal p) :
      (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j := (hTW p j hj).1
  have hSL' (p : Fin S.count) : (S.orientedParkingClip p).footprint.IsNestedIn base :=
    (S.stationaryUnaryRod_of_interior base 1 C sourceBound outsideMargin (by decide)
      (hTransverse.trans_le hSource) M.pos hUpper hMargin hSW' hSL p).nested
  have hTL' (p : Fin T.count) : (T.orientedParkingClip p).footprint.IsNestedIn base :=
    (T.stationaryUnaryRod_of_interior base 1 C sourceBound outsideMargin (by decide)
      (hTransverse.trans_le hSource) M.pos hUpper hMargin hTW' hTL p).nested
  have plan := build Q S T base J obstacle hUpper hUpper hTime hTime hTimePer hWide hCount hSL' hTL'
    (fun p j hj => (Int.ofNat_le.mpr hSource).trans (S.orientedParkingClip_short_lower C hSW' p j hj))
    (fun p j hj => (Int.ofNat_le.mpr hSource).trans (T.orientedParkingClip_short_lower C hTW' p j hj)) hObs
  exact ⟨S, T, plan, ⟨hSW, hPS, hTS⟩, ⟨hTW, hPT, hTT⟩⟩

theorem exists_uniform_guardedMachineParkedFaces_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ C exportBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (Q : MachineRecodingTiming M start H middle collar center)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace countBound : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := C + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ C → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3,
      ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X C exportBound trackSpace countBound guard →
    ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ T : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
      Nonempty (BilateralMachineUnaryParking (P := P) Q S T base J obstacle gap margin minWidth slotNeed) ∧
      GuardedParkingFace S X.parts.middleInput C trackSpace guard ∧
      GuardedParkingFace T X.parts.middleInput C trackSpace guard := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_guardedMachineParkedFaces_earlyTransverse_four hP M movie hM
  obtain ⟨slot, hSlot, hNeed, hPeriod, build⟩ := build minWidth slotNeed
  exact ⟨transverse, slot, hTransverse, hSlot, hNeed, hPeriod, build⟩

end ContinuousRectangleTilings.ProjectedArray
