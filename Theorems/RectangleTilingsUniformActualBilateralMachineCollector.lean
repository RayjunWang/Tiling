import Theorems.RectangleTilingsMachineCollarArrivalReadback

/-! Choose all of the actual machine's emitting faces, the bilateral
parking, and their literal collector arrivals in a single uniform step. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem exists_uniform_actualBilateralMachineCollector_earlyTransverse_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧ ∀ minWidth slotNeed : ℕ,
    ∃ slot : ℕ, 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ aperture exportBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (T : MachineRecodingTiming M start H middle collar center)
      (C : LiteralMovieChronology T.left.upper T.right.lower M)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace trackCount : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := aperture + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ aperture → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X aperture exportBound trackSpace trackCount guard →
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    ∃ SL : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ SR : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
    ∃ plan : BilateralMachineUnaryParking (P := P) T SL SR base J obstacle gap margin minWidth slotNeed,
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) SL C plan.left.parked,
    ∃ D : MachineCollectorFace (P := P) (minWidth := minWidth) SR C plan.right.parked,
      GuardedParkingFace SL X.parts.middleInput aperture trackSpace guard ∧
      GuardedParkingFace SR X.parts.middleInput aperture trackSpace guard ∧
      (∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie) ∧
      (∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper) ∧
      (0 < SL.count → ∃ short : SL.OrientedUnaryParkingPlan (P := P) base J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        short.parking = plan.left ∧
        (∀ p : Fin SL.count, F.original p = short.steps.X ⟨p, Finset.mem_univ _⟩) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (short.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < SR.count → ∃ short : SR.OrientedUnaryParkingPlan (P := P) base J obstacle (T.right.movieOriented false)
        (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        short.parking = plan.right ∧
        (∀ p : Fin SR.count, D.original p = (short.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (short.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie)) := by
  obtain ⟨transverse, hTransverse, park⟩ := exists_uniform_guardedMachineParkedFaces_earlyTransverse_four hP M movie hM
  obtain ⟨transverse', _, connect⟩ := BilateralMachineUnaryParking.exists_uniform_collectorBridges hP hM
  refine ⟨max transverse transverse', hTransverse.trans_le (le_max_left _ _), ?_⟩
  intro minWidth slotNeed
  obtain ⟨slot, hSlot, hNeed, hSlotPer, park⟩ := park minWidth slotNeed
  refine ⟨slot, hSlot, hNeed, hSlotPer, ?_⟩
  intro aperture exportBound obstacleCount sourceBound obstacleBound gap margin
  obtain ⟨roomWidth, hRoomWidth, park⟩ := park aperture exportBound obstacleCount sourceBound obstacleBound gap margin
  refine ⟨roomWidth, hRoomWidth, ?_⟩
  intro κ ν ambient events I old side width depth insideMargin outsideMargin gridGap scale H middle collar center
    start L R G X T C J obstacle trackSpace trackCount guard base upper portCount
    hTrans hUpper hOutside hSlots hCollar hRoom hCountObs hObstacle hMachine hCount hClock
  obtain ⟨SL, SR, ⟨plan⟩, hSL, hSR⟩ := park G X T J obstacle trackSpace trackCount guard
    ((le_max_left _ _).trans hTrans) hUpper hOutside hSlots hCollar hRoom hCountObs hObstacle hMachine
  obtain ⟨F, D, hLeft, hRight⟩ := connect plan C hCount hClock
    (fun p j hj => (Int.ofNat_le.mpr ((le_max_right _ _).trans hTrans)).trans
      (SL.orientedParkingClip_short_lower aperture (fun p j hj => (hSL.widths p j hj).1) p j hj))
    (fun p j hj => (Int.ofNat_le.mpr ((le_max_right _ _).trans hTrans)).trans
      (SR.orientedParkingClip_short_lower aperture (fun p j hj => (hSR.widths p j hj).1) p j hj))
  refine ⟨SL, SR, plan, F, D, hSL, hSR, ?_, ?_, hLeft, hRight⟩
  · intro p u hu
    obtain ⟨short, _, _, hRead⟩ := hLeft (Nat.zero_lt_of_lt p.isLt)
    have h := F.forward_bridges_after_face T.left short T.left_lower hRead u
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
    exact T.left_lower.symm ▸ h
  · intro p u hu
    obtain ⟨short, _, _, hRead⟩ := hRight (Nat.zero_lt_of_lt p.isLt)
    have h := D.backward_bridges_before_face T.right short T.right_upper hRead u
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩)
    exact T.right_upper.symm ▸ h

theorem exists_uniform_actualBilateralMachineCollector_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (movie : Fin 4)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) (minWidth slotNeed : ℕ) :
    ∃ transverse slot : ℕ, 0 < transverse ∧ 0 < slot ∧ slotNeed ≤ slot ∧ (M : ℕ) ∣ slot ∧
    ∀ aperture exportBound obstacleCount sourceBound obstacleBound gap margin : ℕ,
    ∃ roomWidth : ℕ, 0 < roomWidth ∧
    ∀ {κ ν : Type} {ambient : HalfOpenLatticeBox 4}
      {events : ℕ} {I : Finset κ} {old : κ → HalfOpenLatticeBox 3}
      {side width depth insideMargin outsideMargin gridGap scale H middle collar center : ℕ}
      {start : ℤ} {L R : ArrayBoundary P movie scale}
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox ambient movie) I old side width depth
        insideMargin outsideMargin gridGap)
      (X : FixedOutsideSplitArrayMachine P M movie scale G.machine L R start H middle)
      (T : MachineRecodingTiming M start H middle collar center)
      (C : LiteralMovieChronology T.left.upper T.right.lower M)
      (J : Finset ν) (obstacle : ν → HalfOpenLatticeBox 3) (trackSpace trackCount : ℕ) (guard : ℤ),
    let base := projectedLatticeBox ambient movie
    let upper := aperture + (M : ℕ)
    let portCount := ((M : ℕ) + 1) * exportBound
    transverse ≤ aperture → upper ≤ sourceBound → 0 < outsideMargin →
    portCount * slot ≤ collar → (M : ℕ) ∣ collar →
    (∀ j, (roomWidth : ℤ) ≤ base.upper j - base.lower j) → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n, (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleBound : ℤ)) →
    GuardedExactArrayMachineData X aperture exportBound trackSpace trackCount guard →
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    ∃ SL : LiteralMoviePorts M movie (start + (H : ℤ)) upper portCount true X.forward,
    ∃ SR : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) upper portCount false X.backward,
    ∃ plan : BilateralMachineUnaryParking (P := P) T SL SR base J obstacle gap margin minWidth slotNeed,
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) SL C plan.left.parked,
    ∃ D : MachineCollectorFace (P := P) (minWidth := minWidth) SR C plan.right.parked,
      GuardedParkingFace SL X.parts.middleInput aperture trackSpace guard ∧
      GuardedParkingFace SR X.parts.middleInput aperture trackSpace guard ∧
      (∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie) ∧
      (∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper) ∧
      (0 < SL.count → ∃ short : SL.OrientedUnaryParkingPlan (P := P) base J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        short.parking = plan.left ∧
        (∀ p : Fin SL.count, F.original p = short.steps.X ⟨p, Finset.mem_univ _⟩) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (short.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < SR.count → ∃ short : SR.OrientedUnaryParkingPlan (P := P) base J obstacle (T.right.movieOriented false)
        (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        short.parking = plan.right ∧
        (∀ p : Fin SR.count, D.original p = (short.steps.X ⟨p, Finset.mem_univ _⟩).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (D.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (short.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie)) := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_actualBilateralMachineCollector_earlyTransverse_four hP M movie hM
  obtain ⟨slot, hSlot, hNeed, hPeriod, build⟩ := build minWidth slotNeed
  exact ⟨transverse, slot, hTransverse, hSlot, hNeed, hPeriod, build⟩

end ContinuousRectangleTilings.ProjectedArray
