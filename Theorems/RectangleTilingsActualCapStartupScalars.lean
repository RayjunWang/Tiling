import Theorems.RectangleTilingsActualCapStartupContracts

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

structure ActualCapStartupScalars (M : ℕ+) where
  transverse : ℕ
  minimumPort : ℕ
  minimumPhysical : ℕ
  rodMinimum : ℕ
  aperture : ℕ
  rawBound : ℕ
  minWidth : ℕ
  phasePad : ℕ
  clearance : ℕ
  separation : ℕ
  slotNeed : ℕ
  slot : ℕ
  capPad : ℕ
  capGuard : ℕ
  radius : ℤ
  scaleMinimum : ℕ
  emitterTop : ℕ
  nativeTop : ℕ
  lookaheadTop : ℕ
  attachedTop : ℕ
  standaloneTop : ℕ

namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)

def topFloor : ℕ :=
  max E.emitterTop (max E.nativeTop (max E.lookaheadTop (max E.attachedTop E.standaloneTop)))

theorem topFloor_bounds : E.emitterTop ≤ E.topFloor ∧ E.nativeTop ≤ E.topFloor ∧
    E.lookaheadTop ≤ E.topFloor ∧ E.attachedTop ≤ E.topFloor ∧ E.standaloneTop ≤ E.topFloor := by
  unfold topFloor
  omega

def recodingHeight (capPorts eventPorts : ℕ) : ℕ := (capPorts + eventPorts + 1) * E.slot

theorem recodingHeight_bounds (capPorts eventPorts : ℕ) (hSlot : 0 < E.slot) (hPeriod : (M : ℕ) ∣ E.slot) :
    0 < E.recodingHeight capPorts eventPorts ∧
      (M : ℕ) ∣ E.recodingHeight capPorts eventPorts ∧
      (capPorts + eventPorts) * E.slot ≤ E.recodingHeight capPorts eventPorts := by
  unfold recodingHeight
  exact ⟨Nat.mul_pos (Nat.succ_pos _) hSlot, hPeriod.trans (dvd_mul_left _ _),
    Nat.mul_le_mul_right _ (Nat.le_succ _)⟩

end ActualCapStartupScalars

structure ActualCapLateScalars (M : ℕ+) where
  nativeGuard : ℕ
  sourceGap : ℕ
  positiveRoom : ℕ
  arrayGap : ℕ
  space : ℕ
  eventPadding : ℕ
  roomFloor : ℕ

namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)

def eventMargin (coarse : ℕ) : ℕ := 6 * coarse + 1 + 2 * L.eventPadding

def roomSideFloor (E : ActualCapStartupScalars M) (coarse : ℕ) : ℕ :=
  max L.roomFloor (max (max E.attachedTop (max E.capPad coarse)) (2 * L.space))

def ambientFloor (E : ActualCapStartupScalars M) (coarse : ℕ) : ℕ :=
  max L.positiveRoom (max (4 * E.capPad + (M : ℕ))
    (max (max E.attachedTop (max E.standaloneTop (max E.capPad coarse))) (2 * L.space)))

def ambientFloorWithFar (E : ActualCapStartupScalars M) (coarse far physicalBound capWidth runWidth : ℕ) : ℕ :=
  max (L.ambientFloor E coarse)
    (max (2 * far + 2 * max E.capPad far + (M : ℕ))
      (2 * far + physicalBound + 2 * (capWidth + 4 * coarse + runWidth)))

theorem ambientFloorWithFar_bounds (E : ActualCapStartupScalars M) (coarse far physicalBound capWidth runWidth : ℕ) :
    L.ambientFloor E coarse ≤ L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth ∧
    2 * far + 2 * max E.capPad far + (M : ℕ) ≤ L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth ∧
    2 * far + physicalBound + 2 * (capWidth + 4 * coarse + runWidth) ≤
      L.ambientFloorWithFar E coarse far physicalBound capWidth runWidth := by
  unfold ambientFloorWithFar
  omega

theorem ambientFloor_bounds (E : ActualCapStartupScalars M) (coarse : ℕ) :
    L.positiveRoom ≤ L.ambientFloor E coarse ∧
      4 * E.capPad + (M : ℕ) ≤ L.ambientFloor E coarse ∧
      max (max E.attachedTop E.standaloneTop) (max E.capPad coarse) ≤ L.ambientFloor E coarse ∧
      2 * L.space ≤ L.ambientFloor E coarse := by
  unfold ambientFloor
  omega

theorem roomSideFloor_bounds (E : ActualCapStartupScalars M) (coarse : ℕ) :
    L.roomFloor ≤ L.roomSideFloor E coarse ∧
      max E.attachedTop (max E.capPad coarse) ≤ L.roomSideFloor E coarse ∧
      2 * L.space ≤ L.roomSideFloor E coarse := by
  unfold roomSideFloor
  omega

end ActualCapLateScalars

theorem TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor phasePadFloor : ℕ,
    ∃ aperture phasePad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ phasePadFloor ≤ phasePad ∧
    ∀ otherRawWidth terminalFloor guardFloor emitPadFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧ E.aperture = aperture ∧ E.phasePad = phasePad ∧
      E.minWidth = max minimumPort terminalFloor ∧ E.rawBound = max otherRawWidth (aperture + (M : ℕ)) ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      emitPadFloor ≤ E.capPad ∧ E.phasePad + (M : ℕ) ≤ E.clearance ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount : ℕ,
      ∃ nativeGuard sourceGap positiveRoom : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < positiveRoom ∧
      ∀ requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        L.nativeGuard = nativeGuard ∧ L.sourceGap = sourceGap ∧ L.positiveRoom = positiveRoom ∧
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, positive⟩ := hP.exists_uniform_positiveTimedNativeBatch_withClearance_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨transverse, hTransverse, timed⟩ := PreselectedTransverseLanes.exists_uniform_timedBatchParking_earlyTransverse_four hP M movie hM
  obtain ⟨minimumPort, minimumPhysical, rodMinimum, hPort, hPhys, hRodPos, hRod, positive⟩ := positive M hM hTM
  refine ⟨transverse, minimumPort, minimumPhysical, rodMinimum, hTransverse, hPort, hPhys, hRodPos, hRod, ?_⟩
  intro apertureFloor phasePadFloor
  let floor := max apertureFloor (max transverse (max minimumPort rodMinimum))
  obtain ⟨aperture, hAperture, hFloor, emit⟩ :=
    hP.exists_guarded_realizedUpperCap_avoidingProtectedRooms_far_four M hM movie floor
  let workingScale := 1 + minimumPhysical * (M : ℕ)
  have hWorking : minimumPhysical ≤ workingScale := by
    have h := Nat.le_mul_of_pos_right minimumPhysical M.pos
    dsimp only [workingScale]
    omega
  have hWorkingPhase : Nat.ModEq (M : ℕ) workingScale 1 := by
    unfold Nat.ModEq workingScale
    simp [Nat.add_mod]
  obtain ⟨minimumPad, _, positive⟩ := positive workingScale hWorking hWorkingPhase
  let phasePad := max minimumPad phasePadFloor
  refine ⟨aperture, phasePad, hAperture, (le_max_left _ _).trans hFloor, le_max_right _ _, ?_⟩
  intro otherRawWidth terminalFloor guardFloor emitPadFloor
  let minWidth := max minimumPort terminalFloor
  let rawBound := max otherRawWidth (aperture + (M : ℕ))
  obtain ⟨clearance, separation, slotNeed, hSlotMin, hPadClear, positive⟩ :=
    positive rawBound minWidth phasePad (le_max_left _ _) (le_max_left _ _)
  obtain ⟨slot, hSlot, hSlotNeed, hSlotPeriod, timed⟩ := timed minWidth slotNeed
  let capPad := max emitPadFloor (max aperture (max clearance (phasePad + (M : ℕ))))
  let capGuard := max guardFloor (max clearance separation)
  obtain ⟨scaleMinimum, emitterTop, radius, hScale, hRadius, emit⟩ :=
    emit capPad (hAperture.trans_le ((le_max_left _ _).trans (le_max_right _ _))) (capGuard : ℤ) (Int.natCast_nonneg _)
  obtain ⟨nativeTop, hNativeTop, native⟩ :=
    hP.exists_uniform_realizedUpperCapCollars_four M hM movie capPad radius hRadius.le
  obtain ⟨lookaheadTop, lookahead⟩ := hP.exists_uniformRealizedUpperCapLookahead_four M hM
  obtain ⟨attachedTop, attached⟩ := hP.exists_capReservations_forAttachedEvent_four M hM
  obtain ⟨standaloneTop, standalone⟩ := PreselectedTransverseLanes.exists_capWithFixedParkingBank_four hP M hM
  let E : ActualCapStartupScalars M := ⟨transverse, minimumPort, minimumPhysical, rodMinimum,
    aperture, rawBound, minWidth, phasePad, clearance, separation, slotNeed, slot, capPad, capGuard, radius,
    scaleMinimum, emitterTop, nativeTop, lookaheadTop, attachedTop, standaloneTop⟩
  have hf (q : ℕ) (hq : q ≤ floor) : q ≤ aperture := hq.trans hFloor
  refine ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAperture, hPhys, hScale, hRadius, ?_, ?_, ?_, ?_, hRod, hf _ (le_max_left _ _),
    le_max_left _ _, le_max_right _ _, le_max_left _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_left _ _, hPadClear, le_rfl, hSlot, hSlotPeriod, hSlotNeed, hSlotMin, timed, native, lookahead, attached, standalone, ?_⟩
  · exact hNativeTop.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · exact hf _ ((le_max_left _ _).trans (le_max_right _ _))
  · exact hf _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact hf _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  intro scale hScale' hPhase capCount
  obtain ⟨coarse, arrayBound, portBound, hCoarse, emit⟩ := emit scale hScale' hPhase capCount
  refine ⟨coarse, arrayBound, portBound, hCoarse, ?_⟩
  intro physicalBound nativeCount sourceCount
  obtain ⟨nativeGuard, sourceGap, positiveRoom, hNative, hSource, hRoom, positive⟩ :=
    positive physicalBound nativeCount sourceCount
  refine ⟨nativeGuard, sourceGap, positiveRoom, hNative, hSource, hRoom, ?_⟩
  intro requestedGap requestedSpace
  let arrayGap := max requestedGap nativeGuard
  let space := max requestedSpace sourceGap
  let eventPadding := space * (M : ℕ)
  have lateEmitter := emit arrayGap (space : ℤ) (Int.natCast_nonneg _)
  obtain ⟨roomFloor, noFar⟩ := lateEmitter capPad le_rfl
  let L : ActualCapLateScalars M := ⟨nativeGuard, sourceGap, positiveRoom, arrayGap, space, eventPadding, roomFloor⟩
  have hEmitter : ActualCapEmitterFarCompiler P M movie aperture capPad (capGuard : ℤ) emitterTop radius
      scale capCount coarse arrayBound portBound arrayGap (space : ℤ) capPad roomFloor := noFar
  have hFixed : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth phasePad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap
      positiveRoom := positive
  have hEmpty : ActualCapPositiveParkingCompiler P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth phasePad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap
      positiveRoom :=
    ActualCapPositiveParkingCompilerWithFixed.withoutFixed P M movie minimumPort minimumPhysical
      rodMinimum rawBound minWidth phasePad clearance separation slotNeed physicalBound nativeCount sourceCount
      nativeGuard sourceGap positiveRoom hFixed
  exact ⟨L, rfl, rfl, rfl, hNative, hSource, hRoom, le_max_left _ _, le_max_right _ _, le_max_left _ _, le_max_right _ _,
    Nat.le_mul_of_pos_right _ M.pos, dvd_mul_left _ _, hEmitter.withoutFar, hEmpty, hFixed, lateEmitter⟩

theorem TwoAxisCondition.exists_actualCapStartupScalars_unaryFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor phasePadFloor : ℕ,
    ∃ aperture phasePad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ phasePadFloor ≤ phasePad ∧
    ∀ otherRawWidth terminalFloor guardFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧ E.aperture = aperture ∧ E.phasePad = phasePad ∧
      E.minWidth = max minimumPort terminalFloor ∧ E.rawBound = max otherRawWidth (aperture + (M : ℕ)) ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount : ℕ,
      ∃ nativeGuard sourceGap positiveRoom : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < positiveRoom ∧
      ∀ requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        L.nativeGuard = nativeGuard ∧ L.sourceGap = sourceGap ∧ L.positiveRoom = positiveRoom ∧
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, start⟩ := hP.exists_actualCapStartupScalars_unaryFirst_withPadFloor_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hTM
  obtain ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hr, hrod, select⟩ := start M hM hTM
  refine ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hr, hrod, ?_⟩
  intro apertureFloor phasePadFloor
  obtain ⟨aperture, phasePad, ha, hf, hpad, resume⟩ := select apertureFloor phasePadFloor
  refine ⟨aperture, phasePad, ha, hf, hpad, ?_⟩
  intro otherRawWidth terminalFloor guardFloor
  obtain ⟨E, ht, hp, hphys, hr, ha, hpad, hTerm, hRaw, hAp, hPhys, hScale, hRad, hTop, hTrans, hPort, hRod,
    hRodPer, hFloor, hRawOther, hRawAp, hMinPort, hTermMin, hPhasePad, hCapPad, _, _, rest⟩ :=
    resume otherRawWidth terminalFloor guardFloor 0
  exact ⟨E, ht, hp, hphys, hr, ha, hpad, hTerm, hRaw, hAp, hPhys, hScale, hRad, hTop, hTrans, hPort, hRod,
    hRodPer, hFloor, hRawOther, hRawAp, hMinPort, hTermMin, hPhasePad, hCapPad, rest⟩

theorem TwoAxisCondition.exists_actualCapStartupScalars_canonical_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor phasePadFloor : ℕ,
    ∃ aperture phasePad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ phasePadFloor ≤ phasePad ∧
    ∀ otherRawWidth terminalFloor guardFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧ E.aperture = aperture ∧ E.phasePad = phasePad ∧
      E.minWidth = max minimumPort terminalFloor ∧ E.rawBound = max otherRawWidth (aperture + (M : ℕ)) ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, plan⟩ := hP.exists_actualCapStartupScalars_unaryFirst_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hThresholdM
  obtain ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hrod, hrodM, plan⟩ := plan M hM hThresholdM
  refine ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hrod, hrodM, ?_⟩
  intro apertureFloor phasePadFloor
  obtain ⟨aperture, phasePad, ha, hFloor, hPad, resume⟩ := plan apertureFloor phasePadFloor
  refine ⟨aperture, phasePad, ha, hFloor, hPad, ?_⟩
  intro otherRawWidth terminalFloor guardFloor
  obtain ⟨E, ht, hp, hf, hr, ha, hpa, hMin, hRaw, ha0, hf0, hs, hRad, ht0, hta, hpa', hra, hrM,
    hflo, hOther, hRaw', hWidth, hTerm, hPad', hCapPad, hCapGuard, hs0, hsM, hsNeed, hmNeed, timed, native,
    lookahead, attached, standalone, chooseCounts⟩ := resume otherRawWidth terminalFloor guardFloor
  refine ⟨E, ht, hp, hf, hr, ha, hpa, hMin, hRaw, ha0, hf0, hs, hRad, ht0, hta, hpa', hra, hrM,
    hflo, hOther, hRaw', hWidth, hTerm, hPad', hCapPad, hCapGuard, hs0, hsM, hsNeed, hmNeed, timed, native,
    lookahead, attached, standalone, ?_⟩
  intro scale hScale hPhase capCount
  obtain ⟨coarse, arrayBound, portBound, hCoarse, chooseUnary⟩ := chooseCounts scale hScale hPhase capCount
  refine ⟨coarse, arrayBound, portBound, hCoarse, ?_⟩
  intro physicalBound nativeCount sourceCount requestedGap requestedSpace
  obtain ⟨_, _, _, _, _, _, chooseRoom⟩ := chooseUnary physicalBound nativeCount sourceCount
  obtain ⟨L, _, _, _, rest⟩ := chooseRoom requestedGap requestedSpace
  exact ⟨L, rest⟩

theorem TwoAxisCondition.exists_actualCapStartupScalars_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor phasePadFloor : ℕ,
    ∃ aperture phasePad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ phasePadFloor ≤ phasePad ∧
    ∀ otherRawWidth terminalFloor guardFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧ E.aperture = aperture ∧ E.phasePad = phasePad ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, plan⟩ := hP.exists_actualCapStartupScalars_canonical_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hThresholdM
  obtain ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hrod, hrodM, plan⟩ := plan M hM hThresholdM
  refine ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hrod, hrodM, ?_⟩
  intro apertureFloor phasePadFloor
  obtain ⟨aperture, phasePad, ha, hFloor, hPad, resume⟩ := plan apertureFloor phasePadFloor
  refine ⟨aperture, phasePad, ha, hFloor, hPad, ?_⟩
  intro otherRawWidth terminalFloor guardFloor
  obtain ⟨E, ht, hp, hphys, hrod, ha, hPad, _, _, rest⟩ := resume otherRawWidth terminalFloor guardFloor
  exact ⟨E, ht, hp, hphys, hrod, ha, hPad, rest⟩

theorem TwoAxisCondition.exists_actualCapStartupScalars_earlyFloors_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ transverse minimumPort minimumPhysical rodMinimum : ℕ,
    0 < transverse ∧ 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < rodMinimum ∧ rodMinimum ≤ (M : ℕ) ∧
    ∀ apertureFloor otherRawWidth terminalFloor phasePadFloor guardFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      E.transverse = transverse ∧ E.minimumPort = minimumPort ∧ E.minimumPhysical = minimumPhysical ∧
      E.rodMinimum = rodMinimum ∧
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, plan⟩ := hP.exists_actualCapStartupScalars_countFirst_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hThresholdM
  obtain ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hrod, hrodM, plan⟩ := plan M hM hThresholdM
  refine ⟨transverse, minimumPort, minimumPhysical, rodMinimum, ht, hp, hphys, hrod, hrodM, ?_⟩
  intro apertureFloor otherRawWidth terminalFloor phasePadFloor guardFloor
  obtain ⟨_, _, _, _, _, resume⟩ := plan apertureFloor phasePadFloor
  obtain ⟨E, ht, hp, hphys, hrod, _, _, rest⟩ := resume otherRawWidth terminalFloor guardFloor
  exact ⟨E, ht, hp, hphys, hrod, rest⟩

theorem TwoAxisCondition.exists_actualCapStartupScalars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∀ apertureFloor otherRawWidth terminalFloor phasePadFloor guardFloor : ℕ,
    ∃ E : ActualCapStartupScalars M,
      0 < E.aperture ∧ 0 < E.minimumPhysical ∧ 0 < E.scaleMinimum ∧ 0 < E.radius ∧
      0 < E.topFloor ∧ E.transverse ≤ E.aperture ∧ E.minimumPort ≤ E.aperture ∧
      E.rodMinimum ≤ E.aperture ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ otherRawWidth ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.minWidth ∧ terminalFloor ≤ E.minWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad ∧
      max guardFloor (max E.clearance E.separation) ≤ E.capGuard ∧
      0 < E.slot ∧ (M : ℕ) ∣ E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse ∧
      ActualCapNativeColumnCompiler P M movie E.capPad E.radius E.nativeTop ∧
      ActualCapLookaheadCompiler P M E.lookaheadTop ∧
      ActualCapAttachedChartCompiler P M E.attachedTop ∧
      ActualCapStandaloneChartCompiler P M E.standaloneTop ∧
      ∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ capCount, ∃ coarse arrayBound portBound : ℕ, 0 < coarse ∧
      ∀ physicalBound nativeCount sourceCount requestedGap requestedSpace : ℕ,
      ∃ L : ActualCapLateScalars M,
        0 < L.nativeGuard ∧ 0 < L.sourceGap ∧ 0 < L.positiveRoom ∧
        requestedGap ≤ L.arrayGap ∧ L.nativeGuard ≤ L.arrayGap ∧
        requestedSpace ≤ L.space ∧ L.sourceGap ≤ L.space ∧
        L.space ≤ L.eventPadding ∧ (M : ℕ) ∣ L.eventPadding ∧
        ActualCapEmitterCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
          scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) L.roomFloor ∧
        ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ActualCapPositiveParkingCompilerWithFixed P M movie E.minimumPort E.minimumPhysical E.rodMinimum E.rawBound
          E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
          L.nativeGuard L.sourceGap L.positiveRoom ∧
        ∀ far : ℕ, E.capPad ≤ far → ∃ roomFloor : ℕ,
          ActualCapEmitterFarCompiler P M movie E.aperture E.capPad (E.capGuard : ℤ) E.emitterTop E.radius
            scale capCount coarse arrayBound portBound L.arrayGap (L.space : ℤ) far roomFloor := by
  obtain ⟨threshold, hThreshold, plan⟩ := hP.exists_actualCapStartupScalars_earlyFloors_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hThresholdM apertureFloor otherRawWidth terminalFloor phasePadFloor guardFloor
  obtain ⟨transverse, minimumPort, minimumPhysical, rodMinimum, _, _, _, _, _, plan⟩ := plan M hM hThresholdM
  obtain ⟨E, _, _, _, _, hRest⟩ := plan apertureFloor otherRawWidth terminalFloor phasePadFloor guardFloor
  exact ⟨E, hRest⟩

end ContinuousRectangleTilings
