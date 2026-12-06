import Theorems.RectangleTilingsActualMachineStartupContracts
import Theorems.RectangleTilingsDirectionalFillerFromRealizedMovie
import Theorems.RectangleTilingsCompleteMachineChronology
import Theorems.RectangleTilingsRealizedMovieRoomBank

/-! Choose the actual machine aperture and births before the source counts,
then make the track, collar, and projected exterior choices after those counts. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

structure ActualMachineEarlyScalars where
  aperture : ℕ
  minimumPort : ℕ
  minimumPhysical : ℕ
  exteriorMinimum : ℕ
  rodMinimum : ℕ
  terminalWidth : ℕ
  rawBound : ℕ
  phasePad : ℕ
  originalGuard : ℕ
  stageHeight : ℕ
  scaleMinimum : ℕ
  clearance : ℕ
  separation : ℕ
  transverse : ℕ
  slotNeed : ℕ
  slot : ℕ
  fine : ℕ+
  collarNeeds : Fin 3 → ℕ

namespace ActualMachineEarlyScalars

def fullMovieLength (E : ActualMachineEarlyScalars) (middle : ℕ) : ℕ :=
  E.stageHeight + middle + E.stageHeight

def machineExportCount (M : ℕ+) (exportBound : ℕ) : ℕ := ((M : ℕ) + 1) * exportBound

def movieEarlyFloors (E : ActualMachineEarlyScalars) (outside : MovieEarlyFloors) : MovieEarlyFloors :=
  { outside with physical := max outside.physical (max E.minimumPhysical E.exteriorMinimum) }

theorem movieEarlyFloors_physical
    (E : ActualMachineEarlyScalars) (outside : MovieEarlyFloors) :
    outside.physical ≤ (E.movieEarlyFloors outside).physical ∧
      E.minimumPhysical ≤ (E.movieEarlyFloors outside).physical ∧
      E.exteriorMinimum ≤ (E.movieEarlyFloors outside).physical :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

end ActualMachineEarlyScalars

structure ActualMachineCollarScalars where
  roomGap : ℕ
  roomFloor : ℕ
  guard : ℤ
  width : ℤ
  height : ℤ
  sourceGap : ℤ

theorem TwoAxisCondition.exists_actualMachineEarlyScalars_orderedApertureFirst_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ physicalMinimum exteriorMinimum : ℕ, 0 < physicalMinimum ∧ 0 < exteriorMinimum ∧ exteriorMinimum ≤ (M : ℕ) ∧
    ∀ a, physicalMinimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ apertureFloor terminalFloor phasePadFloor : ℕ, terminalFloor ≤ apertureFloor →
    ∃ aperture terminal pad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ terminalFloor ≤ terminal ∧ phasePadFloor ≤ pad ∧
      terminal ≤ aperture ∧
    ∀ rawFloor originalGuardFloor : ℕ,
    ∃ E : ActualMachineEarlyScalars,
      E.aperture = aperture ∧ E.terminalWidth = terminal ∧ E.phasePad = pad ∧
      E.rawBound = max rawFloor (max (aperture + (M : ℕ)) (terminal + (M : ℕ))) ∧
      E.minimumPhysical = physicalMinimum ∧ E.exteriorMinimum = exteriorMinimum ∧
      0 < E.aperture ∧ 0 < E.stageHeight ∧ 0 < E.scaleMinimum ∧ 0 < E.rodMinimum ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ E.transverse ≤ E.aperture ∧ max E.rodMinimum E.minimumPort ≤ E.aperture ∧
      rawFloor ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧ E.terminalWidth + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.terminalWidth ∧ terminalFloor ≤ E.terminalWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max originalGuardFloor E.separation ≤ E.originalGuard ∧
      (M : ℕ) ∣ E.stageHeight ∧ (M : ℕ) ∣ (E.fine : ℕ) ∧
      0 < E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ∣ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      (∀ j, E.collarNeeds j ≤ E.slotNeed) ∧
      (∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
        ∀ N, ∃ trackCount exportBound : ℕ,
        ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
          OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale N trackCount exportBound
            trackSpace arrayGap roomFloor (E.originalGuard : ℤ)) ∧
      (∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
        MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
          exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth) ∧
      (∀ scale, E.scaleMinimum ≤ scale → ∀ physicalBound nativeCount sourceCount trackCount,
        ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
          L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
          RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
            E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
            scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap) ∧
      (∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
        BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance) := by
  obtain ⟨D₁, hD₁, compile⟩ := exists_uniform_guardedMachineOnOwnedOutsideStages_countFirst_four hP movie
  obtain ⟨D₂, _, collars⟩ := exists_uniform_registeredMachineCollars_four hP movie
  obtain ⟨D₃, _, exterior⟩ := hP.exists_uniform_bankedMachineExteriors_four_periodBound movie
  let threshold := max D₁ (max D₂ D₃)
  refine ⟨threshold, hD₁.trans_le (le_max_left _ _), ?_⟩
  intro M hM hThreshold
  have hD₂ : D₂ ≤ (M : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hThreshold)
  have hD₃ : D₃ ≤ (M : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hThreshold)
  obtain ⟨minimumPort, minimumPhysical, rodMinimum, minScale₀, _, hPhysical, hRodPos, hRod, _, collars⟩ :=
    collars M hM hD₂
  obtain ⟨exteriorMinimum, hExterior, hExteriorPeriod, exterior⟩ := exterior M hM hD₃
  obtain ⟨transverse, _, face⟩ := exists_uniform_actualBilateralMachineCollector_earlyTransverse_four hP M movie hM
  refine ⟨minimumPhysical, exteriorMinimum, hPhysical, hExterior, hExteriorPeriod, ?_⟩
  intro a ha haM apertureFloor terminalFloor phasePadFloor hTerminalAperture
  obtain ⟨capMinimum, _, _, _, collars⟩ := collars a ha haM
  let terminal := max minimumPort terminalFloor
  let pad := max capMinimum phasePadFloor
  let floor := max apertureFloor (max transverse (max rodMinimum minimumPort))
  obtain ⟨aperture, hAperture, hFloor, compile⟩ := compile M hM ((le_max_left _ _).trans hThreshold) floor
  refine ⟨aperture, terminal, pad, hAperture, (le_max_left _ _).trans hFloor, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · exact max_le ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hFloor)))
      (hTerminalAperture.trans ((le_max_left _ _).trans hFloor))
  intro rawFloor originalGuardFloor
  let raw := max rawFloor (max (aperture + (M : ℕ)) (terminal + (M : ℕ)))
  obtain ⟨moveGap, depth, mesh, fine, hFine, collars⟩ :=
    collars raw terminal pad (le_max_left _ _) (le_max_left _ _)
  let growth := rodMinimum + 2 * (fine : ℕ)
  let rim := 3 * (fine : ℕ) + (1 + growth)
  let clearance := max (unarySlotSourceClearance M rodMinimum fine pad depth) (rim + growth)
  let separation := 1 + growth + growth
  let need (axis : Fin 3) := max rodMinimum (max (mesh axis) (2 * (terminal + (M : ℕ)) + moveGap axis))
  let slotNeed := max (M : ℕ) ((Finset.univ : Finset (Fin 3)).sup need)
  obtain ⟨slot, hSlot, hSlotNeed, hSlotPeriod, face⟩ := face terminal slotNeed
  let originalGuard := max originalGuardFloor separation
  obtain ⟨minScale₁, H, hMinScale₁, hH, hHPeriod, compile⟩ := compile originalGuard (Int.natCast_nonneg _)
  let minScale := max minScale₁ minScale₀
  let E : ActualMachineEarlyScalars := {
    aperture := aperture
    minimumPort := minimumPort
    minimumPhysical := minimumPhysical
    exteriorMinimum := exteriorMinimum
    rodMinimum := rodMinimum
    terminalWidth := terminal
    rawBound := raw
    phasePad := pad
    originalGuard := originalGuard
    stageHeight := H
    scaleMinimum := minScale
    clearance := clearance
    separation := separation
    transverse := transverse
    slotNeed := slotNeed
    slot := slot
    fine := fine
    collarNeeds := need }
  refine ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, hAperture, hH, hMinScale₁.trans_le (le_max_left _ _), hRodPos, hRod,
    (le_max_left _ _).trans hFloor, (le_max_left _ _).trans ((le_max_right _ _).trans hFloor),
    (le_max_right _ _).trans ((le_max_right _ _).trans hFloor),
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    le_max_left _ _, le_max_right _ _, le_max_right _ _, le_rfl, hHPeriod, hFine, hSlot, hSlotNeed, hSlotPeriod,
    le_max_left _ _, (fun j => (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)), ?_, ?_, ?_, ?_⟩
  · intro scale hs ha N
    obtain ⟨tracks, ports, build⟩ := compile scale ((le_max_left _ _).trans hs) ha N
    refine ⟨tracks, ports, fun space => ?_⟩
    obtain ⟨gap, room, build⟩ := build space
    exact ⟨gap, room, build⟩
  · intro exportBound obstacleCount sourceBound obstacleBound gap margin
    obtain ⟨roomWidth, hRoom, build⟩ := face aperture exportBound obstacleCount sourceBound obstacleBound gap margin
    exact ⟨roomWidth, hRoom, build⟩
  · intro scale hs physicalBound nativeCount sourceCount trackCount
    obtain ⟨roomGap, roomFloor, guard, width, height, hGuard, hWidth, hHeight, build⟩ :=
      collars scale ((le_max_right _ _).trans hs) physicalBound nativeCount sourceCount trackCount
    let L : ActualMachineCollarScalars := ⟨roomGap, roomFloor, guard, width, height,
      max (guard + (growth : ℤ)) (separation : ℤ)⟩
    exact ⟨L, hGuard, hWidth, hHeight, rfl, build⟩
  · intro laneCount oldCount oldBound
    obtain ⟨fat, clearance, hFat, hClear, build⟩ := exterior laneCount oldCount oldBound
    exact ⟨fat, clearance, hFat, hClear, build⟩

theorem TwoAxisCondition.exists_actualMachineEarlyScalars_apertureFirst_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ physicalMinimum exteriorMinimum : ℕ, 0 < physicalMinimum ∧ 0 < exteriorMinimum ∧
    ∀ a, physicalMinimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ apertureFloor terminalFloor phasePadFloor : ℕ,
    ∃ aperture terminal pad : ℕ, 0 < aperture ∧ apertureFloor ≤ aperture ∧ terminalFloor ≤ terminal ∧ phasePadFloor ≤ pad ∧
    ∀ rawFloor originalGuardFloor : ℕ,
    ∃ E : ActualMachineEarlyScalars,
      E.aperture = aperture ∧ E.terminalWidth = terminal ∧ E.phasePad = pad ∧
      E.minimumPhysical = physicalMinimum ∧ E.exteriorMinimum = exteriorMinimum ∧
      0 < E.aperture ∧ 0 < E.stageHeight ∧ 0 < E.scaleMinimum ∧ 0 < E.rodMinimum ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ E.transverse ≤ E.aperture ∧ max E.rodMinimum E.minimumPort ≤ E.aperture ∧
      rawFloor ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧ E.terminalWidth + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.terminalWidth ∧ terminalFloor ≤ E.terminalWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max originalGuardFloor E.separation ≤ E.originalGuard ∧
      (M : ℕ) ∣ E.stageHeight ∧ (M : ℕ) ∣ (E.fine : ℕ) ∧
      0 < E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ∣ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      (∀ j, E.collarNeeds j ≤ E.slotNeed) ∧
      (∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
        ∀ N, ∃ trackCount exportBound : ℕ,
        ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
          OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale N trackCount exportBound
            trackSpace arrayGap roomFloor (E.originalGuard : ℤ)) ∧
      (∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
        MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
          exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth) ∧
      (∀ scale, E.scaleMinimum ≤ scale → ∀ physicalBound nativeCount sourceCount trackCount,
        ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
          L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
          RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
            E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
            scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap) ∧
      (∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
        BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance) := by
  obtain ⟨D, hD, select⟩ := hP.exists_actualMachineEarlyScalars_orderedApertureFirst_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨physical, exterior, hPhysical, hExterior, _, select⟩ := select M hM hDM
  refine ⟨physical, exterior, hPhysical, hExterior, fun a ha hPhase apertureFloor terminalFloor padFloor => ?_⟩
  obtain ⟨aperture, terminal, pad, hPos, hAperture, hTerminal, hPad, _, resume⟩ :=
    select a ha hPhase (max apertureFloor terminalFloor) terminalFloor padFloor (le_max_right _ _)
  refine ⟨aperture, terminal, pad, hPos, (le_max_left _ _).trans hAperture, hTerminal, hPad, ?_⟩
  intro rawFloor guardFloor
  obtain ⟨E, hA, hT, hP, _, hm, he, ha, hh, hs, hr, hrM, hAp, rest⟩ := resume rawFloor guardFloor
  exact ⟨E, hA, hT, hP, hm, he, ha, hh, hs, hr, hrM, (le_max_left _ _).trans hAp, rest⟩

theorem TwoAxisCondition.exists_actualMachineEarlyScalars_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ physicalMinimum exteriorMinimum : ℕ, 0 < physicalMinimum ∧ 0 < exteriorMinimum ∧
    ∀ a, physicalMinimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ apertureFloor rawFloor terminalFloor phasePadFloor originalGuardFloor : ℕ,
    ∃ E : ActualMachineEarlyScalars,
      E.minimumPhysical = physicalMinimum ∧ E.exteriorMinimum = exteriorMinimum ∧
      0 < E.aperture ∧ 0 < E.stageHeight ∧ 0 < E.scaleMinimum ∧ 0 < E.rodMinimum ∧ E.rodMinimum ≤ (M : ℕ) ∧
      apertureFloor ≤ E.aperture ∧ E.transverse ≤ E.aperture ∧ max E.rodMinimum E.minimumPort ≤ E.aperture ∧
      rawFloor ≤ E.rawBound ∧ E.aperture + (M : ℕ) ≤ E.rawBound ∧ E.terminalWidth + (M : ℕ) ≤ E.rawBound ∧
      E.minimumPort ≤ E.terminalWidth ∧ terminalFloor ≤ E.terminalWidth ∧ phasePadFloor ≤ E.phasePad ∧
      max originalGuardFloor E.separation ≤ E.originalGuard ∧
      (M : ℕ) ∣ E.stageHeight ∧ (M : ℕ) ∣ (E.fine : ℕ) ∧
      0 < E.slot ∧ E.slotNeed ≤ E.slot ∧ (M : ℕ) ∣ E.slot ∧ (M : ℕ) ≤ E.slotNeed ∧
      (∀ j, E.collarNeeds j ≤ E.slotNeed) ∧
      (∀ scale, E.scaleMinimum ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
        ∀ N, ∃ trackCount exportBound : ℕ,
        ∀ trackSpace, ∃ arrayGap roomFloor : ℕ,
          OwnedMachineCompilerAt P M movie E.aperture E.stageHeight scale N trackCount exportBound
            trackSpace arrayGap roomFloor (E.originalGuard : ℤ)) ∧
      (∀ exportBound obstacleCount sourceBound obstacleBound gap margin, ∃ roomWidth : ℕ, 0 < roomWidth ∧
        MachineCollectorFaceCompilerAt P M movie E.terminalWidth E.slotNeed E.transverse E.slot E.aperture
          exportBound obstacleCount sourceBound obstacleBound gap margin roomWidth) ∧
      (∀ scale, E.scaleMinimum ≤ scale → ∀ physicalBound nativeCount sourceCount trackCount,
        ∃ L : ActualMachineCollarScalars, 0 < L.guard ∧ 0 < L.width ∧ 0 < L.height ∧
          L.sourceGap = max (L.guard + (E.rodMinimum + 2 * (E.fine : ℕ) : ℕ)) (E.separation : ℤ) ∧
          RegisteredMachineCollarCompilerAt P M movie E.minimumPort E.minimumPhysical E.rodMinimum
            E.rawBound E.terminalWidth E.phasePad E.clearance E.separation E.collarNeeds E.fine
            scale physicalBound nativeCount sourceCount trackCount L.roomGap L.roomFloor L.guard L.width L.height L.sourceGap) ∧
      (∀ laneCount oldCount oldBound, ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
        BankedMachineExteriorCompilerAt P M movie E.exteriorMinimum laneCount oldCount oldBound fat clearance) := by
  obtain ⟨D, hD, choose⟩ := hP.exists_actualMachineEarlyScalars_apertureFirst_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨physical, exterior, hPhysical, hExterior, choose⟩ := choose M hM hDM
  refine ⟨physical, exterior, hPhysical, hExterior, fun a ha hPhase apertureFloor rawFloor terminalFloor padFloor guardFloor => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, choose⟩ := choose a ha hPhase apertureFloor terminalFloor padFloor
  obtain ⟨E, _, _, _, hE⟩ := choose rawFloor guardFloor
  exact ⟨E, hE⟩

end ContinuousRectangleTilings
